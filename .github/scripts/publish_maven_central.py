#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.14"
# dependencies = []
# ///
"""Build, validate, and upload a Sonatype Central Portal bundle for mel-suite.

Packages the Gradle `publishAllPublicationsToStagingRepository` output under
`com/grayvines/melpomene/mel-suite/<version>/` into a Central Portal `.zip`
bundle (stripping `maven-metadata.xml*` and `.asc.<hash>` files rejected by
Central Portal), validates POM metadata, checksums, and PGP signatures, and
optionally uploads via `POST /api/v1/publisher/upload?publishingType=AUTOMATIC`
and polls `POST /api/v1/publisher/status` until `PUBLISHED`.
"""

import argparse
import base64
import hashlib
import http.client
import json
import os
import pathlib
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import xml.etree.ElementTree as ET
import zipfile

GROUP_ID = "com.grayvines.melpomene"
ARTIFACT_ID = "mel-suite"
RELEASE_VERSION_RE = re.compile(r"^([1-9][0-9]{3})\.(0[1-9]|1[0-2])\.(0|[1-9][0-9]*)$")
TAG_RE = re.compile(r"^v?([1-9][0-9]{3})\.(0[1-9]|1[0-2])\.(0|[1-9][0-9]*)$")
HEX_RE = re.compile(r"^[0-9a-f]+$")

PRIMARY_SUFFIXES = (
    ".jar",
    "-sources.jar",
    "-javadoc.jar",
    ".pom",
    ".module",
)
ALLOWED_CHECKSUM_EXTS = (".md5", ".sha1", ".sha256", ".sha512")

PORTAL_BASE_URL = "https://central.sonatype.com/api/v1/publisher"
TRANSIENT_STATES = frozenset({"PENDING", "VALIDATING", "VALIDATED", "PUBLISHING"})
RETRYABLE_HTTP_CODES = frozenset({408, 429})


def normalize_tag_version(tag: str) -> str:
    match = TAG_RE.match(tag.strip())
    if not match:
        raise ValueError(
            f"Release tag {tag!r} must match YYYY.MM.PATCH (with optional leading 'v')."
        )
    year, month, patch = match.groups()
    return f"{year}.{month}.{patch}"


def verify_pom(pom_path: pathlib.Path, expected_version: str) -> None:
    tree = ET.parse(pom_path)
    root = tree.getroot()
    ns = ""
    if root.tag.startswith("{"):
        ns = root.tag[: root.tag.index("}") + 1]

    def text_of(path: str) -> str:
        parts = "/".join(f"{ns}{p}" for p in path.split("/"))
        elem = root.find(parts)
        return (elem.text or "").strip() if elem is not None else ""

    if text_of("groupId") != GROUP_ID:
        raise ValueError(f"POM groupId {text_of('groupId')!r} != {GROUP_ID!r}")
    if text_of("artifactId") != ARTIFACT_ID:
        raise ValueError(f"POM artifactId {text_of('artifactId')!r} != {ARTIFACT_ID!r}")
    if text_of("version") != expected_version:
        raise ValueError(
            f"POM version {text_of('version')!r} != {expected_version!r}"
        )
    for req in ("name", "description", "url", "scm/url"):
        if not text_of(req):
            raise ValueError(f"POM {pom_path} missing non-empty Central element <{req}>")
    if root.find(f"{ns}licenses/{ns}license") is None:
        raise ValueError(f"POM {pom_path} missing <licenses>/<license>")
    if root.find(f"{ns}developers/{ns}developer") is None:
        raise ValueError(f"POM {pom_path} missing <developers>/<developer>")


def verify_digest(artifact: pathlib.Path, checksum_file: pathlib.Path, algo: str) -> None:
    expected = checksum_file.read_text(encoding="utf-8").strip().lower()
    if not HEX_RE.fullmatch(expected):
        raise ValueError(
            f"Checksum file {checksum_file.name} must contain raw hexadecimal digits, got {expected!r}"
        )
    actual = hashlib.new(algo, artifact.read_bytes()).hexdigest().lower()
    if actual != expected:
        raise ValueError(
            f"Checksum mismatch for {checksum_file.name}: expected {expected}, computed {actual}"
        )


def build_bundle(
    staging_dir: pathlib.Path,
    version: str,
    bundle_out: pathlib.Path,
    require_signatures: bool,
) -> list[str]:
    rel_dir = pathlib.Path(*GROUP_ID.split(".")) / ARTIFACT_ID / version
    version_dir = staging_dir / rel_dir
    if not version_dir.is_dir():
        raise ValueError(f"Expected staged artifact directory not found: {version_dir}")

    prefix = f"{ARTIFACT_ID}-{version}"
    primary_names = [f"{prefix}{suffix}" for suffix in PRIMARY_SUFFIXES]
    allowed_files: set[str] = set()

    for name in primary_names:
        art = version_dir / name
        if not art.is_file() or art.stat().st_size == 0:
            raise ValueError(f"Missing or empty primary artifact: {art}")
        allowed_files.add(name)

        for ext, algo in ((".md5", "md5"), (".sha1", "sha1")):
            ck = version_dir / f"{name}{ext}"
            if not ck.is_file():
                raise ValueError(f"Missing required checksum file: {ck}")
            verify_digest(art, ck, algo)
            allowed_files.add(ck.name)

        for ext, algo in ((".sha256", "sha256"), (".sha512", "sha512")):
            ck = version_dir / f"{name}{ext}"
            if ck.is_file():
                verify_digest(art, ck, algo)
                allowed_files.add(ck.name)

        asc = version_dir / f"{name}.asc"
        if asc.is_file():
            asc_text = asc.read_text(encoding="utf-8")
            if (
                "-----BEGIN PGP SIGNATURE-----" not in asc_text
                or "-----END PGP SIGNATURE-----" not in asc_text
            ):
                raise ValueError(f"Incomplete or invalid PGP signature in {asc}")
            allowed_files.add(asc.name)
        elif require_signatures:
            raise ValueError(f"Missing required PGP signature file: {asc}")

    verify_pom(version_dir / f"{prefix}.pom", version)

    # Check for unexpected files in version_dir (ignoring Gradle's `.asc.<hash>` checksums).
    skipped_asc_hashes = {
        f"{name}.asc{ext}" for name in primary_names for ext in ALLOWED_CHECKSUM_EXTS
    }
    present = {p.name for p in version_dir.iterdir() if p.is_file()}
    unexpected = sorted(present - allowed_files - skipped_asc_hashes)
    if unexpected:
        raise ValueError(
            f"Unexpected files in staged directory {version_dir}: {unexpected}"
        )

    entries = sorted(allowed_files)
    bundle_out.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(bundle_out, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for name in entries:
            arcname = (rel_dir / name).as_posix()
            zf.write(version_dir / name, arcname=arcname)

    return [(rel_dir / name).as_posix() for name in entries]


def make_auth_header() -> str:
    user = os.environ.get("MAVEN_CENTRAL_USERNAME", "").strip()
    pwd = os.environ.get("MAVEN_CENTRAL_PASSWORD", "").strip()
    if not user or not pwd:
        raise ValueError(
            "MAVEN_CENTRAL_USERNAME and MAVEN_CENTRAL_PASSWORD must be set and non-empty."
        )
    token = base64.b64encode(f"{user}:{pwd}".encode("utf-8")).decode("ascii")
    return f"Bearer {token}"


def encode_multipart_bundle(bundle_path: pathlib.Path) -> tuple[bytes, str]:
    boundary = f"melpomene-{uuid.uuid4().hex}"
    data = bundle_path.read_bytes()
    header = (
        f"--{boundary}\r\n"
        f'Content-Disposition: form-data; name="bundle"; filename="{bundle_path.name}"\r\n'
        "Content-Type: application/octet-stream\r\n"
        "\r\n"
    ).encode("utf-8")
    footer = f"\r\n--{boundary}--\r\n".encode("utf-8")
    return header + data + footer, f"multipart/form-data; boundary={boundary}"


def upload_bundle(bundle_path: pathlib.Path, version: str, auth_header: str) -> str:
    deployment_name = f"{GROUP_ID}:{ARTIFACT_ID}:{version}"
    query = urllib.parse.urlencode(
        {"name": deployment_name, "publishingType": "AUTOMATIC"}
    )
    url = f"{PORTAL_BASE_URL}/upload?{query}"
    body, content_type = encode_multipart_bundle(bundle_path)
    req = urllib.request.Request(
        url,
        data=body,
        method="POST",
        headers={
            "Authorization": auth_header,
            "Content-Type": content_type,
            "Accept": "text/plain, application/json",
            "User-Agent": "melpomene-release/1",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=120) as resp:
            status = resp.status
            resp_text = resp.read().decode("utf-8", errors="replace").strip()
    except urllib.error.HTTPError as err:
        with err:
            err_body = err.read().decode("utf-8", errors="replace").strip()
        raise RuntimeError(
            f"Central Portal upload failed (HTTP {err.code}): {err_body}"
        ) from None
    except (
        urllib.error.URLError,
        TimeoutError,
        http.client.HTTPException,
        OSError,
    ) as err:
        raise RuntimeError(f"Central Portal upload network error: {err}") from None

    if status != 201 or not resp_text:
        raise RuntimeError(
            f"Unexpected Central Portal upload response (HTTP {status}): {resp_text!r}"
        )
    return resp_text


def retry_after_seconds(headers, default_s: float) -> float:
    if headers is None:
        return default_s
    raw = headers.get("Retry-After")
    if not raw:
        return default_s
    try:
        parsed = float(raw.strip())
        return max(default_s, parsed) if parsed > 0 else default_s
    except ValueError:
        return default_s


def poll_deployment(
    deployment_id: str,
    auth_header: str,
    poll_interval_s: float,
    timeout_s: float,
) -> dict:
    query = urllib.parse.urlencode({"id": deployment_id})
    url = f"{PORTAL_BASE_URL}/status?{query}"
    deadline = time.monotonic() + timeout_s
    consecutive_errors = 0
    last_state = "UNKNOWN"

    def fail_timeout() -> None:
        raise RuntimeError(
            f"Timed out after {int(timeout_s)}s waiting for deployment {deployment_id} (last state: {last_state}). "
            "Check https://central.sonatype.com/publishing/deployments"
        )

    def sleep_before_retry(wait_s: float) -> None:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            fail_timeout()
        time.sleep(min(wait_s, remaining))

    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            fail_timeout()
        req = urllib.request.Request(
            url,
            data=b"",
            method="POST",
            headers={
                "Authorization": auth_header,
                "Accept": "application/json",
                "User-Agent": "melpomene-release/1",
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=min(30.0, remaining)) as resp:
                payload = json.loads(resp.read().decode("utf-8"))
            if not isinstance(payload, dict):
                raise RuntimeError(
                    f"Central Portal status returned non-object JSON: {type(payload).__name__}"
                )
            consecutive_errors = 0
        except urllib.error.HTTPError as err:
            with err:
                err_body = err.read().decode("utf-8", errors="replace").strip()
            consecutive_errors += 1
            retryable = err.code in RETRYABLE_HTTP_CODES or err.code >= 500
            if not retryable or consecutive_errors >= 5:
                raise RuntimeError(
                    f"Central Portal status check failed (HTTP {err.code}): {err_body}"
                ) from None
            wait_s = retry_after_seconds(err.headers, poll_interval_s)
            print(
                f"Transient HTTP {err.code} polling deployment {deployment_id}; retrying in {wait_s:.1f}s...",
                file=sys.stderr,
                flush=True,
            )
            sleep_before_retry(wait_s)
            continue
        except (
            urllib.error.URLError,
            TimeoutError,
            http.client.HTTPException,
            OSError,
            json.JSONDecodeError,
        ) as err:
            consecutive_errors += 1
            if consecutive_errors >= 5:
                raise RuntimeError(
                    f"Central Portal status check failed after retries: {err}"
                ) from None
            print(
                f"Transient error polling deployment {deployment_id}: {err}; retrying...",
                file=sys.stderr,
                flush=True,
            )
            sleep_before_retry(poll_interval_s)
            continue

        state = str(payload.get("deploymentState", "UNKNOWN"))
        last_state = state
        print(f"Deployment {deployment_id}: {state}", flush=True)

        if state == "PUBLISHED":
            return payload
        if state == "FAILED":
            errors = json.dumps(payload.get("errors"), indent=2, sort_keys=True)
            raise RuntimeError(
                f"Central Portal deployment {deployment_id} FAILED:\n{errors}"
            )
        if state not in TRANSIENT_STATES:
            raise RuntimeError(
                f"Central Portal deployment {deployment_id} entered unexpected state {state!r}: {json.dumps(payload)}"
            )
        sleep_before_retry(poll_interval_s)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    ver_group = parser.add_mutually_exclusive_group(required=True)
    ver_group.add_argument(
        "--version",
        help="Exact staged Maven version (e.g. 0.0.0-dev or 2026.12.12)",
    )
    ver_group.add_argument(
        "--tag",
        help="Release tag (e.g. v2026.12.12) to validate and strip optional leading 'v'",
    )
    parser.add_argument(
        "--staging-dir",
        type=pathlib.Path,
        default=pathlib.Path("adapters/kotlin/build/staging-deploy"),
        help="Path to Gradle staging repository directory",
    )
    parser.add_argument(
        "--bundle-out",
        type=pathlib.Path,
        default=pathlib.Path("adapters/kotlin/build/mel-suite-bundle.zip"),
        help="Output path for the Central Portal bundle ZIP",
    )
    parser.add_argument(
        "--require-signatures",
        action="store_true",
        help="Require .asc PGP signatures even in --bundle-only mode",
    )
    parser.add_argument(
        "--poll-interval",
        type=float,
        default=10.0,
        help="Seconds between status polls (default: 10)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=900.0,
        help="Maximum seconds to wait for PUBLISHED state (default: 900)",
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--bundle-only",
        action="store_true",
        help="Build and validate the bundle ZIP without uploading",
    )
    mode.add_argument(
        "--upload",
        action="store_true",
        help="Build, validate (requiring PGP signatures), upload, and wait for PUBLISHED",
    )
    args = parser.parse_args(argv)

    version = (
        normalize_tag_version(args.tag)
        if args.tag is not None
        else args.version.strip()
    )
    if not version:
        raise ValueError("Version must be non-empty.")
    if args.upload and not RELEASE_VERSION_RE.match(version):
        raise ValueError(
            f"Refusing to upload non-release version {version!r} to Maven Central."
        )

    entries = build_bundle(
        staging_dir=args.staging_dir,
        version=version,
        bundle_out=args.bundle_out,
        require_signatures=args.upload or args.require_signatures,
    )
    print(
        f"Built validated Central Portal bundle {args.bundle_out} ({len(entries)} files) for {GROUP_ID}:{ARTIFACT_ID}:{version}",
        flush=True,
    )

    if args.bundle_only:
        return 0

    auth_header = make_auth_header()
    deployment_id = upload_bundle(args.bundle_out, version, auth_header)
    print(f"Uploaded deployment {deployment_id}; polling status...", flush=True)
    result = poll_deployment(
        deployment_id=deployment_id,
        auth_header=auth_header,
        poll_interval_s=args.poll_interval,
        timeout_s=args.timeout,
    )
    purls = result.get("purls") or []
    print(f"Published {GROUP_ID}:{ARTIFACT_ID}:{version} (purls={purls})", flush=True)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, RuntimeError) as err:
        print(f"::error::{err}", file=sys.stderr)
        raise SystemExit(1)
