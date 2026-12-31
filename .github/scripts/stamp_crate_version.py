#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.14"
# dependencies = []
# ///
"""Validate and stamp lockstep versions for adapters/rust/Cargo.toml.

Melpomene releases use CalVer tags `vYYYY.MM.PATCH` (or `YYYY.MM.PATCH`).
Cargo strictly enforces SemVer 2.0.0 (no leading zeroes on numeric components),
so January-September months `01`..`09` are normalized to `1`..`9`
(e.g. `v2027.01.0` -> `2027.1.0`).
"""

import argparse
import json
import pathlib
import re
import subprocess
import sys
import tomllib

TAG_RE = re.compile(r"^v?([1-9][0-9]{3})\.(0[1-9]|1[0-2])\.(0|[1-9][0-9]*)$")
TABLE_HEADER_RE = re.compile(r"^\s*\[(?:\[)?\s*[A-Za-z0-9_.-]")
PACKAGE_HEADER_RE = re.compile(r"^\s*\[\s*package\s*\]\s*(?:#.*)?$")
VERSION_LINE_RE = re.compile(
    r'^(\s*version\s*=\s*)(?:"[^"]*"|\'[^\']*\')(\s*(?:#.*)?)$'
)


def tag_to_crate_version(tag: str) -> str:
    match = TAG_RE.match(tag.strip())
    if not match:
        raise ValueError(
            f"Release tag {tag!r} must match YYYY.MM.PATCH (with optional leading 'v')."
        )
    year, month, patch = match.groups()
    return f"{year}.{int(month)}.{patch}"


def read_package_version_text(toml_text: str, source: str) -> str:
    data = tomllib.loads(toml_text)
    version = data.get("package", {}).get("version")
    if not isinstance(version, str) or not version:
        raise ValueError(f"Missing [package].version in {source}")
    return version


def read_package_version(cargo_toml: pathlib.Path) -> str:
    return read_package_version_text(
        cargo_toml.read_text(encoding="utf-8"), str(cargo_toml)
    )


def verify_cargo_metadata(cargo_toml: pathlib.Path, expected_version: str) -> None:
    raw = subprocess.check_output(
        [
            "cargo",
            "metadata",
            "--offline",
            "--no-deps",
            "--format-version",
            "1",
            "--manifest-path",
            str(cargo_toml),
        ],
        text=True,
    )
    packages = json.loads(raw).get("packages", [])
    if len(packages) != 1:
        raise ValueError(
            f"Expected 1 package in cargo metadata for {cargo_toml}, got {len(packages)}"
        )
    actual = packages[0].get("version")
    if actual != expected_version:
        raise ValueError(
            f"cargo metadata version mismatch for {cargo_toml}: expected {expected_version!r}, got {actual!r}"
        )


def stamp_package_version(cargo_toml: pathlib.Path, new_version: str) -> None:
    lines = cargo_toml.read_text(encoding="utf-8").splitlines(keepends=True)
    in_package = False
    replaced = 0
    out: list[str] = []

    for line in lines:
        if TABLE_HEADER_RE.match(line):
            in_package = bool(PACKAGE_HEADER_RE.match(line))
            out.append(line)
            continue
        if in_package:
            body = line.rstrip("\r\n")
            ending = line[len(body) :]
            m = VERSION_LINE_RE.match(body)
            if m:
                out.append(f'{m.group(1)}"{new_version}"{m.group(2)}{ending}')
                replaced += 1
                continue
        out.append(line)

    if replaced != 1:
        raise ValueError(
            f"Expected exactly 1 [package].version assignment in {cargo_toml}, found {replaced}"
        )

    rendered = "".join(out)
    parsed = read_package_version_text(rendered, str(cargo_toml))
    if parsed != new_version:
        raise ValueError(
            f"Pre-write verification failed for {cargo_toml}: expected {new_version!r}, got {parsed!r}"
        )
    cargo_toml.write_text(rendered, encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--manifest",
        type=pathlib.Path,
        default=pathlib.Path("adapters/rust/Cargo.toml"),
        help="Path to Cargo.toml (default: adapters/rust/Cargo.toml)",
    )
    parser.add_argument(
        "--verify-cargo",
        action="store_true",
        help="Verify the resolved version via `cargo metadata --offline --no-deps`",
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--tag",
        help="Release tag (e.g. v2026.12.8 or v2027.01.0) to normalize and stamp",
    )
    mode.add_argument(
        "--check-version-file",
        type=pathlib.Path,
        help="Verify [package].version matches the contents of this VERSION file",
    )
    args = parser.parse_args(argv)

    if args.tag is not None:
        crate_version = tag_to_crate_version(args.tag)
        stamp_package_version(args.manifest, crate_version)
    else:
        expected = args.check_version_file.read_text(encoding="utf-8").strip()
        crate_version = read_package_version(args.manifest)
        if crate_version != expected:
            raise ValueError(
                f"{args.manifest} version {crate_version!r} must match {args.check_version_file} ({expected!r})."
            )

    if args.verify_cargo:
        verify_cargo_metadata(args.manifest, crate_version)

    print(crate_version)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, subprocess.CalledProcessError) as err:
        print(f"::error::{err}", file=sys.stderr)
        raise SystemExit(1)
