#!/usr/bin/env python3
"""Validate and stamp lockstep versions for adapters/rust/Cargo.toml.

Melpomene releases use CalVer tags `vYYYY.MM.PATCH` (or `YYYY.MM.PATCH`).
Cargo strictly enforces SemVer 2.0.0 (no leading zeroes on numeric components),
so January-September months `01`..`09` are normalized to `1`..`9`
(e.g. `v2027.01.0` -> `2027.1.0`).
"""

from __future__ import annotations

import argparse
import pathlib
import re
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


def read_package_version(cargo_toml: pathlib.Path) -> str:
    data = tomllib.loads(cargo_toml.read_text(encoding="utf-8"))
    version = data.get("package", {}).get("version")
    if not isinstance(version, str) or not version:
        raise ValueError(f"Missing [package].version in {cargo_toml}")
    return version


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

    cargo_toml.write_text("".join(out), encoding="utf-8")
    actual = read_package_version(cargo_toml)
    if actual != new_version:
        raise ValueError(
            f"Post-stamp verification failed for {cargo_toml}: expected {new_version!r}, got {actual!r}"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--manifest",
        type=pathlib.Path,
        default=pathlib.Path("adapters/rust/Cargo.toml"),
        help="Path to Cargo.toml (default: adapters/rust/Cargo.toml)",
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
        print(crate_version)
        return 0

    expected = args.check_version_file.read_text(encoding="utf-8").strip()
    actual = read_package_version(args.manifest)
    if actual != expected:
        print(
            f"::error::{args.manifest} version {actual!r} must match {args.check_version_file} ({expected!r}).",
            file=sys.stderr,
        )
        return 1
    print(actual)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except ValueError as err:
        print(f"::error::{err}", file=sys.stderr)
        raise SystemExit(1)
