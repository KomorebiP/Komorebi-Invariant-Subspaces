#!/usr/bin/env python3
"""Create a source-release ZIP with a SHA-256 payload manifest.

Run the package checker before freezing the payload. Excludes dependency caches,
compiler outputs, and new local run directories. Author: Komorebi P.
"""
from __future__ import annotations

import argparse
import hashlib
import subprocess
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SKIP_DIRS = {".git", ".lake", "build", ".upstream", "__pycache__", ".pytest_cache"}
SKIP_SUFFIXES = {".pyc", ".pyo", ".olean", ".ilean", ".o", ".aux", ".out", ".toc",
                 ".fls", ".fdb_latexmk", ".xdv"}


def payload() -> list[Path]:
    files = []
    for path in ROOT.rglob("*"):
        relative = path.relative_to(ROOT)
        if not path.is_file() or any(part in SKIP_DIRS for part in relative.parts):
            continue
        if path.suffix in SKIP_SUFFIXES or path.name.endswith(".synctex.gz"):
            continue
        if relative.parts[:2] == ("python", "results") and relative.parts[2] != "finite-002":
            continue
        if relative.as_posix() == "SHA256SUMS.txt":
            continue
        files.append(path)
    return sorted(files, key=lambda p: p.relative_to(ROOT).as_posix())


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    if output.is_relative_to(ROOT):
        parser.error("the ZIP output must be outside the source directory")
    subprocess.run([sys.executable, str(ROOT / "scripts/check_release.py")], check=True)
    files = payload()
    manifest = ROOT / "SHA256SUMS.txt"
    manifest.write_text("".join(
        f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.relative_to(ROOT).as_posix()}\n"
        for path in files))
    files.append(manifest)
    output.parent.mkdir(parents=True, exist_ok=True)
    prefix = "Komorebi_Invariant_Subspaces_v1.1.1"
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path in sorted(files):
            info = zipfile.ZipInfo(f"{prefix}/{path.relative_to(ROOT).as_posix()}", (2026, 12, 7, 12, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, path.read_bytes())
    print(f"Packaged {len(files)} files: {output}")
    print(f"SHA256: {hashlib.sha256(output.read_bytes()).hexdigest()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
