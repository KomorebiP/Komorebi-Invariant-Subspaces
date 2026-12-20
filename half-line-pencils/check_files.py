"""Verify the bytes distributed in this package using the standard library."""
import hashlib
from pathlib import Path

base = Path(__file__).resolve().parent
entries = (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
for line in entries:
    expected, name = line.split("  ", 1)
    path = (base / name).resolve()
    if base not in path.parents or not path.is_file():
        raise SystemExit(f"Invalid or missing file: {name}")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != expected:
        raise SystemExit(f"Digest mismatch: {name}")
print(f"All {len(entries)} file digests match.")
