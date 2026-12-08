#!/usr/bin/env python3
"""Reconstruct the current edited manuscript from the frozen combined source.
Author: Komorebi P. The earlier three-paper assembly is archived in release-1.1.0.
"""
import hashlib, json
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
def digest(s): return hashlib.sha256(s.encode()).hexdigest()
def reconstruct():
    rec = json.loads((ROOT / "verification/current/editorial-edits.json").read_text())
    base = (ROOT / rec["base"]).read_text()
    if digest(base) != rec["base_sha256"]: raise ValueError("Historical source hash mismatch")
    lines = base.splitlines(keepends=True)
    for h in reversed(rec["hunks"]):
        if lines[h["start"]:h["end"]] != h["before"]: raise ValueError("Edit context mismatch")
        lines[h["start"]:h["end"]] = h["after"]
    result = "".join(lines)
    if digest(result) != rec["source_sha256"]: raise ValueError("Editorial output hash mismatch")
    return rec, result
if __name__ == "__main__":
    rec, result = reconstruct()
    (ROOT / rec["source"]).write_text(result)
    print("Reconstructed final manuscript; source hash matches.")
