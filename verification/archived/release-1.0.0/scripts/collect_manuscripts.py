#!/usr/bin/env python3
"""Collect the three built manuscripts in one bookmarked PDF.

Requires pypdf; see requirements-docs.txt. Author: Komorebi P.
"""
from __future__ import annotations

import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

import pypdf

ROOT = Path(__file__).resolve().parents[1]
PARTS = (
    ("Komorebi_Invariant_Subspaces", "Main manuscript: positive simultaneous interval operator"),
    ("Komorebi_Atomic_Sequence_Spaces", "Companion: atomic sequence spaces"),
    ("Komorebi_Coupled_Nilpotent_Blocks", "Companion: coupled nilpotent blocks on the half-line"),
)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    writer = pypdf.PdfWriter()
    records = []
    for name, title in PARTS:
        path = ROOT / "manuscript" / f"{name}.pdf"
        reader = pypdf.PdfReader(path)
        start = len(writer.pages)
        writer.append(reader, import_outline=False)
        writer.add_outline_item(title, start)
        records.append({"path": str(path.relative_to(ROOT)), "sha256": digest(path),
                        "pages": len(reader.pages), "start_page": start + 1})
    writer.add_metadata({
        "/Title": "Dense polynomial orbits and invariant subspaces: collected manuscripts",
        "/Author": "Komorebi P.",
        "/Subject": "Main manuscript and two complete companions; release 1.0.0",
        "/Creator": f"pypdf {pypdf.__version__}; collect_manuscripts.py",
    })
    output = ROOT / "manuscript/Komorebi_Collected_Manuscripts.pdf"
    with output.open("wb") as stream:
        writer.write(stream)
    report = {
        "created_at_utc": datetime.now(timezone.utc).isoformat(),
        "status": "passed", "pypdf": pypdf.__version__, "parts": records,
        "pages": len(writer.pages), "output": str(output.relative_to(ROOT)),
        "output_sha256": digest(output),
        "scope": "Concatenation of the three built PDFs, with navigation bookmarks. No mathematical text added.",
    }
    evidence = ROOT / "verification/current/collected-pdf.json"
    evidence.parent.mkdir(parents=True, exist_ok=True)
    evidence.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Collected {len(writer.pages)} pages into {output.relative_to(ROOT)}")


if __name__ == "__main__":
    main()

