#!/usr/bin/env python3
"""Build the three manuscript PDFs and record their source/output hashes.

Author: Komorebi P.
Requires Tectonic or a TeX Live installation with latexmk.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCES = (
    "Komorebi_Invariant_Subspaces",
    "Komorebi_Atomic_Sequence_Spaces",
    "Komorebi_Coupled_Nilpotent_Blocks",
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", choices=("auto", "tectonic", "latexmk"), default="auto")
    parser.add_argument("--only", choices=SOURCES)
    args = parser.parse_args()
    engine = args.engine
    if engine == "auto":
        engine = "tectonic" if shutil.which("tectonic") else "latexmk"
    if not shutil.which(engine):
        parser.error(f"{engine} is not installed; install Tectonic or TeX Live with latexmk")
    build = ROOT / "build/pdf"
    evidence = ROOT / "verification/current"
    build.mkdir(parents=True, exist_ok=True)
    evidence.mkdir(parents=True, exist_ok=True)
    report = {
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "engine": engine,
        "status": "passed",
        "files": [],
        "scope": "Compilation and log checks; visual inspection is recorded separately.",
    }
    for name in ((args.only,) if args.only else SOURCES):
        source = ROOT / "manuscript" / f"{name}.tex"
        if engine == "tectonic":
            cmd = [engine, "--keep-logs", "--outdir", str(build), str(source)]
        else:
            cmd = [engine, "-pdf", "-interaction=nonstopmode", "-halt-on-error",
                   "-file-line-error", f"-outdir={build}", str(source)]
        print(f"Building {source.name} with {engine}", flush=True)
        result = subprocess.run(cmd, cwd=ROOT / "manuscript", text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (evidence / f"{name}-build.log").write_text(result.stdout)
        log_file = build / f"{name}.log"
        log = log_file.read_text(errors="replace") if log_file.exists() else result.stdout
        problems = [line for line in log.splitlines() if any(token in line for token in (
            "Overfull ", "Undefined control sequence", "undefined references",
            "undefined citations", "Missing character:")) or
            re.search(r"LaTeX Warning: (?:Citation|Reference).*undefined", line)]
        pdf = build / f"{name}.pdf"
        item = {"source": str(source.relative_to(ROOT)), "source_sha256": sha256(source),
                "returncode": result.returncode, "layout_or_reference_warnings": problems}
        if result.returncode != 0 or not pdf.exists() or problems:
            report["status"] = "failed"
            item["status"] = "failed"
            print(result.stdout[-5000:], file=sys.stderr)
        else:
            target = source.with_suffix(".pdf")
            shutil.copyfile(pdf, target)
            item.update(status="passed", pdf=str(target.relative_to(ROOT)),
                        pdf_sha256=sha256(target), pdf_size_bytes=target.stat().st_size)
            print(f"Built {target.name}: {target.stat().st_size} bytes", flush=True)
        report["files"].append(item)
    output = evidence / (f"pdf-build-{args.only}.json" if args.only else "pdf-build.json")
    output.write_text(json.dumps(report, indent=2) + "\n")
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
