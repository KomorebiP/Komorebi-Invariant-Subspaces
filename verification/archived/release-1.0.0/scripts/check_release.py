#!/usr/bin/env python3
"""Check this release's files, links, and recorded source correspondence.

This is a package check. It does not compile Lean or rerun mathematical tests.
Author: Komorebi P.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
NAMES = (
    "Komorebi_Invariant_Subspaces",
    "Komorebi_Atomic_Sequence_Spaces",
    "Komorebi_Coupled_Nilpotent_Blocks",
)
REQUIRED = (
    "README.md", "RELEASE_STATUS.md", "CITATION.cff", "CHANGELOG.md",
    "RIGHTS.md", "THIRD_PARTY_NOTICES.md", ".github/workflows/verify.yml",
    "docs/THEOREM_MAP.md", "docs/REPRODUCIBILITY.md", "docs/PROVENANCE.md",
    "docs/SOURCE_VERIFICATION.md", "docs/FINAL_REVIEW.md",
    "python/README.md", "python/contract.json", "python/verify.py",
    "python/check_provenance.py", "python/results/finite-002/results.json",
    "python/results/finite-002/manifest.json",
    "scripts/replay_lean.py", "scripts/build_manuscripts.py",
    "lean-lp/lean-toolchain", "lean-lp/lake-manifest.json",
    "lean-atomic/DEPENDENCIES.json", "lean-atomic/CheckSignedDependencies.lean",
    "lean-lp/KomorebiLp/PositiveCompanion/LICENSE",
    "LICENSES/Apache-2.0-Anthropic.txt", "LICENSES/Anthropic-NOTICE.txt",
    "LICENSES/Apache-2.0-Tradacete.txt", "LICENSES/Apache-2.0-CoolRmal.txt",
    "verification/current/source-preservation.json",
    "verification/current/lean-lp/status.json",
    "verification/current/lean-atomic/status.json",
    "verification/current/pdf-build.json",
    "verification/current/collected-pdf.json",
    "verification/current/pdf-visual-review.json",
    "verification/review/reconciliation.json",
) + tuple(f"manuscript/{name}.{suffix}" for name in NAMES for suffix in ("tex", "pdf"))


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    checks = []

    def record(name: str, errors: list[str], **details) -> None:
        checks.append({"name": name, "status": "failed" if errors else "passed",
                       "errors": errors, **details})

    missing = [name for name in REQUIRED if not (ROOT / name).is_file()]
    record("required_files", missing, count=len(REQUIRED))

    errors = []
    checked_links = 0
    generated_report = ROOT / "verification/current/package-check.json"
    # Review passes and archived logs quote source paths from earlier snapshots.
    # Live documentation links must resolve within the delivered repository.
    for path in sorted(ROOT.rglob("*.md")):
        rel = path.relative_to(ROOT)
        if any(part in {"build", ".lake", ".git", "__pycache__"} for part in rel.parts):
            continue
        if rel.parts[:2] in (("verification", "review"), ("verification", "archived")):
            continue
        for raw in re.findall(r"\[[^\]]*\]\(([^)]+)\)", path.read_text()):
            target = raw.strip().split(' "', 1)[0].strip("<>")
            parsed = urlsplit(target)
            if parsed.scheme or parsed.netloc or not parsed.path:
                continue
            candidate = (path.parent / unquote(parsed.path)).resolve()
            checked_links += 1
            # This one report is written by the current invocation after the
            # checks finish; it need not exist before the first package check.
            if not candidate.is_relative_to(ROOT) or (
                    candidate != generated_report and not candidate.exists()):
                errors.append(f"{rel}: unresolved local link {target}")
    record("local_markdown_links", errors, links_checked=checked_links)

    errors = []
    for name in NAMES:
        path = ROOT / "manuscript" / f"{name}.tex"
        if not path.exists():
            continue
        source = path.read_text()
        if r"\author{Komorebi P.}" not in source:
            errors.append(f"{path.name}: author metadata missing")
        if "pdfauthor={Komorebi P.}" not in source:
            errors.append(f"{path.name}: PDF author metadata missing")
    record("manuscript_authorship", errors, author="Komorebi P.")

    lean_files = [p for folder in ("lean-lp", "lean-atomic")
                  for p in (ROOT / folder).rglob("*.lean") if ".lake" not in p.parts]
    record("lean_inventory", [] if len(lean_files) == 126 else
           [f"expected 126 packaged Lean files, found {len(lean_files)}"], count=len(lean_files))

    for mode, count in (("lp", 103), ("atomic", 55)):
        errors = []
        path = ROOT / "verification/current" / f"lean-{mode}" / "status.json"
        if not path.exists():
            record(f"recorded_lean_{mode}", ["missing fresh receipt"])
            continue
        receipt = json.loads(path.read_text())
        if receipt.get("status") != "passed" or receipt.get("kernel_checked") is not True:
            errors.append("receipt does not record a successful kernel replay")
        hashes = receipt.get("source_sha256", {})
        if len(hashes) != count:
            errors.append(f"expected {count} replayed source hashes, found {len(hashes)}")
        for module, expected in hashes.items():
            relative = Path(module.replace(".", "/") + ".lean")
            candidates = [ROOT / folder / relative for folder in ("lean-lp", "lean-atomic")]
            if not any(p.is_file() and digest(p) == expected for p in candidates):
                errors.append(f"{module}: current source does not match recorded hash")
        axioms = receipt.get("axioms", [])
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if not axioms:
            errors.append("empty axiom audit")
        for item in axioms:
            unexpected = set(item.get("axioms", [])) - allowed
            if unexpected:
                errors.append(f"{item.get('declaration')}: unexpected axioms {sorted(unexpected)}")
        record(f"recorded_lean_{mode}", errors, sources=len(hashes), axiom_records=len(axioms))

    errors = []
    path = ROOT / "verification/current/source-preservation.json"
    if path.exists():
        receipt = json.loads(path.read_text())
        entries = receipt.get("files", [])
        if len(entries) != 126:
            errors.append("source preservation record must cover all 126 packaged Lean files")
        listed = [entry["release_path"] for entry in entries]
        actual = {p.relative_to(ROOT).as_posix() for p in lean_files}
        if len(set(listed)) != len(listed):
            errors.append("duplicate paths in the source preservation record")
        if set(listed) != actual:
            errors.append("source preservation paths do not equal the packaged Lean inventory")
        for entry in entries:
            current = ROOT / entry["release_path"]
            if not current.is_file() or digest(current) != entry["sha256"]:
                errors.append(f"source changed: {entry['release_path']}")
        record("packaged_lean_source_preservation", errors, files=len(entries))
    else:
        record("packaged_lean_source_preservation", ["missing record"])

    errors = []
    path = ROOT / "python/results/finite-002/results.json"
    if path.exists():
        receipt = json.loads(path.read_text())
        groups = receipt.get("checks", [])
        if receipt.get("status") != "passed" or len(groups) != 8 or any(
                item.get("status") != "passed" for item in groups):
            errors.append("finite run must record eight successful suites")
        units = receipt.get("unit_tests", {})
        if units.get("passed") is not True or units.get("count") != 8:
            errors.append("arithmetic benchmark receipt is incomplete")
        before = receipt.get("source_sha256_before", {})
        if before != receipt.get("source_sha256_after") or len(before) != 4:
            errors.append("finite execution source hashes are missing or changed during the run")
        for name, expected in before.items():
            current = ROOT / "python" / name
            if not current.is_file() or digest(current) != expected:
                errors.append(f"finite source changed: {name}")
        record("recorded_finite_checks", errors, suites=len(groups), arithmetic_benchmarks=units.get("count"))
    else:
        record("recorded_finite_checks", ["missing result"])

    errors = []
    path = ROOT / "verification/current/pdf-build.json"
    if path.exists():
        receipt = json.loads(path.read_text())
        entries = receipt.get("files", [])
        if receipt.get("status") != "passed" or len(entries) != 3:
            errors.append("PDF receipt must contain three successful builds")
        for entry in entries:
            if entry.get("status") != "passed":
                errors.append(f"failed PDF entry: {entry.get('source')}")
            for key in ("source", "pdf"):
                current = ROOT / entry.get(key, "missing")
                if not current.is_file() or digest(current) != entry.get(f"{key}_sha256"):
                    errors.append(f"PDF receipt no longer matches {entry.get(key)}")
        record("recorded_pdf_builds", errors, manuscripts=len(entries))
    else:
        record("recorded_pdf_builds", ["missing receipt"])

    errors = []
    path = ROOT / "verification/current/collected-pdf.json"
    if path.exists():
        receipt = json.loads(path.read_text())
        parts = receipt.get("parts", [])
        if receipt.get("status") != "passed":
            errors.append("collected manuscript receipt is not successful")
        expected_parts = [f"manuscript/{name}.pdf" for name in NAMES]
        if [part.get("path") for part in parts] != expected_parts:
            errors.append("collected manuscript parts do not match the three individual PDFs in order")
        for part in parts:
            current = ROOT / part["path"]
            if not current.is_file() or digest(current) != part.get("sha256"):
                errors.append(f"collected manuscript input changed: {part['path']}")
        current = ROOT / receipt.get("output", "missing")
        if not current.is_file() or digest(current) != receipt.get("output_sha256"):
            errors.append("collected manuscript output changed")
        record("collected_pdf_correspondence", errors, parts=len(parts))
    else:
        record("collected_pdf_correspondence", ["missing receipt"])

    report = {
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "status": "failed" if any(c["status"] == "failed" for c in checks) else "passed",
        "scope": "Package inventory, live local links, and recorded source correspondence. No Lean compilation, mathematical rerun, or external website authentication.",
        "checker_sha256": digest(Path(__file__)),
        "checks": checks,
    }
    output = ROOT / "verification/current/package-check.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n")
    for check in checks:
        print(f"{check['status'].upper()}: {check['name']}")
        for error in check["errors"]:
            print(f"  {error}")
    print(f"Report: {output.relative_to(ROOT)}")
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
