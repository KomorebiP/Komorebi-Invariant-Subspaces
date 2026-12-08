#!/usr/bin/env python3
"""Reproduce the two pinned Lean developments and reject nonstandard axioms.

Author: Komorebi P.
Python 3.10+; standard library only. Requires Git, elan/Lake, and network access
for the documented dependencies. No compiler or package version is upgraded.
Run from any directory. --plan performs an import/command inspection only.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
PINS = {
    "lp": {"lean": "4.34.1", "mathlib": "d13f23b723b8a846827a245b89c10fc7d3f11612"},
    "atomic": {"lean": "4.37.0-rc2", "mathlib": "0c200c9b54fe785fbaeea52be8f47c60245788bc",
               "lin": "370686330be62860af62527c9f4aa1683fb56afe"},
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ATOMIC_TARGETS = [
    "KomorebiLp.AtomicFinite", "KomorebiOrderTwoInterpolation",
    "KomorebiAtomicCharts", "KomorebiAtomicEndpointFields", "KomorebiAtomicGridChart",
    "CheckSignedDependencies", "KomorebiAtomicRealSeqLp", "KomorebiAtomicC0",
    "KomorebiAtomicWeakEllInfinity", "KomorebiAtomicRescaling",
]
UPSTREAM_TARGETS = ["TransitiveOperators.SeqSpace.RecordCyclic",
                    "TransitiveOperators.SeqSpace.ConstructionStep",
                    "TransitiveOperators.SeqSpace.Weights",
                    "TransitiveOperators.SeqSpace.HypTargets"]
LP_FINAL = "KomorebiLp.PositiveTheorem.positive_simultaneous_lp"
LP_REQUIRED = {
    LP_FINAL, "KomorebiLp.CommonLimits.operator_spec",
    "KomorebiLp.CommonLimits.agrees", "KomorebiLp.CommonLimits.restricts_real",
}
ATOMIC_FINAL = {
    "KomorebiAtomic.exists_signed_seqLp_dense_polynomial_orbits",
    "KomorebiAtomic.exists_real_seqLp", "KomorebiAtomic.exists_real_c0",
    "KomorebiAtomic.exists_complex_c0", "KomorebiAtomic.exists_real_weakStar_ellInfinity",
    "KomorebiAtomic.exists_complex_weakStar_ellInfinity",
}


def strip_lean_comments(text: str) -> str:
    """Remove nested comments and strings while retaining newlines for locators."""
    result, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i): depth += 1; i += 2
            elif text.startswith("-/", i): depth -= 1; i += 2
            else: result.append("\n" if text[i] == "\n" else " "); i += 1
        elif text.startswith("/-", i): depth = 1; i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            result.append(" "); i += 1
            while i < len(text):
                if text[i] == "\\": i += 2
                elif text[i] == '"': i += 1; break
                else: result.append("\n" if text[i] == "\n" else " "); i += 1
        else: result.append(text[i]); i += 1
    if depth: raise RuntimeError("Unclosed Lean block comment")
    return "".join(result)


def inventory(lp_root: Path) -> dict[str, tuple[Path, Path]]:
    modules = {}
    for root in (lp_root, ROOT / "lean-atomic"):
        for path in sorted(root.rglob("*.lean")):
            if ".lake" in path.parts: continue
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            if name in modules: raise RuntimeError(f"Duplicate local module: {name}")
            code = strip_lean_comments(path.read_text(encoding="utf-8"))
            if re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", code):
                raise RuntimeError(f"Unproved declaration/token in {path}")
            modules[name] = (path, root)
    return modules


def import_order(modules: dict, targets: list[str]) -> list[str]:
    ordered, visiting, visited = [], set(), set()
    def visit(name):
        if name in visited: return
        if name in visiting: raise RuntimeError(f"Import cycle at {name}")
        if name not in modules: raise RuntimeError(f"Missing local module: {name}")
        visiting.add(name)
        source = strip_lean_comments(modules[name][0].read_text(encoding="utf-8"))
        for line in source.splitlines():
            if not re.match(r"^\s*import\s", line): continue
            for dependency in line.split()[1:]:
                if dependency in modules: visit(dependency)
                elif dependency.startswith("Komorebi"):
                    raise RuntimeError(f"{name} imports missing {dependency}")
        visiting.remove(name); visited.add(name); ordered.append(name)
    for target in targets: visit(target)
    return ordered


def mathlib_imports(modules: dict, ordered: list[str]) -> list[str]:
    imports = set()
    for name in ordered:
        code = strip_lean_comments(modules[name][0].read_text(encoding="utf-8"))
        for line in code.splitlines():
            if re.match(r"^\s*import\s", line):
                imports.update(token for token in line.split()[1:]
                               if token == "Mathlib" or token.startswith("Mathlib."))
    # Importing the umbrella really does require the entire pinned Mathlib cache.
    return ["Mathlib"] if "Mathlib" in imports else sorted(imports)


def parse_axioms(text: str, required: set[str]) -> list[dict]:
    records = []
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text):
        axioms = {v.strip() for v in body.split(",") if v.strip()}
        extra = axioms - ALLOWED_AXIOMS
        if extra: raise RuntimeError(f"Unexpected axioms for {name}: {sorted(extra)}")
        records.append({"declaration": name, "axioms": sorted(axioms)})
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        records.append({"declaration": name, "axioms": []})
    missing = required - {r["declaration"] for r in records}
    if missing: raise RuntimeError(f"Missing final theorem axiom output: {sorted(missing)}")
    return records


class Runner:
    def __init__(self, directory: Path):
        directory.mkdir(parents=True, exist_ok=True)
        self.directory, self.steps = directory, []
        self.env = dict(os.environ)
        # Prevent another checkout's precompiled modules shadowing the pins.
        self.env.pop("LEAN_PATH", None)
        self.env.pop("LEAN_SRC_PATH", None)

    def run(self, command: list[str], cwd: Path, *, env=None) -> str:
        label = f"{len(self.steps)+1:02d}"
        logfile = self.directory / f"{label}.log"
        print(f"[{label}] {subprocess.list2cmdline(command)}", flush=True)
        start = time.monotonic()
        chunks = []
        with logfile.open("w", encoding="utf-8") as log:
            process = subprocess.Popen(command, cwd=cwd, env=env or self.env,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                       text=True, encoding="utf-8", errors="replace")
            assert process.stdout is not None
            for line in process.stdout:
                log.write(line); log.flush(); chunks.append(line)
                print(line, end="", flush=True)
            code = process.wait()
        self.steps.append({"command": command, "cwd": str(cwd), "exit_code": code,
                           "seconds": round(time.monotonic()-start, 3), "log": logfile.name})
        if code: raise RuntimeError(f"Command failed with exit {code}; see {logfile}")
        return "".join(chunks)


def check_manifest(project: Path, mode: str):
    manifest = json.loads((project / "lake-manifest.json").read_text())
    entries = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    if len(entries) != 1 or entries[0]["rev"] != PINS[mode]["mathlib"]:
        raise RuntimeError(f"Wrong Mathlib pin in {project}")
    expected = f"leanprover/lean4:v{PINS[mode]['lean']}"
    if (project / "lean-toolchain").read_text().strip() != expected:
        raise RuntimeError(f"Wrong Lean pin in {project}")


def check_installed_dependencies(project: Path) -> list[dict]:
    """Confirm every pinned Git dependency, including its tracked working tree."""
    manifest = json.loads((project / "lake-manifest.json").read_text())
    packages_root = project / manifest.get("packagesDir", ".lake/packages")
    verified = []
    for package in manifest["packages"]:
        if package.get("type") != "git":
            raise RuntimeError(f"Unexpected non-Git dependency: {package['name']}")
        directory = packages_root / package["name"]
        head = subprocess.check_output(["git","rev-parse","HEAD"],cwd=directory,text=True).strip()
        if head != package["rev"]:
            raise RuntimeError(f"Dependency {package['name']} is at {head}, expected {package['rev']}")
        dirty = subprocess.run(["git","diff","--quiet","HEAD","--"],cwd=directory)
        if dirty.returncode:
            raise RuntimeError(f"Tracked source modified in dependency {package['name']}")
        verified.append({"name":package["name"],"revision":head,"tracked_source_clean":True})
    return verified


def atomic_inner(args):
    # Invoked via `lake env` so Lean sees exactly Lin's package environment.
    modules = inventory(args.lp_root)
    ordered = import_order(modules, ATOMIC_TARGETS)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(args.output) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    for name in ordered:
        source, root = modules[name]
        target = args.output.joinpath(*name.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print(f"Checking {name}", flush=True)
        result = subprocess.run(["lean", f"--root={root}", "-o", str(target), str(source)], env=env)
        if result.returncode: return result.returncode
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["lp", "atomic", "_atomic_inner"])
    parser.add_argument("--lin-project", type=Path, help="Exact pinned Lin Git checkout")
    parser.add_argument("--lp-root", type=Path, default=ROOT / "lean-lp", help="Lp source/build directory")
    parser.add_argument("--output", type=Path, help="Fresh atomic .olean directory; must be empty")
    parser.add_argument("--logs", type=Path, help="Fresh directory for command logs and status JSON")
    parser.add_argument("--skip-cache", action="store_true", help="Use an already populated pinned Mathlib cache")
    parser.add_argument("--plan", action="store_true", help="Print source/import plan; do not run Lean")
    args = parser.parse_args()
    args.lp_root = args.lp_root.resolve()
    if args.mode == "_atomic_inner":
        if args.output is None: parser.error("internal invocation requires --output")
        args.output = args.output.resolve()
        return atomic_inner(args)
    modules = inventory(args.lp_root)
    targets = ["KomorebiLp", "PrintAxioms"] if args.mode == "lp" else ATOMIC_TARGETS
    ordered = import_order(modules, targets)
    if args.plan:
        print(json.dumps({"mode":args.mode, "pins":PINS[args.mode], "local_modules":ordered,
                          "count":len(ordered), "kernel_checked":False}, indent=2))
        return 0
    project = args.lp_root if args.mode == "lp" else args.lin_project
    if project is None: parser.error("atomic replay requires --lin-project")
    project = project.resolve()
    check_manifest(project, args.mode)
    if not shutil.which("lake"): raise RuntimeError("lake is unavailable; install the pinned Lean toolchain with elan")
    timestamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    logdir = (args.logs or ROOT / "build" / f"lean-{args.mode}-{timestamp}").resolve()
    if logdir.exists() and any(logdir.iterdir()): raise RuntimeError("Log directory must be empty")
    runner = Runner(logdir)
    report = {"mode":args.mode, "pins":PINS[args.mode], "started_utc":timestamp,
              "source_sha256":{n:hashlib.sha256(modules[n][0].read_bytes()).hexdigest() for n in ordered},
              "status":"running", "kernel_checked":False}
    try:
        if args.mode == "atomic":
            head = runner.run(["git","rev-parse","HEAD"], project).strip()
            if head != PINS["atomic"]["lin"]: raise RuntimeError("Wrong Lin Git revision")
            runner.run(["git","diff","--exit-code","HEAD","--"], project)
        version = runner.run(["lake","env","lean","--version"], project)
        if not re.search(r"version\s+"+re.escape(PINS[args.mode]["lean"])+r"(?:[ ,)])", version):
            raise RuntimeError("Unexpected Lean executable version")
        if not args.skip_cache:
            runner.run(["lake","exe","cache","get"]+mathlib_imports(modules,ordered), project)
        actual_mathlib = runner.run(["git","rev-parse","HEAD"], project/".lake"/"packages"/"mathlib").strip()
        if actual_mathlib != PINS[args.mode]["mathlib"]: raise RuntimeError("Installed Mathlib differs from the manifest")
        report["installed_dependencies"] = check_installed_dependencies(project)
        if args.mode == "lp":
            runner.run(["lake","build"], project)
            output = runner.run(["lake","env","lean","PrintAxioms.lean"], project)
            required = LP_REQUIRED
        else:
            runner.run(["lake","build"]+["+"+m for m in UPSTREAM_TARGETS], project)
            destination = (args.output or logdir/"olean").resolve()
            if destination.exists() and any(destination.iterdir()):
                raise RuntimeError("Atomic output directory must be empty for a fresh replay")
            destination.mkdir(parents=True, exist_ok=True)
            output = runner.run(["lake","env",sys.executable,str(Path(__file__).resolve()),
                                 "_atomic_inner","--lp-root",str(args.lp_root),
                                 "--output",str(destination)],project)
            required = ATOMIC_FINAL
            if output.count("Verified signed-grid dependencies for ") != 2:
                raise RuntimeError("The signed-grid proof-dependency check did not verify both theorems")
        report["axioms"] = parse_axioms(output, required)
        report.update(status="passed", kernel_checked=True)
    except (OSError, RuntimeError, subprocess.SubprocessError) as error:
        report.update(status="failed", error=str(error))
        raise
    finally:
        report["steps"] = runner.steps
        (logdir/"status.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(f"Pinned {args.mode} replay passed; receipt: {logdir/'status.json'}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RuntimeError, KeyError, ValueError) as error:
        print(f"Replay failed: {error}",file=sys.stderr)
        raise SystemExit(1)
