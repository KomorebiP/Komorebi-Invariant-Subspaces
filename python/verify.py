#!/usr/bin/env python3
"""Run bounded, deterministic finite checks and write their exact-scope report."""

import argparse
import datetime
import hashlib
import json
from pathlib import Path
import platform
import sys
import time
import traceback
import unittest

from checks import CHECKS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True,
                        help="JSON result path; its parent must already exist")
    parser.add_argument("--unit-tests", action="store_true",
                        help="also run the eight hand-computable arithmetic benchmarks")
    args = parser.parse_args()
    started = time.perf_counter()
    root = Path(__file__).resolve().parent
    artifacts = [root / name for name in ("exact.py", "checks.py", "test_exact.py", "verify.py")]
    hashes_before = {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in artifacts}
    result = {
        "schema_version": 1,
        "title": "Exact finite verification companion",
        "started_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "python": platform.python_version(),
        "platform": platform.platform(),
        "arithmetic": "fractions.Fraction; exact radical sums with certified rational enclosures for square-root weights",
        "randomness": {"used": False},
        "source_sha256_before": hashes_before,
        "status": "running",
        "checks": [],
        "non_claims": [
            "No proof of an infinite-dimensional existence, cyclicity, interpolation, or limiting theorem is supplied by these computations.",
            "Only the finite domains and exponents explicitly listed in each result were checked.",
            "The code neither constructs the full atomic tower nor evaluates its limiting operator.",
            "No Lean build, Lean axiom audit, external theorem verification, or upstream historical replay is performed here.",
            "All matrices and sampled vectors are real. Complex scalar cases are not exhaustively computed.",
        ],
    }
    try:
        if args.unit_tests:
            tests = unittest.defaultTestLoader.discover(str(root), pattern="test_exact.py")
            tested = unittest.TextTestRunner(verbosity=2).run(tests)
            result["unit_tests"] = {"count": tested.testsRun, "failures": len(tested.failures),
                                    "errors": len(tested.errors), "passed": tested.wasSuccessful()}
            if not tested.wasSuccessful():
                raise AssertionError("Arithmetic benchmarks failed")
        for check in CHECKS:
            tick = time.perf_counter()
            print(f"RUN {check.__name__}", flush=True)
            item = check()
            item["runtime_seconds"] = round(time.perf_counter() - tick, 6)
            result["checks"].append(item)
            print(f"PASS {item['name']}: {item['cases']} stated cases", flush=True)
        result["status"] = "passed"
        result["outcome"] = "implementation and finite assertion verified in the stated range"
    except Exception as error:
        result["status"] = "failed"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
        traceback.print_exc()
    result["source_sha256_after"] = {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in artifacts}
    if result["source_sha256_after"] != hashes_before:
        result["status"] = "inputs-changed"
    result["runtime_seconds"] = round(time.perf_counter() - started, 6)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"RESULT {result['status']}; {len(result['checks'])} completed check groups", flush=True)
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
