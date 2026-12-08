#!/usr/bin/env python3
"""Check delivered files against the finite-002 provenance manifest."""

import hashlib
import json
from pathlib import Path
import sys


def main():
    root = Path(__file__).resolve().parent.parent
    manifest_path = root / "python/results/finite-002/manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    failures = []
    if manifest.get("schema_version") != 2 or manifest["run"]["status"] != "completed":
        failures.append("Manifest is not a completed version-2 run")
    for kind, artifacts in (("input", manifest["input_artifacts"]),
                            ("output", manifest["outputs"])):
        for artifact in artifacts:
            path = (root / artifact["path"]).resolve()
            if root not in path.parents or not path.is_file():
                failures.append(f"Missing or invalid {kind}: {artifact['path']}")
                continue
            actual = hashlib.sha256(path.read_bytes()).hexdigest()
            if actual != artifact["sha256"]:
                failures.append(f"Changed {kind}: {artifact['path']}")
            if kind == "input" and artifact.get("sha256_after") != artifact["sha256"]:
                failures.append(f"Input changed during recorded run: {artifact['path']}")
    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print("PASS: all four execution inputs and all three recorded outputs match their SHA-256 hashes.")
    print("This checks provenance only; it does not rerun or prove the mathematics.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
