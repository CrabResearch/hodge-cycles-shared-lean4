#!/usr/bin/env python3
"""Four-gate kernel verification runner (runs on GCP Linux).

Gates:
1. Forbidden-construct scan + spec-lock SHA-256 check
2. `lake build` with `--trust=0` + `lake env leanchecker --fresh`
3. `#print axioms` exact audit (strictly subset of standard 3 axioms)
4. Optional `comparator` check + `lean4export` + `nanoda` independent Rust kernel replay
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd: list[str], cwd: Path = ROOT, check: bool = True) -> subprocess.CompletedProcess[str]:
    print(f"+ {' '.join(cmd)}", flush=True)
    return subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=check)


def parse_axioms(text: str) -> dict[str, set[str]]:
    out: dict[str, set[str]] = {}
    for name, axs in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", text, re.M):
        out[name] = {a.strip() for a in axs.split(",") if a.strip()}
    for name in re.findall(r"^'([^']+)' does not depend on any axioms$", text, re.M):
        out.setdefault(name, set())
    return out


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--module", required=True, help="Root Lean module to build and verify (e.g. WeilRanks.Thm51)")
    p.add_argument("--theorems", nargs="*", default=[], help="Fully qualified theorem names for #print axioms")
    p.add_argument("--comparator-json", type=Path, default=None)
    p.add_argument("--nanoda-bin", type=Path, default=Path("/opt/tools/bin/nanoda"))
    p.add_argument("--run-nanoda", action="store_true")
    p.add_argument("--allow-sorry-in-specs", action="store_true")
    args = p.parse_args()

    # Gate 1: spec lock & forbidden scan
    if (ROOT / "blueprint" / "spec_lock.json").exists():
        r = run([sys.executable, "tools/hodge_dag.py", "check-specs"], check=False)
        if r.returncode != 0:
            print(r.stdout + r.stderr, file=sys.stderr)
            return 1
    scan_cmd = [sys.executable, "tools/hodge_dag.py", "scan-forbidden"]
    if args.allow_sorry_in_specs:
        scan_cmd.append("--allow-sorry-in-specs")
    r = run(scan_cmd, check=False)
    if r.returncode != 0:
        print(r.stdout + r.stderr, file=sys.stderr)
        return 1

    # Gate 2: lake build + leanchecker --fresh
    r = run(["lake", "build", args.module], check=False)
    if r.returncode != 0:
        print(r.stdout + r.stderr, file=sys.stderr)
        return 2
    r = run(["lake", "env", "leanchecker", "--fresh", args.module], check=False)
    if r.returncode != 0:
        print(r.stdout + r.stderr, file=sys.stderr)
        return 3

    # Gate 3: #print axioms
    if args.theorems:
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
            tf.write(f"import {args.module}\n")
            for thm in args.theorems:
                tf.write(f"#print axioms {thm}\n")
            probe = Path(tf.name)
        try:
            r = run(["lake", "env", "lean", "--trust=0", str(probe)], check=False)
            combined = r.stdout + r.stderr
            print(combined, flush=True)
            if r.returncode != 0:
                return 4
            audited = parse_axioms(combined)
            for thm in args.theorems:
                if thm not in audited:
                    print(f"AXIOM AUDIT FAIL: missing output for {thm}", file=sys.stderr)
                    return 4
                extra = audited[thm] - ALLOWED_AXIOMS
                if extra:
                    print(f"AXIOM AUDIT FAIL: {thm} uses disallowed axioms {sorted(extra)}", file=sys.stderr)
                    return 4
            print(f"AXIOM AUDIT OK: {len(args.theorems)} theorem(s) strictly within {sorted(ALLOWED_AXIOMS)}")
        finally:
            probe.unlink(missing_ok=True)

    # Gate 4a: Comparator
    if args.comparator_json:
        r = run(["lake", "env", "comparator", str(args.comparator_json)], check=False)
        print(r.stdout + r.stderr, flush=True)
        if r.returncode != 0:
            return 5

    # Gate 4b: lean4export + nanoda
    if args.run_nanoda:
        if not args.nanoda_bin.is_file():
            print(f"NANODA FAIL: missing {args.nanoda_bin}", file=sys.stderr)
            return 6
        with tempfile.TemporaryDirectory() as td:
            exp_path = Path(td) / "solution.export"
            cfg_path = Path(td) / "nanoda.json"
            exp_cmd = ["lake", "env", "lean4export", args.module]
            if args.theorems:
                exp_cmd.extend(["--", *args.theorems])
            print(f"+ {' '.join(exp_cmd)} > {exp_path}", flush=True)
            with exp_path.open("w", encoding="utf-8") as ef:
                proc = subprocess.run(exp_cmd, cwd=ROOT, stdout=ef, stderr=subprocess.PIPE, text=True)
            if proc.returncode != 0:
                print(proc.stderr, file=sys.stderr)
                return 6
            cfg = {
                "export_file_path": str(exp_path),
                "use_stdin": False,
                "num_threads": 4,
                "permitted_axioms": sorted(ALLOWED_AXIOMS),
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            }
            cfg_path.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
            r = run([str(args.nanoda_bin), str(cfg_path)], check=False)
            print(r.stdout + r.stderr, flush=True)
            if r.returncode != 0:
                return 6

    print(f"ALL REQUESTED GATES PASSED for {args.module}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
