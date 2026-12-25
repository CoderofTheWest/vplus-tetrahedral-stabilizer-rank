#!/usr/bin/env python3
"""One-command verification harness for the unpacked code archive.

Usage:
  python3 verify_bundle.py            # Run Python standalone verifiers + anchor checks
  python3 verify_bundle.py --lean     # Also run `lake build` and `#print axioms`
"""
from __future__ import annotations

import argparse
import hashlib
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))

ANCHORS = {
    "vplus_tetrahedral_phase1/PHASE1-VPLUS-PROOF-SPEC.md": "986fb086b49ba1b623b39f6e2ef4f4f988e1354b8f24e8a5f1914aa37bf66944",
    "vplus_tetrahedral_phase1/vplus_compact_certificate.json": "9142833f34427c58f16f03fa15c9ca451124f80397034a8e87fe25306510bd60",
    "vplus_tetrahedral_phase1/verify_vplus_compact_standalone.py": "034bbc42104ec627634649823ea7a400a6b433b58bfe036742a92adb1437f274",
    "vplus_tetrahedral_phase1/pair_code_farkas_duals.json": "f122fa0e9bd841e3cf988a48a3710f321ffb1fb10c0614f975178bc369d1aa30",
    "vplus_tetrahedral_phase1/verify_pair_code_duals_standalone.py": "b55abaab24500a2406f0111a133742ca2afc0a98b926bafe963b90b4d537a831",
    "vplus_tetrahedral_phase1/test_mask_end_to_end.py": "1a502b7709610394a66de41a508d1604e6dc738ef129804b20571af6ad721aa9",
    "vplus_tetrahedral_phase2_lean/VPlusTetra.lean": "d0b18dcff8004879794d91cb03794e2247a7e127690e610719fc916667fb15c6",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/Core.lean": "98de08a1e41982ade409d2022f3d47914ea8753fb54e35dea9e067ae108cd066",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/LogBounds.lean": "9914addb6e6c5dc2d448a79aae5d9939e74f6421e9da99705b3359c1a9ed59aa",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/TangProp6.lean": "f7cde8ecac6d6c34f4cedc1a60fc54606f5f0d4ee5fa9b4429a5c6f9dc210591",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/PairCodeObstruction.lean": "93d71e1787982ba45eb8f2d06184f3941aea03dd2a980e0e543e2b77cf1d803d",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/PairCodeMacWilliams.lean": "f8a05ba08807bd7bdfc21948121556154798d49b289873924c913fccc020cdf1",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/PairCodeTheorem.lean": "f038552d08e53632e3269b9a2005e10ed2cfcde66bd3922353c4f22754ec25b1",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/VPlusGeometry.lean": "7f028be5c69e2ff51d1cbeb0851f3dd1aa8387f1646a7c6c7d20566000750917",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/VPlusTrace.lean": "0296ba91663373d7643fe366b181ef712f020dbe4c025dd25d0f41a016b6c522",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/VPlusAnalytic.lean": "0fad1b0786ce4e54cb6f78aea9d02d3e26ee8ec3e8575a45bfe2c0d39c927c1c",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/VPlusInterval.lean": "22c260550569a688c5c5614353243ab8da3b677c90040d42900790f9b6ddc6a6",
    "vplus_tetrahedral_phase2_lean/VPlusTetra/VPlusTheorem.lean": "d149e24f634fe4fde5e0d702d178b6571d7ef62257410b2542faf46b428631f2",
}

AXIOM_SNIPPET = """import VPlusTetra
#print axioms VPlusTetra.tang_prop6_exponent_lt
#print axioms VPlusTetra.d4Rank_norStdVec_three_rpow
#print axioms VPlusTetra.convex_reduction_weight1
#print axioms VPlusTetra.convex_reduction_weight2
#print axioms VPlusTetra.balance_rigidity_and_parseval_floor
#print axioms VPlusTetra.pair_code_obstruction_unconditional_le_22
#print axioms VPlusTetra.vplus_combined_rs_exp_bound
#print axioms VPlusTetra.vplus_combined_rs_limsup_lt
#print axioms VPlusTetra.h3_combined_rs_bound
#print axioms VPlusTetra.vplus_standalone_rs_exp_bound
#print axioms VPlusTetra.vplus_standalone_rs_limsup_lt
#print axioms VPlusTetra.h3_standalone_rs_bound
#print axioms VPlusTetra.vplus_combined_pure1pool_exp_bound
#print axioms VPlusTetra.vplus_combined_pure1pool_limsup_lt
#print axioms VPlusTetra.h3_combined_pure1pool_bound
#print axioms VPlusTetra.vplus_standalone_pure1pool_exp_bound
#print axioms VPlusTetra.vplus_standalone_pure1pool_limsup_lt
#print axioms VPlusTetra.h3_standalone_pure1pool_bound
"""


def sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean", action="store_true", help="Also run lake build and #print axioms")
    args = ap.parse_args()

    print("=== 1. Verifying 18 Core SHA-256 Anchors ===")
    for rel, expected in ANCHORS.items():
        fp = os.path.join(ROOT, rel)
        got = sha256(fp)
        if got != expected:
            print(f"[FAIL] {rel}: got {got}, expected {expected}")
            return 1
    print(f"[PASS] All {len(ANCHORS)} core SHA-256 anchors verified.")

    print("\n=== 2. Running Zero-Float Pair-Code Farkas Verifier (stdlib only) ===")
    r = subprocess.run([sys.executable, os.path.join(ROOT, "vplus_tetrahedral_phase1/verify_pair_code_duals_standalone.py")])
    if r.returncode != 0:
        return r.returncode

    print("\n=== 3. Running 50-Digit mpmath.iv V+ Compact Verifier (optional if mpmath installed) ===")
    try:
        import mpmath  # noqa: F401
        r = subprocess.run([sys.executable, os.path.join(ROOT, "vplus_tetrahedral_phase1/verify_vplus_compact_standalone.py")])
        if r.returncode != 0:
            return r.returncode
    except ImportError:
        print("[SKIP] mpmath not installed (Lean 4 dyadic interval check is authoritative).")

    if args.lean:
        lean_dir = os.path.join(ROOT, "vplus_tetrahedral_phase2_lean")
        print("\n=== 4. Building Lean 4.29.1 Library & Auditing Axioms ===")
        r = subprocess.run(["lake", "build"], cwd=lean_dir)
        if r.returncode != 0:
            return r.returncode
        r = subprocess.run(["lake", "env", "lean", "--stdin"], input=AXIOM_SNIPPET, text=True, cwd=lean_dir)
        if r.returncode != 0:
            return r.returncode

    print("\nALL REQUESTED BUNDLE CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
