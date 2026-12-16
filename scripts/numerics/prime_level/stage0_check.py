"""Stage 0 end-to-end exact verification script for T017 prime-level curves.

Verifies in exact integer/rational arithmetic under a 4 GB cap:
  1. Quaternion maximal-order basis (via qalg.Level(N)), Brandt eigenvector f_N,
     Fricke-dual closure and unimodular isometries.
  2. (F, G) modular parametrization and weight-(4k+4) Weierstrass differential identity.
  3. Weight-12 Bezout identity (Fricke for wt-4, Hecke T_2 for wt-2).
  4. Conductor-1 CM matrices (gamma_1, gamma_N, gamma_J), 4 weight-14 CM ideal
     decompositions (F, G, phi, h), and exact K-rational Heegner point y_K.
  5. Minimal quadratic twist Emin, generator G, minus-part relation, DupBounds
     cofactors & Bernstein positivity forms, height bound B, and QR sieve survivors.

Run:
  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \\
    ~/Math/.venv/bin/python -I scripts/numerics/prime_level/stage0_check.py --all
"""

from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common  # noqa: E402


def verify_curve(label: str) -> None:
    t0 = time.time()
    spec = common.CURVES[label]
    print(f"=== Verifying {spec.label} (N={spec.N}, work={spec.work_ainvs}, chart={spec.chart_kind}) ===")
    node = common.split_node_mod_N(spec.work_ainvs, spec.N)
    print(f"  Split node mod {spec.N}: (x0, y0)=({node[0]}, {node[1]}), slopes=({node[2]}, {node[3]})")

    data = common.build_level_data(spec, verbose=True)
    fg = common.solve_FG(data, verbose=True)
    bez = common.solve_weight12_bezout(data, fg, verbose=True)
    cm = common.find_cm_matrices(spec)
    print(
        f"  CM {cm['field']}: pi={cm['pi']}, b={cm['b_cm']}, c={cm['c_cm']}, "
        f"gamma1={cm['gamma1']}, gamma_N={cm['gamma_N']}, gamma_J={cm['gamma_J']}"
    )
    cm14 = common.solve_cm_ideal_14(data, fg, cm, verbose=True)
    sat = common.solve_saturation_data(spec, cm, cm14, verbose=True)
    dt = time.time() - t0
    print(f"  PASS {spec.label} in {dt:.1f}s (DupBounds n0={sat['dup']['n0']}, K={sat['dup']['K']}, pieces={len(sat['dup']['pieces'])})\n")


def main() -> None:
    ap = argparse.ArgumentParser(description="Stage 0 exact verification for T017 prime-level curves.")
    ap.add_argument("--curve", choices=sorted(common.CURVES.keys()), help="Single curve label to check")
    ap.add_argument("--all", action="store_true", help="Check all 5 T017 curves")
    args = ap.parse_args()
    targets = list(common.CURVES.keys()) if args.all else ([args.curve] if args.curve else ["89b1"])
    for lbl in targets:
        verify_curve(lbl)
    print("ALL REQUESTED CURVES PASSED EXACT VERIFICATION.")


if __name__ == "__main__":
    main()
