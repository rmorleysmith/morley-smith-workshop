"""Curve-by-curve prime-level Strong BSD Lean 4 generator.

Given a prime-conductor rank-0 elliptic curve (either a registered T017 curve via
`--curve` or an arbitrary curve via `--level` / `--ainvs`), computes exact certificates
via PARI/GP and emits modular, 8G-buildable Lean 4 files under `TauTrack/Level<N>/`:

  1. Modularity & PeriodBridge (`emit_modularity.py`):
     Lattices<N>, Theta<N>_<k>_Raw, Theta<N>_Facts_Raw, Theta<N>, Newform<N>,
     EtaCert<N>_Raw, EtaCert<N>, X0<N>_Raw, X0<N>, Modularity<N>, Bridge<N>
  2. Weight-12 Bezout chart & DenomBridge (`emit_chart.py`):
     Bezout<N>_Raw, Bezout<N>, Instance<N>
  3. Weight-14 CM base point (`emit_basepoint.py`):
     BaseCert<N>_Raw, BaseCert<N>, BasePoint<N>
  4. Kolyvagin (h5) saturation (`emit_saturation.py`):
     Saturation<N>
  5. 2-descent & Strong BSD (`emit_sha_and_bsd.py`):
     [Cubic*.lean, ShaTwo<N>.lean], StrongBSD<N>.lean

Run under the 4 GB cap:
  systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \\
    ~/Math/.venv/bin/python -I scripts/numerics/prime_level/generate.py --curve 89b1
"""

from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path
from typing import List

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common  # noqa: E402
import emit_basepoint  # noqa: E402
import emit_chart  # noqa: E402
import emit_modularity  # noqa: E402
import emit_saturation  # noqa: E402
import emit_sha_and_bsd  # noqa: E402


REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_OUT_ROOT = REPO_ROOT / "tau-track" / "TauTrack"


def generate_curve(spec: common.CurveSpec, out_root: Path, stages: List[str], verbose: bool = True) -> List[Path]:
    t0 = time.time()
    out_dir = out_root / f"Level{spec.N}"
    print(f"=== Generating {spec.label} (N={spec.N}, work={spec.work_ainvs}, chart={spec.chart_kind}) -> {out_dir} ===")

    data = common.build_level_data(spec, verbose=verbose)
    fg = common.solve_FG(data, verbose=verbose)
    written: List[Path] = []

    if "all" in stages or "modularity" in stages:
        ps = emit_modularity.emit_all_modularity(out_dir, data, fg)
        written.extend(ps)
        print(f"  [modularity] emitted {len(ps)} files")

    if "all" in stages or "chart" in stages:
        bez = common.solve_weight12_bezout(data, fg, verbose=verbose)
        ps = emit_chart.emit_all_chart(out_dir, data, fg, bez)
        written.extend(ps)
        print(f"  [chart] emitted {len(ps)} files")

    cm = None
    cm14 = None
    if any(s in stages for s in ("all", "basepoint", "saturation")):
        cm = common.find_cm_matrices(spec)
        cm14 = common.solve_cm_ideal_14(data, fg, cm, verbose=verbose)

    if "all" in stages or "basepoint" in stages:
        ps = emit_basepoint.emit_all_basepoint(out_dir, data, fg, cm, cm14)
        written.extend(ps)
        print(f"  [basepoint] emitted {len(ps)} files")

    if "all" in stages or "saturation" in stages:
        sat = common.solve_saturation_data(spec, cm, cm14, verbose=verbose)
        p = emit_saturation.emit_saturation(out_dir, data, cm, cm14, sat)
        written.append(p)
        print(f"  [saturation] emitted 1 file")

    if "all" in stages or "bsd" in stages:
        ps = emit_sha_and_bsd.emit_all_sha_and_bsd(out_dir, data)
        written.extend(ps)
        print(f"  [bsd] emitted {len(ps)} files")

    dt = time.time() - t0
    print(f"=== Finished {spec.label}: {len(written)} files in {dt:.1f}s ===\n")
    return written


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate prime-level Strong BSD Lean 4 modules.")
    ap.add_argument("--curve", choices=sorted(common.CURVES.keys()), help="Built-in T017 curve label")
    ap.add_argument("--all", action="store_true", help="Generate all 5 T017 curves")
    ap.add_argument("--level", type=int, help="Custom prime conductor N")
    ap.add_argument("--ainvs", help="Custom comma-separated a-invariants a1,a2,a3,a4,a6")
    ap.add_argument("--label", help="Custom curve label (default: <N>a1)")
    ap.add_argument("--chart", choices=["wt4_fricke", "wt2_hecke2"], default="wt2_hecke2")
    ap.add_argument("--cm", choices=["Kneg2", "Kneg7"], default="Kneg2")
    ap.add_argument("--ns-k", type=int, default=None, help="Neumann-Setzer parameter k if N=(4k+1)^2+64")
    ap.add_argument(
        "--stages",
        nargs="+",
        choices=["all", "modularity", "chart", "basepoint", "saturation", "bsd"],
        default=["all"],
    )
    ap.add_argument("--out-root", type=Path, default=DEFAULT_OUT_ROOT)
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()

    specs: List[common.CurveSpec] = []
    if args.all:
        specs = list(common.CURVES.values())
    elif args.curve:
        specs = [common.CURVES[args.curve]]
    elif args.level and args.ainvs:
        ainvs = tuple(int(x.strip()) for x in args.ainvs.split(","))
        assert len(ainvs) == 5, "--ainvs must have 5 comma-separated integers"
        lbl = args.label or f"{args.level}a1"
        pi, b_cm = common.find_split_prime_and_b(args.level, args.cm)
        specs = [
            common.CurveSpec(
                label=lbl,
                N=args.level,
                work_ainvs=ainvs,
                target1_name=f"curve{lbl}",
                target1_ainvs=ainvs,
                target2_name=None,
                target2_ainvs=None,
                ns_k=args.ns_k,
                ns_vc=None,
                chart_kind=args.chart,
                cm_field=args.cm,
                cm_pi=pi,
                cm_b=b_cm,
            )
        ]
    else:
        ap.error("Specify --curve, --all, or (--level and --ainvs)")

    for sp in specs:
        generate_curve(sp, args.out_root, args.stages, verbose=not args.quiet)


if __name__ == "__main__":
    main()
