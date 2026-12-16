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
import t018_emit_chart_cm  # noqa: E402
import t018_emit_cubic_sha2  # noqa: E402
import t018_emit_mod  # noqa: E402
import t018_emit_sat_bsd  # noqa: E402
import t018_registry as t018_reg  # noqa: E402
import t018_solver  # noqa: E402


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


def generate_t018_level(
    N: int,
    out_root: Path,
    stages: List[str],
    only_labels: List[str] | None = None,
    verbose: bool = True,
) -> List[Path]:
    t0 = time.time()
    all_specs = t018_reg.specs_for_level(N)
    specs = [s for s in all_specs if not only_labels or s.label in only_labels or s.tag in only_labels]
    assert specs, f"No specs matched {only_labels} at level N={N}"
    out_dir = out_root / f"Level{N}"
    print(f"=== Generating T018 Level {N} ({[s.label for s in specs]}) -> {out_dir} ===")

    lv = t018_solver.solve_level_quaternions(N, all_specs, verbose=verbose)
    mod_by_tag = {sp.tag: t018_solver.solve_curve_modular(lv, sp, verbose=verbose) for sp in all_specs}
    br_by_tag = {sp.tag: t018_solver.solve_curve_bridge(lv, sp, mod_by_tag[sp.tag], verbose=verbose) for sp in all_specs}
    written: List[Path] = []

    if "all" in stages or "modularity" in stages:
        ps = t018_emit_mod.emit_all_level_modularity(out_dir, lv, all_specs, mod_by_tag, br_by_tag)
        written.extend(ps)
        print(f"  [modularity] emitted {len(ps)} files")

    for sp in specs:
        md = mod_by_tag[sp.tag]
        br = br_by_tag[sp.tag]
        if "all" in stages or "chart" in stages:
            ps = t018_emit_chart_cm.emit_bezout(out_dir, lv, sp, md)
            written.extend(ps)
            p_inst = t018_emit_chart_cm.emit_instance(out_dir, sp, md)
            written.append(p_inst)
            print(f"  [chart {sp.label}] emitted {len(ps) + 1} files")

        if "all" in stages or "basepoint" in stages:
            ps = t018_emit_chart_cm.emit_base_cert(out_dir, lv, sp, md)
            written.extend(ps)
            p_bp = t018_emit_chart_cm.emit_basepoint(out_dir, sp, md)
            written.append(p_bp)
            print(f"  [basepoint {sp.label}] emitted {len(ps) + 1} files")

        if "all" in stages or "saturation" in stages:
            sat = t018_solver.solve_curve_tight_sat(sp, md["cm"], md["cm_eval"], verbose=verbose)
            p_sat = t018_emit_sat_bsd.emit_saturation(out_dir, sp, md, sat)
            written.append(p_sat)
            print(f"  [saturation {sp.label}] emitted 1 file")

        if "all" in stages or "sha2" in stages or "bsd" in stages:
            if sp.ns_k is None and sp.sha_card == 1:
                sha_data = t018_emit_cubic_sha2.solve_cubic_2descent_full(sp)
                p_cub = t018_emit_cubic_sha2.emit_cubic_file(out_dir, sha_data)
                p_sha = t018_emit_cubic_sha2.emit_shatwo_file(out_dir, sha_data)
                written.extend([p_cub, p_sha])
                print(f"  [sha2 {sp.label}] emitted {p_cub.name} + {p_sha.name}")

        if "all" in stages or "bsd" in stages:
            if sp.ns_k is not None or sp.sha_card == 1:
                p_bsd = t018_emit_sat_bsd.emit_strong_bsd(out_dir, sp, md, br)
                written.append(p_bsd)
                print(f"  [bsd {sp.label}] emitted 1 file")

    dt = time.time() - t0
    print(f"=== Finished T018 Level {N}: {len(written)} files in {dt:.1f}s ===\n")
    return written


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate prime-level Strong BSD Lean 4 modules.")
    ap.add_argument("prime_N", nargs="?", type=int, help="Prime conductor N for T018 end-to-end generation")
    ap.add_argument("--only", nargs="+", help="Optional subset of curve labels/tags at level N")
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
        choices=["all", "modularity", "chart", "basepoint", "saturation", "sha2", "bsd"],
        default=["all"],
    )
    ap.add_argument("--out-root", type=Path, default=DEFAULT_OUT_ROOT)
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()

    if args.prime_N is not None:
        if args.prime_N in t018_reg.T018_BY_LEVEL:
            generate_t018_level(
                args.prime_N,
                args.out_root,
                args.stages,
                only_labels=args.only,
                verbose=not args.quiet,
            )
            return
        # Allow positional N for T017 primes too!
        t017_matches = [sp for sp in common.CURVES.values() if sp.N == args.prime_N]
        if t017_matches:
            for sp in t017_matches:
                generate_curve(sp, args.out_root, args.stages, verbose=not args.quiet)
            return
        ap.error(f"Prime conductor N={args.prime_N} is not registered (T018: {sorted(t018_reg.T018_BY_LEVEL)}, T017: {sorted({sp.N for sp in common.CURVES.values()})})")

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
        ap.error("Specify N, --curve, --all, or (--level and --ainvs)")

    for sp in specs:
        generate_curve(sp, args.out_root, args.stages, verbose=not args.quiet)


if __name__ == "__main__":
    main()
