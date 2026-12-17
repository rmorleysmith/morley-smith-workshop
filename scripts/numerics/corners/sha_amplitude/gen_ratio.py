"""Generator of tau-track/TauTrack/Corners/ShaAmplitude/Ratio{p}.lean.

For each level p with unconditional instances of Gross's formula in tau-track/TauTrack/GrossPrime
(`gross_formula_{p}_neg_three`, `gross_formula_{p}_neg_four` in Q{p}GrossSmall.lean and
`gross_formula_{p}_m{q}` in Q{p}GrossPrimeD.lean), the script reads each statement

    sqrt|D| L(f, 1) L(f x chi_D, 1) = 2 pi^2 <f, f> (t_D^2 / P),

takes as base D_0 the discriminant of smallest |D| with t_D != 0, and writes for every other D the
ratio theorem

    sqrt|D| L(f x chi_D, 1) = (t_D^2 / t_{D_0}^2) sqrt|D_0| L(f x chi_{D_0}, 1),

proved by `Corners.ShaAmplitude.twist_ratio_of_gross` from the two instances and
`L(f, 1) != 0` (`central_values_ne_zero_{p}_{D_0}`). The ratio is checked here in exact arithmetic
and again by `norm_num` in Lean. It also checks each amplitude against Gross's point computed from
the ternary forms of TauTrack/TernarySplit (qfrep), so the table is the same t_D as in
sha_amplitude.py.

Run from the workshop root:
    python -I scripts/numerics/corners/sha_amplitude/gen_ratio.py
"""
import glob
import os
import re
from fractions import Fraction as Fr

import cypari2

pari = cypari2.Pari()
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", ".."))
TT = os.path.join(ROOT, "tau-track", "TauTrack")
OUT = os.path.join(TT, "Corners", "ShaAmplitude")
LEVELS = {11: "11a1", 17: "17a1", 19: "19a1", 67: "67a1", 73: "73a1", 89: "89b1", 109: "109a1", 113: "113a1"}

STMT = re.compile(
    r"theorem gross_formula_(\d+)_(\w+) :\s*"
    r"\(Real\.sqrt \(\((-?\d+) : ℤ\)\.natAbs : ℝ\) : ℂ\) \* ModularForm\.L two_pos (\S+) 1 \*\s*"
    r"ModularForm\.L two_pos \(twistChiD (\d+) (\S+) (\S+)\) 1 =\s*"
    r"2 \* \(Real\.pi : ℂ\) \^ 2 \* peterssonInnerCosetsMF \S+ \(CuspForm\.toModularFormₗ \S+\) \*\s*"
    r"\(\(\((-?\d+) : ℚ\) \^ 2 / (\d+) : ℚ\) : ℂ\)")


def opens(src):
    return [ln for ln in src.splitlines() if ln.startswith("open ")]


def ternary(p, n):
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TT}/TernarySplit/Q{p}[A-Z]*.lean")))
    w = [int(x) for x in re.search(rf"def w{p} : Fin \d+ → ℕ := !\[(.*?)\]", src).group(1).split(",")]
    psi = [int(x) for x in re.search(rf"def psi{p}_0 : Fin \d+ → ℤ := !\[(.*?)\]", src).group(1).split(",")]
    t = 0
    for i in range(len(w)):
        body = re.search(rf"def S{p}_{i} : Matrix \(Fin 3\) \(Fin 3\) ℤ := !!\[(.*?)\]", src, re.S).group(1)
        rows = [[int(x) for x in r.split(",")] for r in body.replace("\n", " ").split(";")]
        g = pari.matrix(3, 3, [x for r in rows for x in r])
        t += psi[i] * 2 * int(pari.qfrep(g, n, 0)[n - 1])
    return t


def main():
    total = 0
    for p, label in LEVELS.items():
        files = [f"{TT}/GrossPrime/Q{p}GrossSmall.lean", f"{TT}/GrossPrime/Q{p}GrossPrimeD.lean"]
        files = [f for f in files if os.path.exists(f)]
        srcs = [open(f).read() for f in files]
        rows = []
        for src in srcs:
            for m in STMT.finditer(src):
                pp, tag, D, form, p2, fund, form2 = m.group(1, 2, 3, 4, 5, 6, 7)
                t, P = int(m.group(8)), int(m.group(9))
                assert int(pp) == p and int(p2) == p and form == form2
                assert int(pari.kronecker(int(D), p)) == -1 and int(pari.isfundamental(int(D)))
                assert ternary(p, -int(D)) in (t, -t), (p, D, t)
                rows.append(dict(tag=tag, D=int(D), form=form, fund=fund, t=t, P=P))
        assert len({r["P"] for r in rows}) == 1
        rows.sort(key=lambda r: -r["D"])
        base = next(r for r in rows if r["t"] != 0)
        form = base["form"]
        op = []
        for src in srcs:
            for ln in opens(src):
                if ln not in op:
                    op.append(ln)
        head_opens = [ln for ln in op if ln.startswith("open Complex") or ln.startswith("open HeckeRing")
                      or ln.startswith("open scoped")]
        body_opens = [ln for ln in op if ln not in head_opens]
        mods = [os.path.relpath(f, os.path.join(ROOT, "tau-track"))[:-5].replace("/", ".") for f in files]
        lines = [f"import {m}" for m in mods] + ["import TauTrack.Corners.ShaAmplitude.Ratio", ""]
        bD, bt = base["D"], base["t"]
        lines += [
            "/-!",
            f"# Ratios of twisted central values at level {p} (`{label}`)",
            "",
            f"For every negative fundamental discriminant `D` with `χ_D({p}) = −1` at which the corpus proves",
            f"Gross's formula unconditionally (`GrossPrime.Q{p}`), the ratio to the base discriminant",
            f"`D₀ = {bD}` (amplitude `t_{{D₀}} = {bt}`):",
            "",
            f"  `√|D| · L(f ⊗ χ_D, 1) = (t_D / t_{{D₀}})² · √{-bD} · L(f ⊗ χ_{{{bD}}}, 1)`,",
            "",
            f"with `f = {form}`, from `Corners.ShaAmplitude.twist_ratio_of_gross`, the two instances of",
            f"`gross_formula_{p}_*` and `L(f, 1) ≠ 0` (`central_values_ne_zero_{p}_{base['tag']}`).",
            "",
            "| `D` | `t_D` | ratio `(t_D / t_{D₀})²` | theorem |",
            "|---|---|---|---|",
        ]
        thms = []
        for r in rows:
            if r is base:
                continue
            q = Fr(r["t"] ** 2, bt ** 2)
            name = f"ratio{p}_{r['tag']}"
            lines.append(f"| `{r['D']}` | `{r['t']}` | `{q}` | `{name}` |")
            thms.append((r, q, name))
        lines += [
            "",
            "Classical links (recalled): B. Gross (1987), Prop. 11.2; J.-L. Waldspurger (1981);",
            "W. Kohnen and D. Zagier (1981).",
            "",
            "Generated by `scripts/numerics/corners/sha_amplitude/gen_ratio.py`.",
            "-/",
            "",
        ] + head_opens + ["", f"namespace TauTrack.Corners.ShaAmplitude.Q{p}", ""] + body_opens + [
            f"open TauTrack.GrossPrime TauTrack.GrossPrime.Q{p}", ""]
        for r, q, name in thms:
            qs = f"({q.numerator} : ℚ)" if q.denominator == 1 else f"({q.numerator} / {q.denominator} : ℚ)"
            lines += [
                f"/-- `√{-r['D']} · L(f ⊗ χ_{{{r['D']}}}, 1) = {q} · √{-bD} · L(f ⊗ χ_{{{bD}}}, 1)` "
                f"(`t = {r['t']}`, `t₀ = {bt}`). -/",
                f"theorem {name} :",
                f"    (Real.sqrt (({r['D']} : ℤ).natAbs : ℝ) : ℂ) *",
                f"        ModularForm.L two_pos (twistChiD {p} {r['fund']} {form}) 1 =",
                f"      ({qs} : ℂ) * ((Real.sqrt (({bD} : ℤ).natAbs : ℝ) : ℂ) *",
                f"        ModularForm.L two_pos (twistChiD {p} {base['fund']} {form}) 1) :=",
                f"  twist_ratio_of_gross _ (central_values_ne_zero_{p}_{base['tag']}).1",
                f"    gross_formula_{p}_{base['tag']} gross_formula_{p}_{r['tag']} (by norm_num)",
                "",
            ]
        lines += [f"end TauTrack.Corners.ShaAmplitude.Q{p}", ""]
        with open(os.path.join(OUT, f"Ratio{p}.lean"), "w") as f:
            f.write("\n".join(lines))
        total += len(thms)
        print(f"Ratio{p}.lean: base D0 = {bD} (t = {bt}), {len(thms)} ratios")
    print(f"ALL {total} RATIOS WRITTEN; amplitudes match the ternary forms")


main()
