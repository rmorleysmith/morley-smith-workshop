"""Emit Kolyvagin (h5) saturation module `Saturation<N>.lean`.

Handles:
  - Both CM fields `Kneg2` (`d_tw = -2`) and `Kneg7` (`d_tw = -7`).
  - Both trivial-torsion twists (`tors_ord = 1`, via `S51.torsion_eq_bot_of_coprime`) and
    2-torsion twists (`tors_ord = 2`, via `GenusOneBSD.card_torsion_dvd_card_zmod`).
  - Both integral generators (`q_den = 1`, via `Index11.exists_intCast_eq_of_nsmul_eq_some`)
    and `q²`-denominator generators (`q_den > 1`, e.g. `89b1` with `q = 3`, via
    `HeegnerDenom.exists_int_or_div_sq_of_nsmul_eq`).
  - Both short models (`a1 = a3 = 0`, via `Index11.sieve`) and general integral models
    (`a1 != 0` or `a3 != 0`, emitting a local completed-square `cubic<N>` / `sieve<N>`).
  - Exact piecewise Bernstein positivity for `DupBounds.le_max` and split `<= 900`-element
    quadratic-residue sieve blocks (`decide +kernel`).
"""

from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import common

HEADER = """/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
"""


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_text() == text:
        return
    path.write_text(text)


def _fmt_rat_Q(q: Fraction) -> str:
    if q.denominator == 1:
        if q.numerator < 0:
            return f"((-{-q.numerator} : ℤ) : ℚ)"
        return f"(({q.numerator} : ℤ) : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"


def _fmt_rat_bare(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator})" if q.numerator < 0 else str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def _fmt_K(val: Tuple[Fraction, Fraction], K: str) -> str:
    return f"(⟨{_fmt_rat_bare(val[0])}, {_fmt_rat_bare(val[1])}⟩ : {K})"


def _poly_ab_hom4(coeffs: Sequence[int], a_var: str = "a", b_var: str = "b") -> str:
    """Format c0*a^4 + c1*a^3*b + c2*a^2*b^2 + c3*a*b^3 + c4*b^4."""
    terms = []
    pows = [
        f"{a_var} ^ 4",
        f"{a_var} ^ 3 * {b_var}",
        f"{a_var} ^ 2 * {b_var} ^ 2",
        f"{a_var} * {b_var} ^ 3",
        f"{b_var} ^ 4",
    ]
    for c, pw in zip(coeffs, pows):
        if c == 0:
            continue
        if not terms:
            if c == 1:
                terms.append(pw)
            elif c == -1:
                terms.append(f"-{pw}")
            else:
                terms.append(f"{c} * {pw}")
        else:
            if c == 1:
                terms.append(f"+ {pw}")
            elif c == -1:
                terms.append(f"- {pw}")
            elif c > 0:
                terms.append(f"+ {c} * {pw}")
            else:
                terms.append(f"- {-c} * {pw}")
    return " ".join(terms) if terms else "0"


def _poly_ab_hom3(coeffs: Sequence[int], a_var: str = "a", b_var: str = "b") -> str:
    """Format c0*a^3 + c1*a^2*b + c2*a*b^2 + c3*b^3."""
    terms = []
    pows = [
        f"{a_var} ^ 3",
        f"{a_var} ^ 2 * {b_var}",
        f"{a_var} * {b_var} ^ 2",
        f"{b_var} ^ 3",
    ]
    for c, pw in zip(coeffs, pows):
        if c == 0:
            continue
        if not terms:
            if c == 1:
                terms.append(pw)
            elif c == -1:
                terms.append(f"-{pw}")
            else:
                terms.append(f"{c} * {pw}")
        else:
            if c == 1:
                terms.append(f"+ {pw}")
            elif c == -1:
                terms.append(f"- {pw}")
            elif c > 0:
                terms.append(f"+ {c} * {pw}")
            else:
                terms.append(f"- {-c} * {pw}")
    return " ".join(terms) if terms else "0"


def _cubic_neg_shift(cub: Tuple[int, int, int, int], start_lo: int) -> Tuple[int, Tuple[int, int, int, int]]:
    """Find largest `lo <= start_lo` such that `-cubic((lo - 1) - u) = d3 u^3 + d2 u^2 + d1 u + d0`
    has all `d3, d2, d1 >= 0` and `d0 > 0`.
    """
    c3, c2, c1, c0 = cub
    lo = start_lo
    while True:
        x0 = lo - 1
        # c3*(x0 - u)^3 + c2*(x0 - u)^2 + c1*(x0 - u) + c0
        # coeff of u^3: -c3 -> negated: c3
        # coeff of u^2: 3*c3*x0 + c2 -> negated: -(3*c3*x0 + c2)
        # coeff of u^1: -(3*c3*x0^2 + 2*c2*x0 + c1) -> negated: 3*c3*x0^2 + 2*c2*x0 + c1
        # coeff of u^0: c3*x0^3 + c2*x0^2 + c1*x0 + c0 -> negated: -(...)
        d3 = c3
        d2 = -(3 * c3 * x0 + c2)
        d1 = 3 * c3 * x0 * x0 + 2 * c2 * x0 + c1
        d0 = -(c3 * x0 ** 3 + c2 * x0 ** 2 + c1 * x0 + c0)
        if d3 > 0 and d2 >= 0 and d1 >= 0 and d0 > 0:
            return lo, (d3, d2, d1, d0)
        lo -= 1


def _fmt_zmod_eq(ainvs: Tuple[int, int, int, int, int], x: str, y: str) -> str:
    a1, a2, a3, a4, a6 = ainvs
    lhs = [f"{y} ^ 2"]
    if a1 == 1:
        lhs.append(f"+ {x} * {y}")
    elif a1 == -1:
        lhs.append(f"- {x} * {y}")
    elif a1 > 0:
        lhs.append(f"+ {a1} * {x} * {y}")
    elif a1 < 0:
        lhs.append(f"- {-a1} * {x} * {y}")
    if a3 == 1:
        lhs.append(f"+ {y}")
    elif a3 == -1:
        lhs.append(f"- {y}")
    elif a3 > 0:
        lhs.append(f"+ {a3} * {y}")
    elif a3 < 0:
        lhs.append(f"- {-a3} * {y}")

    rhs = [f"{x} ^ 3"]
    if a2 == 1:
        rhs.append(f"+ {x} ^ 2")
    elif a2 == -1:
        rhs.append(f"- {x} ^ 2")
    elif a2 > 0:
        rhs.append(f"+ {a2} * {x} ^ 2")
    elif a2 < 0:
        rhs.append(f"- {-a2} * {x} ^ 2")
    if a4 == 1:
        rhs.append(f"+ {x}")
    elif a4 == -1:
        rhs.append(f"- {x}")
    elif a4 > 0:
        rhs.append(f"+ {a4} * {x}")
    elif a4 < 0:
        rhs.append(f"- {-a4} * {x}")
    if a6 > 0:
        rhs.append(f"+ {a6}")
    elif a6 < 0:
        rhs.append(f"- {-a6}")
    return f"{' '.join(lhs)} = {' '.join(rhs)}"


def _lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def _emit_bernstein_piece_body(
    kind: str,
    p: Fraction,
    q: Fraction,
    tag: str,
    cc: Sequence[Fraction],
    n0: int,
    F_str: str,
    G_str: str,
    indent: str,
    h_lo: Optional[str] = None,
    h_hi: Optional[str] = None,
) -> List[str]:
    """Emit Lean proof lines proving `a ^ 4 + b ^ 4 <= n0 * max |F| |G|` on one piece."""
    out: List[str] = []
    # Choose max side & abs lemma based on tag in {"F", "-F", "G", "-G"}
    if tag == "F":
        target = F_str
        max_lem = "le_max_of_le_left (le_abs_self _)"
    elif tag == "-F":
        target = f"-({F_str})"
        max_lem = "le_max_of_le_left (neg_le_abs _)"
    elif tag == "G":
        target = G_str
        max_lem = "le_max_of_le_right (le_abs_self _)"
    else:
        target = f"-({G_str})"
        max_lem = "le_max_of_le_right (neg_le_abs _)"

    if kind == "ray_lo":
        # a <= p * b; set s := p * b - a >= 0, a = p * b - s
        D = 1
        for c in cc:
            D = _lcm(D, c.denominator)
        int_c = [int(c * D) for c in cc]
        assert all(v >= 0 for v in int_c)
        poly_s = _poly_ab_hom4(int_c, "s", "b")
        out.append(f"{indent}set s : ℝ := {_fmt_rat_bare(p)} * b - a")
        out.append(f"{indent}have hs : 0 ≤ s := sub_nonneg.mpr {h_hi}")
        out.append(f"{indent}have key : 0 ≤ {poly_s} := by positivity")
        out.append(
            f"{indent}have hid : ({D} : ℝ) * ({n0} * ({target}) - (a ^ 4 + b ^ 4)) = {poly_s} := by"
        )
        out.append(f"{indent}  dsimp only [s]; ring")
        out.append(
            f"{indent}refine le_trans ?_ (mul_le_mul_of_nonneg_left ({max_lem}) (by norm_num))"
        )
        out.append(f"{indent}linarith")
    elif kind == "ray_hi":
        # p * b <= a; set s := a - p * b >= 0, a = s + p * b
        D = 1
        for c in cc:
            D = _lcm(D, c.denominator)
        int_c = [int(c * D) for c in cc]
        assert all(v >= 0 for v in int_c)
        poly_s = _poly_ab_hom4(int_c, "s", "b")
        out.append(f"{indent}set s : ℝ := a - {_fmt_rat_bare(p)} * b")
        out.append(f"{indent}have hs : 0 ≤ s := sub_nonneg.mpr {h_lo}")
        out.append(f"{indent}have key : 0 ≤ {poly_s} := by positivity")
        out.append(
            f"{indent}have hid : ({D} : ℝ) * ({n0} * ({target}) - (a ^ 4 + b ^ 4)) = {poly_s} := by"
        )
        out.append(f"{indent}  dsimp only [s]; ring")
        out.append(
            f"{indent}refine le_trans ?_ (mul_le_mul_of_nonneg_left ({max_lem}) (by norm_num))"
        )
        out.append(f"{indent}linarith")
    else:
        # seg: p * b <= a <= q * b; s := q * b - a >= 0, t := a - p * b >= 0
        # Notice (q - p) * b = s + t, (q - p) * a = p * s + q * t, so
        # (q - p)^4 * (n0 * target - (a^4 + b^4)) = sum cc_k * s^{4-k} * t^k!
        # Multiply both sides by D so every RHS coeff is a nonnegative integer!
        D = 1
        for c in cc:
            D = _lcm(D, c.denominator)
        scale = Fraction(D) * ((q - p) ** 4)
        D_extra = scale.denominator
        D *= D_extra
        scale *= D_extra
        assert scale.denominator == 1 and scale.numerator > 0
        int_c = [int(c * D) for c in cc]
        assert all(v >= 0 for v in int_c)
        poly_st = _poly_ab_hom4(int_c, "s", "t")
        out.append(f"{indent}set s : ℝ := {_fmt_rat_bare(q)} * b - a")
        out.append(f"{indent}set t : ℝ := a - {_fmt_rat_bare(p)} * b")
        out.append(f"{indent}have hs : 0 ≤ s := sub_nonneg.mpr {h_hi}")
        out.append(f"{indent}have ht : 0 ≤ t := sub_nonneg.mpr {h_lo}")
        out.append(f"{indent}have key : 0 ≤ {poly_st} := by positivity")
        out.append(
            f"{indent}have hid : ({scale.numerator} : ℝ) * ({n0} * ({target}) - (a ^ 4 + b ^ 4)) = {poly_st} := by"
        )
        out.append(f"{indent}  dsimp only [s, t]; ring")
        out.append(
            f"{indent}refine le_trans ?_ (mul_le_mul_of_nonneg_left ({max_lem}) (by norm_num))"
        )
        out.append(f"{indent}linarith")
    return out


def emit_saturation(out_dir: Path, data: Dict, cm: Dict, cm14: Dict, sat: Dict) -> Path:
    spec = data["spec"]
    N = data["N"]
    K = spec.cm_field
    is_k2 = K == "Kneg2"
    d_tw = sat["d_tw"]
    Emin = sat["Emin_ainvs"]
    ma1, ma2, ma3, ma4, ma6 = Emin
    is_short = (ma1 == 0 and ma3 == 0)
    disc_min = common.curve_invariants(Emin)["disc"]
    vc_u, vc_r, vc_s, vc_t = sat["vc"]
    G_min = sat["G_min"]
    twoG_min = sat["twoG_min"]
    lam_2G = sat["lam_2G"]
    T2 = sat["T2"]
    tors_ord = sat["tors_ord"]
    k_mult = sat["k_mult"]
    has_t2 = sat["has_t2"]
    q_den = sat["q_den"]
    P_qt = sat["P_qt"]
    P_min = sat["P_min"]
    dup = sat["dup"]
    B_height = sat["B_height"]
    xK, yK = cm14["xK"], cm14["yK"]

    # Check if we need G + T2 (either has_t2 == 1, or a survivor matches G + T2!)
    G_add_T2 = None
    lam_GT2 = None
    if tors_ord == 2:
        G_add_T2, lam_GT2 = common.ell_add_Q(Emin, G_min, T2)
    need_G_add_T2 = (has_t2 == 1) or (
        G_add_T2 is not None
        and G_add_T2[0].denominator == 1
        and G_add_T2[0].numerator in sat["surv_int"]
    )

    # Check if galConj • yK = -yK (when xK[1] == 0!)
    a1, a2, a3, a4, a6 = spec.work_ainvs
    d_K, t_K = cm["d_K"], cm["t_K"]
    xKc = (xK[0] + t_K * xK[1], -xK[1])
    yKc = (yK[0] + t_K * yK[1], -yK[1])
    yK_neg = (-yK[0] - a1 * xK[0] - a3, -yK[1] - a1 * xK[1])
    gal_is_neg = (xKc == xK and yKc == yK_neg)

    # Determine P_min symbolic expression
    if k_mult == 1 and has_t2 == 0:
        Pmin_expr = f"G{N}_min"
    elif k_mult == 1 and has_t2 == 1:
        Pmin_expr = f"(G{N}_min + T2_{N})"
    elif k_mult == 2 and has_t2 == 0:
        Pmin_expr = f"(2 • G{N}_min)"
    else:
        raise ValueError(f"Unsupported P_min relation k={k_mult}, has_t2={has_t2}")

    # Pick torsion primes
    if tors_ord == 1:
        pair = None
        for i, (p1, c1) in enumerate(sat["tors_primes"]):
            for p2, c2 in sat["tors_primes"][i + 1 :]:
                if math.gcd(p1 * c1, p2 * c2) == 1:
                    pair = ((p1, c1), (p2, c2))
                    break
            if pair is not None:
                break
        assert pair is not None, f"No coprime torsion-prime pair found for {spec.label}"
        tors_choice = ("bot", pair)
    else:
        # Look for single prime with c = 2, else pair with gcd(c1, c2) == 2 (else gcd == 4)
        single = next(((p, c) for p, c in sat["tors_primes"] if c == 2), None)
        if single is not None:
            tors_choice = ("dvd2_single", single)
        else:
            pair2 = None
            for i, (p1, c1) in enumerate(sat["tors_primes"]):
                for p2, c2 in sat["tors_primes"][i + 1 :]:
                    if math.gcd(c1, c2) == 2:
                        pair2 = ((p1, c1), (p2, c2))
                        break
                if pair2 is not None:
                    break
            if pair2 is not None:
                tors_choice = ("dvd2_pair", pair2)
            else:
                single4 = next(((p, c) for p, c in sat["tors_primes"] if c == 4), None)
                assert single4 is not None, f"Could not bound 2-torsion for {spec.label}"
                tors_choice = ("dvd4_single", single4)

    # Compute exact sieve ranges and negativity bounds
    cub_int = sat["cub_int"]
    neg_lo, neg_d = _cubic_neg_shift(cub_int, sat["sieve_lo"])
    surv_int = common.qr_sieve_survivors(cub_int, neg_lo, B_height)

    sc_neg_lo = None
    sc_neg_d = None
    surv_sc_all = None
    cub_sc = None
    if q_den > 1:
        cub_sc = (1, (q_den ** 2) * ma2, (q_den ** 4) * ma4, (q_den ** 6) * ma6)
        sc_neg_lo, sc_neg_d = _cubic_neg_shift(cub_sc, sat["sc_lo"])
        surv_sc_all = common.qr_sieve_survivors(cub_sc, sc_neg_lo, B_height)

    # Imports
    lines = [
        HEADER,
        f"import TauTrack.Level{N}.BasePoint{N}",
        "import TauTrack.HeegnerBridge.BaseOne.QuadTwist",
        "import TauTrack.Index11.HeightBoundFields",
        "import TauTrack.Index11.IntegralDescent",
        "import TauTrack.Index11.IntegralPoints",
        "import TauTrack.Index11.MinusPartFields",
        "import TauTrack.Index11.Saturation",
    ]
    if q_den > 1:
        lines.append("import TauTrack.HeegnerDenom.ScaledIntegralDescent")
    if tors_ord == 1:
        lines.append("import TauTrack.S51.RankLower")
    else:
        lines.append("import TauTrack.GenusOneBSD.PrimeLevelInvariants")

    lines.extend([
        "",
        "/-!",
        f"# Kolyvagin non-divisibility `(h5)` for `{spec.label}` over `{K}` at every odd prime",
        "",
        f"Establishes `yK{N}_not_mem_nsmul : ∀ {{p : ℕ}}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK{N}`",
        f"using minimal quadratic twist `Emin{N} = {list(Emin)}` (`Δ = {disc_min}`).",
        "-/",
        "",
        "open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra",
        "open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne",
        "open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom",
    ])
    if tors_ord == 2:
        lines.append("open TauTrack.GenusOneBSD")
    lines.extend([
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"attribute [local instance] TauTrack.Index11.{'fact_neg2' if is_k2 else 'fact_neg7'}",
        "",
    ])

    # Local prime Fact instances for torsion
    if tors_choice[0] == "bot":
        (p1, _), (p2, _) = tors_choice[1]
        lines.append(f"private theorem fact_p1_{N} : Fact (Nat.Prime {p1}) := ⟨by norm_num⟩")
        lines.append(f"private theorem fact_p2_{N} : Fact (Nat.Prime {p2}) := ⟨by norm_num⟩")
        lines.append(f"attribute [local instance] fact_p1_{N} fact_p2_{N}")
    elif tors_choice[0] == "dvd2_pair":
        (p1, _), (p2, _) = tors_choice[1]
        lines.append(f"private theorem fact_p1_{N} : Fact (Nat.Prime {p1}) := ⟨by norm_num⟩")
        lines.append(f"private theorem fact_p2_{N} : Fact (Nat.Prime {p2}) := ⟨by norm_num⟩")
        lines.append(f"attribute [local instance] fact_p1_{N} fact_p2_{N}")
    else:
        p1, _ = tors_choice[1]
        lines.append(f"private theorem fact_p1_{N} : Fact (Nat.Prime {p1}) := ⟨by norm_num⟩")
        lines.append(f"attribute [local instance] fact_p1_{N}")

    # 1. Minimal model Emin<N>
    vc_u_str = "1" if vc_u == 1 else f"Units.mk0 {_fmt_rat_bare(vc_u)} (by norm_num)"
    lines.extend([
        "",
        f"/-! ## 1. Minimal twist model `Emin{N}` -/",
        "",
        f"abbrev Emin{N} : WeierstrassCurve ℤ := ⟨{ma1}, {ma2}, {ma3}, {ma4}, {ma6}⟩",
        "",
        f"theorem Δ_Emin{N} : Emin{N}.Δ = {disc_min} := by",
        "  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,",
        "    WeierstrassCurve.b₆, WeierstrassCurve.b₈]",
        "  norm_num",
        "",
        f"instance isElliptic_Emin{N} : (Emin{N}⁄ℚ).IsElliptic := by",
        "  rw [isElliptic_iff]",
        f"  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin{N}]",
        "  exact IsUnit.mk0 _ (by norm_num)",
        "",
        f"theorem changeEmin{N}_smul :",
        f"    (⟨{vc_u_str}, {_fmt_rat_bare(vc_r)}, {_fmt_rat_bare(vc_s)}, {_fmt_rat_bare(vc_t)}⟩ : VariableChange ℚ) •",
        f"        ((quadTwist curve{N} ({d_tw}))⁄ℚ) = (Emin{N}⁄ℚ) := by",
        "  ext <;>",
        "    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,",
        "      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,",
        "      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>",
        "    norm_num",
        "",
        f"noncomputable def equivEmin{N} :",
        f"    (Emin{N}⁄ℚ).toAffine.Point ≃+ ((quadTwist curve{N} ({d_tw}))⁄ℚ).toAffine.Point :=",
        f"  modelEquiv _ changeEmin{N}_smul",
        "",
        f"/-! ## 2. Generator `G{N}_min`, `2 • G{N}_min`, and torsion -/",
        "",
        f"theorem nonsingular_G{N} : (Emin{N}⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(G_min[0])} {_fmt_rat_Q(G_min[1])} := by",
        "  rw [nonsingular_iff, equation_iff]",
        "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
        "  norm_num",
        "",
        f"def G{N}_min : (Emin{N}⁄ℚ).toAffine.Point := .some {_fmt_rat_Q(G_min[0])} {_fmt_rat_Q(G_min[1])} nonsingular_G{N}",
        "",
        f"theorem nonsingular_two_G{N} :",
        f"    (Emin{N}⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(twoG_min[0])} {_fmt_rat_Q(twoG_min[1])} := by",
        "  rw [nonsingular_iff, equation_iff]",
        "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
        "  norm_num",
        "",
        f"theorem two_nsmul_G{N}_min :",
        f"    2 • G{N}_min = .some {_fmt_rat_Q(twoG_min[0])} {_fmt_rat_Q(twoG_min[1])} nonsingular_two_G{N} := by",
        f"  refine two_nsmul_some nonsingular_G{N} nonsingular_two_G{N} (ℓ := {_fmt_rat_bare(lam_2G)}) ?_ ?_ ?_ ?_",
        "  all_goals",
        "    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,",
        "      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]",
        "    norm_num",
    ])

    if tors_ord == 2:
        lines.extend([
            "",
            f"theorem nonsingular_T2_{N} : (Emin{N}⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(T2[0])} {_fmt_rat_Q(T2[1])} := by",
            "  rw [nonsingular_iff, equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
            "  norm_num",
            "",
            f"def T2_{N} : (Emin{N}⁄ℚ).toAffine.Point := .some {_fmt_rat_Q(T2[0])} {_fmt_rat_Q(T2[1])} nonsingular_T2_{N}",
            "",
            f"theorem two_nsmul_T2_{N} : 2 • T2_{N} = 0 := by",
            f"  rw [two_nsmul, T2_{N}, Point.add_self_of_Y_eq (by simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)]",
        ])
    if need_G_add_T2:
        lines.extend([
            "",
            f"theorem nonsingular_G{N}_add_T2 :",
            f"    (Emin{N}⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(G_add_T2[0])} {_fmt_rat_Q(G_add_T2[1])} := by",
            "  rw [nonsingular_iff, equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
            "  norm_num",
            "",
            f"theorem G{N}_add_T2 :",
            f"    G{N}_min + T2_{N} = .some {_fmt_rat_Q(G_add_T2[0])} {_fmt_rat_Q(G_add_T2[1])} nonsingular_G{N}_add_T2 := by",
            f"  refine some_add_some nonsingular_G{N} nonsingular_T2_{N} nonsingular_G{N}_add_T2 (ℓ := {_fmt_rat_bare(lam_GT2)})",
            "    (by norm_num) (by norm_num) ?_ ?_",
            "  all_goals",
            "    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,",
            "      Affine.negAddY, map_a₁, map_a₂, map_a₃]",
            "    norm_num",
        ])

    # equivEmin on P_min (and if gal_is_neg, on G_min directly!)
    if gal_is_neg:
        # Check whether quadTwistEquiv yK = bcRat (equivEmin G_min) or -G_min!
        G_qt_x = vc_u * vc_u * G_min[0] + vc_r
        G_qt_y = vc_u ** 3 * G_min[1] + vc_s * vc_u * vc_u * G_min[0] + vc_t
        # Compute quadTwistEquiv yK directly:
        # (4*d_tw*xK, 4*d_tw*sqrt*(2*yK + a1*xK + a3))
        sqrt_K = (Fraction(0), Fraction(1)) if is_k2 else (Fraction(-1), Fraction(2))
        qx1 = (4 * d_tw * xK[0], 4 * d_tw * xK[1])
        inner = (2 * yK[0] + a1 * xK[0] + a3, 2 * yK[1] + a1 * xK[1])
        qy1 = common.quad_mul((4 * d_tw * sqrt_K[0], 4 * d_tw * sqrt_K[1]), inner, d_K, t_K)
        assert qx1[1] == 0 and qy1[1] == 0
        assert (qx1[0], qy1[0]) == (G_qt_x, G_qt_y), f"Expected quadTwistEquiv yK = G_qt, got {(qx1[0], qy1[0])} vs {(G_qt_x, G_qt_y)}"
        lines.extend([
            "",
            f"private theorem nonsingular_equivEmin{N}_G :",
            f"    ((quadTwist curve{N} ({d_tw}))⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(G_qt_x)} {_fmt_rat_Q(G_qt_y)} := by",
            "  rw [nonsingular_iff, equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,",
            "    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]",
            "  norm_num",
            "",
            f"theorem equivEmin{N}_G :",
            f"    equivEmin{N} G{N}_min = .some {_fmt_rat_Q(G_qt_x)} {_fmt_rat_Q(G_qt_y)} nonsingular_equivEmin{N}_G := by",
            f"  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin{N}_smul nonsingular_G{N}",
            "  refine he.trans (some_eq_some ?_ ?_)",
            "  · dsimp; norm_num",
            "  · dsimp; norm_num",
        ])
    else:
        rw_pmin = ""
        ns_pmin = f"nonsingular_G{N}"
        if k_mult == 1 and has_t2 == 1:
            rw_pmin = f"  rw [G{N}_add_T2]\n"
            ns_pmin = f"nonsingular_G{N}_add_T2"
        elif k_mult == 2 and has_t2 == 0:
            rw_pmin = f"  rw [two_nsmul_G{N}_min]\n"
            ns_pmin = f"nonsingular_two_G{N}"
        lines.extend([
            "",
            f"private theorem nonsingular_equivEmin{N}_Pmin :",
            f"    ((quadTwist curve{N} ({d_tw}))⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(P_qt[0])} {_fmt_rat_Q(P_qt[1])} := by",
            "  rw [nonsingular_iff, equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,",
            "    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]",
            "  norm_num",
            "",
            f"theorem equivEmin{N}_Pmin :",
            f"    equivEmin{N} {Pmin_expr} = .some {_fmt_rat_Q(P_qt[0])} {_fmt_rat_Q(P_qt[1])} nonsingular_equivEmin{N}_Pmin := by",
            f"{rw_pmin}  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin{N}_smul {ns_pmin}",
            "  refine he.trans (some_eq_some ?_ ?_)",
            "  · dsimp; norm_num",
            "  · dsimp; norm_num",
        ])

    # 3. Minus part of yK
    lines.extend([
        "",
        f"/-! ## 3. Identification of the minus part of `yK{N}` -/",
        "",
    ])
    if is_k2:
        gal_conj = "galConjKneg2"
        sqrt_sym = "(QuadraticAlgebra.omega : Kneg2)"
        sqrt_sq = f"omega_sq_neg2_int_{N}"
        gal_sqrt = f"galConjKneg2_omega_{N}"
        gal_ne = f"galConjKneg2_ne_one_{N}"
        lines.extend([
            f"private theorem {gal_sqrt} :",
            "    galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = -(QuadraticAlgebra.omega : Kneg2) := by",
            "  ext <;> simp [galConjKneg2]",
            "",
            f"private theorem {gal_ne} : galConjKneg2 ≠ 1 := by",
            "  intro h",
            "  have hω : galConjKneg2 (QuadraticAlgebra.omega : Kneg2) = QuadraticAlgebra.omega := by",
            "    rw [h]; rfl",
            f"  rw [{gal_sqrt}] at hω",
            "  have him := congrArg QuadraticAlgebra.im hω",
            "  simp at him; norm_num at him",
            "",
            f"private theorem {sqrt_sq} : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by",
            "  push_cast; exact omega_sq_neg2",
        ])
    else:
        gal_conj = "galConjKneg7"
        sqrt_sym = f"sqrtNeg7K{N}"
        sqrt_sq = f"sqrtNeg7K{N}_sq"
        gal_sqrt = f"galConjKneg7_sqrtNeg7K{N}"
        gal_ne = f"galConjKneg7_ne_one_{N}"
        lines.extend([
            f"private def {sqrt_sym} : Kneg7 := ⟨-1, 2⟩",
            "",
            f"private theorem {sqrt_sq} : {sqrt_sym} ^ 2 = ((-7 : ℤ) : Kneg7) := by",
            f"  ext <;> simp [{sqrt_sym}, pow_two] <;> norm_num",
            "",
            f"private theorem {gal_sqrt} : galConjKneg7 {sqrt_sym} = -{sqrt_sym} := by",
            f"  simp [QuadraticAlgebra.ext_iff, galConjKneg7, {sqrt_sym}]; norm_num",
            "",
            f"private theorem {gal_ne} : galConjKneg7 ≠ 1 := by",
            "  intro h",
            f"  have h1 : galConjKneg7 {sqrt_sym} = {sqrt_sym} := by rw [h]; rfl",
            f"  rw [{gal_sqrt}] at h1",
            f"  have him := congrArg QuadraticAlgebra.im h1; simp [{sqrt_sym}] at him; norm_num at him",
        ])

    sqrt_K = (Fraction(0), Fraction(1)) if is_k2 else (Fraction(-1), Fraction(2))
    qx1 = (4 * d_tw * xK[0], 4 * d_tw * xK[1])
    inner1 = (2 * yK[0] + a1 * xK[0] + a3, 2 * yK[1] + a1 * xK[1])
    qy1 = common.quad_mul((4 * d_tw * sqrt_K[0], 4 * d_tw * sqrt_K[1]), inner1, d_K, t_K)
    qx2 = (4 * d_tw * xKc[0], 4 * d_tw * xKc[1])
    inner2 = (2 * yKc[0] + a1 * xKc[0] + a3, 2 * yKc[1] + a1 * xKc[1])
    qy2 = common.quad_mul((4 * d_tw * sqrt_K[0], 4 * d_tw * sqrt_K[1]), inner2, d_K, t_K)

    lines.extend([
        "",
        f"theorem quadTwistEquiv_yK{N}_sub :",
        f"    quadTwistEquiv curve{N} (D := {d_tw}) (by norm_num) {sqrt_sq}",
        f"        (yK{N} - Affine.Point.map {gal_conj}.toAlgHom yK{N}) =",
        f"      bcRat {K} ((quadTwist curve{N} ({d_tw}))⁄ℚ) (equivEmin{N} {Pmin_expr}) := by",
    ])
    if gal_is_neg:
        # Exact mirror of Saturation109: galConj • yK = -yK and quadTwistEquiv yK = bcRat (equivEmin G)!
        def _rat_map_lems(q: Fraction) -> str:
            ls = []
            if q.denominator > 1:
                ls.append("map_div₀")
            if q.numerator < 0:
                ls.append("map_neg")
            if abs(q.numerator) >= 2 or q.denominator >= 2:
                ls.append("map_ofNat")
            if abs(q.numerator) == 1:
                ls.append("map_one")
            if q.numerator == 0:
                ls.append("map_zero")
            return ", ".join(ls)

        lines.extend([
            f"  have hx1 : 4 * (({d_tw} : ℤ) : {K}) * {_fmt_K(xK, K)} = ({_fmt_rat_bare(qx1[0])} : {K}) := by",
            "    rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]",
            f"  have hy1 : 4 * (({d_tw} : ℤ) : {K}) * {sqrt_sym} *",
            f"      (2 * {_fmt_K(yK, K)} + (curve{N}.a₁ : {K}) * {_fmt_K(xK, K)} + (curve{N}.a₃ : {K})) =",
            f"      ({_fmt_rat_bare(qy1[0])} : {K}) := by",
            f"    simp [QuadraticAlgebra.ext_iff{'' if is_k2 else f', {sqrt_sym}'}]; norm_num [QuadraticAlgebra.norm_def]",
            f"  have he1 : quadTwistEquiv curve{N} (D := {d_tw}) (by norm_num) {sqrt_sq} yK{N} =",
            f"      bcRat {K} ((quadTwist curve{N} ({d_tw}))⁄ℚ) (equivEmin{N} G{N}_min) := by",
            f"    rw [equivEmin{N}_G]",
            f"    obtain ⟨hbc, ebc⟩ := bcK_some (K := {K}) nonsingular_equivEmin{N}_G",
            f"    rw [ebc, yK{N}]",
            f"    refine (quadTwistEquiv_some curve{N} (D := {d_tw}) (by norm_num) {sqrt_sq}",
            f"      nonsingular_yK{N}).trans (some_eq_some ?_ ?_)",
            f"    · exact hx1.trans (by rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
            f"    · exact hy1.trans (by rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
            f"  have hxs : {gal_conj}.toAlgHom {_fmt_K(xK, K)} = {_fmt_K(xKc, K)} := by",
            "    ext",
            f"    · simp [{gal_conj}]{'; norm_num [QuadraticAlgebra.norm_def]' if (xK[1] == 0 and xK[0].denominator > 1) else ('' if (is_k2 or xK[1] == 0) else '; norm_num')}",
            f"    · simp [{gal_conj}]{'; norm_num' if xK[1].denominator > 1 else ''}",
            f"  have hys : {gal_conj}.toAlgHom {_fmt_K(yK, K)} = {_fmt_K(yKc, K)} := by",
            "    ext",
            f"    · simp [{gal_conj}]{'; norm_num [QuadraticAlgebra.norm_def]' if (yK[1] == 0 and yK[0].denominator > 1) else ('' if (is_k2 or yK[1] == 0) else '; norm_num')}",
            f"    · simp [{gal_conj}]{'; norm_num' if yK[1].denominator > 1 else ''}",
            f"  have hgal_neg : Affine.Point.map {gal_conj}.toAlgHom yK{N} = -yK{N} := by",
            f"    rw [yK{N}, Affine.Point.map_some, Affine.Point.neg_some]",
            "    refine some_eq_some ?_ ?_",
            "    · exact hxs",
            f"    · simp only [Affine.negY, E{N}Q, curve{N}, WeierstrassCurve.baseChange,",
            "        map_a₁, map_a₃, hys]",
            "      simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]",
            "  rw [hgal_neg, sub_neg_eq_add, ← two_nsmul, map_nsmul, he1, ← map_nsmul, ← map_nsmul]",
        ])
    else:
        # General case xK != conj(xK): compute exact slope ℓ = (-qy2 - qy1) / (qx2 - qx1) in K!
        num_l = (-qy2[0] - qy1[0], -qy2[1] - qy1[1])
        den_l = (qx2[0] - qx1[0], qx2[1] - qx1[1])
        slope_K = common.quad_mul(num_l, common.quad_inv(den_l, d_K, t_K), d_K, t_K)
        lines.extend([
            f"  have hx1 : 4 * (({d_tw} : ℤ) : {K}) * {_fmt_K(xK, K)} = {_fmt_K(qx1, K)} := by",
            "    ext <;> (simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,",
            "      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)",
            f"  have hy1 : 4 * (({d_tw} : ℤ) : {K}) * {sqrt_sym} *",
            f"      (2 * {_fmt_K(yK, K)} + (curve{N}.a₁ : {K}) * {_fmt_K(xK, K)} + (curve{N}.a₃ : {K})) =",
            f"      {_fmt_K(qy1, K)} := by",
            f"    ext <;> simp{'' if is_k2 else f' [{sqrt_sym}]'} <;> norm_num",
            "  obtain ⟨h1, e1⟩ : ∃ h1,",
            f"      quadTwistEquiv curve{N} (D := {d_tw}) (by norm_num) {sqrt_sq} yK{N} =",
            f"        Point.some {_fmt_K(qx1, K)} {_fmt_K(qy1, K)} h1 :=",
            f"    ⟨_, (quadTwistEquiv_some curve{N} (D := {d_tw}) (by norm_num) {sqrt_sq}",
            f"      nonsingular_yK{N}).trans (some_eq_some hx1 hy1)⟩",
            f"  have hxs : {gal_conj}.toAlgHom {_fmt_K(xK, K)} = {_fmt_K(xKc, K)} := by",
            "    ext",
            f"    · simp [{gal_conj}]{'; norm_num [QuadraticAlgebra.norm_def]' if (xK[1] == 0 and xK[0].denominator > 1) else ('' if (is_k2 or xK[1] == 0) else '; norm_num')}",
            f"    · simp [{gal_conj}]{'; norm_num' if xK[1].denominator > 1 else ''}",
            f"  have hys : {gal_conj}.toAlgHom {_fmt_K(yK, K)} = {_fmt_K(yKc, K)} := by",
            "    ext",
            f"    · simp [{gal_conj}]{'; norm_num [QuadraticAlgebra.norm_def]' if (yK[1] == 0 and yK[0].denominator > 1) else ('' if (is_k2 or yK[1] == 0) else '; norm_num')}",
            f"    · simp [{gal_conj}]{'; norm_num' if yK[1].denominator > 1 else ''}",
            "  obtain ⟨hs, es⟩ : ∃ hs,",
            f"      Affine.Point.map {gal_conj}.toAlgHom yK{N} =",
            f"        Point.some (W' := (E{N}Q⁄{K}).toAffine) {_fmt_K(xKc, K)} {_fmt_K(yKc, K)} hs :=",
            f"    ⟨_, (Affine.Point.map_some _ nonsingular_yK{N}).trans (some_eq_some hxs hys)⟩",
            f"  have hx2 : 4 * (({d_tw} : ℤ) : {K}) * {_fmt_K(xKc, K)} = {_fmt_K(qx2, K)} := by",
            "    ext <;> (simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,",
            "      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)",
            f"  have hy2 : 4 * (({d_tw} : ℤ) : {K}) * {sqrt_sym} *",
            f"      (2 * {_fmt_K(yKc, K)} + (curve{N}.a₁ : {K}) * {_fmt_K(xKc, K)} + (curve{N}.a₃ : {K})) =",
            f"      {_fmt_K(qy2, K)} := by",
            f"    ext <;> simp{'' if is_k2 else f' [{sqrt_sym}]'} <;> norm_num",
            "  obtain ⟨h2, e2⟩ : ∃ h2,",
            f"      quadTwistEquiv curve{N} (D := {d_tw}) (by norm_num) {sqrt_sq}",
            f"          (Point.some {_fmt_K(xKc, K)} {_fmt_K(yKc, K)} hs) =",
            f"        Point.some {_fmt_K(qx2, K)} {_fmt_K(qy2, K)} h2 :=",
            f"    ⟨_, (quadTwistEquiv_some curve{N} (D := {d_tw}) (by norm_num) {sqrt_sq} hs).trans",
            "      (some_eq_some hx2 hy2)⟩",
            "  obtain ⟨h3, e3⟩ : ∃ h3,",
            f"      bcRat {K} ((quadTwist curve{N} ({d_tw}))⁄ℚ) (equivEmin{N} {Pmin_expr}) =",
            f"        Point.some {_fmt_K((P_qt[0], Fraction(0)), K)} {_fmt_K((P_qt[1], Fraction(0)), K)} h3 := by",
            f"    rw [equivEmin{N}_Pmin]",
            f"    obtain ⟨h3', e3'⟩ := bcK_some (K := {K}) nonsingular_equivEmin{N}_Pmin",
            "    refine ⟨_, e3'.trans (some_eq_some ?_ ?_)⟩",
            "    · ext",
            f"      · simp{'' if P_qt[0].denominator == 1 else '; norm_num [QuadraticAlgebra.norm_def]'}",
            "      · simp",
            "    · ext",
            f"      · simp{'' if P_qt[1].denominator == 1 else '; norm_num [QuadraticAlgebra.norm_def]'}",
            "      · simp",
            "  rw [map_sub, e1, es, e2, e3]",
            f"  refine some_sub_some _ _ _ ?_ (ℓ := {_fmt_K(slope_K, K)}) ?_ ?_ ?_",
            "  · intro h",
            "    have him := congrArg QuadraticAlgebra.im h",
            "    simp at him; norm_num at him",
            "  · simp [QuadraticAlgebra.ext_iff, Affine.negY, WeierstrassCurve.baseChange];",
            "      norm_num [QuadraticAlgebra.norm_def]",
            "  · simp [QuadraticAlgebra.ext_iff, Affine.addX, WeierstrassCurve.baseChange,",
            "      WeierstrassCurve.b₂]; norm_num",
            "  · simp [QuadraticAlgebra.ext_iff, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,",
            "      WeierstrassCurve.baseChange, WeierstrassCurve.b₂]; norm_num",
        ])

    # 4. Infinite order of G_min
    zmod_eq_xy = _fmt_zmod_eq(Emin, "x", "y")
    zmod_eq_pair = _fmt_zmod_eq(Emin, "xy.1", "xy.2")
    zmod_simp = ["WeierstrassCurve.map"]
    if any(v == 0 for v in Emin):
        zmod_simp.append("map_zero")
    if any(abs(v) == 1 for v in Emin):
        zmod_simp.append("map_one")
    if any(v < 0 for v in Emin):
        zmod_simp.append("map_neg")
    if any(abs(v) >= 2 for v in Emin):
        zmod_simp.append("map_ofNat")
    lines.extend([
        "",
        f"/-! ## 4. Infinite order of `G{N}_min` -/",
        "",
        f"private theorem equation_Emin{N}_zmod_iff (p : ℕ) (x y : ZMod p) :",
        f"    (Emin{N}.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔",
        f"      {zmod_eq_xy} := by",
        "  rw [Affine.equation_iff]",
        f"  simp only [{', '.join(zmod_simp)}]",
        "  constructor <;> intro h <;> linear_combination h",
        "",
        f"private theorem card_point_Emin{N}_zmod (p : ℕ) [Fact p.Prime]",
        f"    [(Emin{N}.map (Int.castRingHom (ZMod p))).IsElliptic] :",
        f"    Nat.card (Emin{N}.map (Int.castRingHom (ZMod p))).toAffine.Point =",
        f"      Fintype.card {{xy : ZMod p × ZMod p // {zmod_eq_pair}}} + 1 := by",
        "  rw [← pointCount_eq_card_point, pointCount_def,",
        "    Nat.card_congr (Equiv.subtypeEquivRight",
        f"      (q := fun xy : ZMod p × ZMod p ↦ {zmod_eq_pair})",
        f"      fun xy ↦ equation_Emin{N}_zmod_iff p xy.1 xy.2),",
        "    Nat.card_eq_fintype_card]",
        "",
    ])

    def _emit_card_zmod(p: int, cnt: int, tag: str) -> None:
        lines.extend([
            f"private theorem isElliptic_Emin{N}_zmod_{tag} : (Emin{N}.map (Int.castRingHom (ZMod {p}))).IsElliptic := by",
            "  rw [isElliptic_iff]; decide +kernel",
            "",
            f"private theorem card_Emin{N}_zmod_{tag} :",
            f"    Nat.card (Emin{N}.map (Int.castRingHom (ZMod {p}))).toAffine.Point = {cnt} := by",
            f"  have := isElliptic_Emin{N}_zmod_{tag}",
            f"  rw [card_point_Emin{N}_zmod]; decide +kernel",
            "",
        ])

    if tors_choice[0] == "bot":
        (p1, c1), (p2, c2) = tors_choice[1]
        _emit_card_zmod(p1, c1, "p1")
        _emit_card_zmod(p2, c2, "p2")
        lines.extend([
            f"theorem torsion_Emin{N}_eq_bot : AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point = ⊥ :=",
            f"  S51.torsion_eq_bot_of_coprime Emin{N} (p := {p1}) (q := {p2})",
            f"    (by rw [Δ_Emin{N}]; norm_num) (by rw [Δ_Emin{N}]; norm_num)",
            f"    card_Emin{N}_zmod_p1 card_Emin{N}_zmod_p2 (by norm_num)",
            "",
            f"theorem not_isOfFinAddOrder_G{N} : ¬ IsOfFinAddOrder G{N}_min := by",
            "  intro hfin",
            f"  have hmem : G{N}_min ∈ AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point :=",
            "    (AddCommGroup.mem_torsion _).mpr hfin",
            f"  rw [torsion_Emin{N}_eq_bot, AddSubgroup.mem_bot] at hmem",
            "  exact Point.some_ne_zero _ hmem",
        ])
    elif tors_choice[0] == "dvd2_single":
        p1, c1 = tors_choice[1]
        _emit_card_zmod(p1, c1, "p1")
        lines.extend([
            f"theorem card_torsion_Emin{N}_dvd_two :",
            f"    Nat.card (AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point) ∣ 2 := by",
            f"  rw [← card_Emin{N}_zmod_p1]",
            f"  exact card_torsion_dvd_card_zmod Emin{N} (q := {p1}) (by norm_num) (by norm_num)",
            f"    (by rw [Δ_Emin{N}]; norm_num)",
            "",
            f"theorem not_isOfFinAddOrder_G{N} : ¬ IsOfFinAddOrder G{N}_min := by",
            "  intro hfin",
            f"  have hmem : G{N}_min ∈ AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point :=",
            "    (AddCommGroup.mem_torsion _).mpr hfin",
            f"  have hcard := card_nsmul_eq_zero' (x := (⟨G{N}_min, hmem⟩ : AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point))",
            f"  obtain ⟨k, hk⟩ := card_torsion_Emin{N}_dvd_two",
            f"  have h2sub : 2 • (⟨G{N}_min, hmem⟩ : AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point) = 0 := by",
            "    rw [hk, mul_nsmul, hcard, smul_zero]",
            f"  have h2 : 2 • G{N}_min = 0 := congrArg Subtype.val h2sub",
            f"  rw [two_nsmul_G{N}_min] at h2",
            "  exact Point.some_ne_zero _ h2",
        ])
    elif tors_choice[0] == "dvd2_pair":
        (p1, c1), (p2, c2) = tors_choice[1]
        _emit_card_zmod(p1, c1, "p1")
        _emit_card_zmod(p2, c2, "p2")
        lines.extend([
            f"theorem card_torsion_Emin{N}_dvd_two :",
            f"    Nat.card (AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point) ∣ 2 := by",
            f"  have h1 : Nat.card (AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point) ∣ {c1} := by",
            f"    rw [← card_Emin{N}_zmod_p1]",
            f"    exact card_torsion_dvd_card_zmod Emin{N} (q := {p1}) (by norm_num) (by norm_num)",
            f"      (by rw [Δ_Emin{N}]; norm_num)",
            f"  have h2 : Nat.card (AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point) ∣ {c2} := by",
            f"    rw [← card_Emin{N}_zmod_p2]",
            f"    exact card_torsion_dvd_card_zmod Emin{N} (q := {p2}) (by norm_num) (by norm_num)",
            f"      (by rw [Δ_Emin{N}]; norm_num)",
            "  simpa using Nat.dvd_gcd h1 h2",
            "",
            f"theorem not_isOfFinAddOrder_G{N} : ¬ IsOfFinAddOrder G{N}_min := by",
            "  intro hfin",
            f"  have hmem : G{N}_min ∈ AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point :=",
            "    (AddCommGroup.mem_torsion _).mpr hfin",
            f"  have hcard := card_nsmul_eq_zero' (x := (⟨G{N}_min, hmem⟩ : AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point))",
            f"  obtain ⟨k, hk⟩ := card_torsion_Emin{N}_dvd_two",
            f"  have h2sub : 2 • (⟨G{N}_min, hmem⟩ : AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point) = 0 := by",
            "    rw [hk, mul_nsmul, hcard, smul_zero]",
            f"  have h2 : 2 • G{N}_min = 0 := congrArg Subtype.val h2sub",
            f"  rw [two_nsmul_G{N}_min] at h2",
            "  exact Point.some_ne_zero _ h2",
        ])
    else:
        p1, c1 = tors_choice[1]
        _emit_card_zmod(p1, c1, "p1")
        lines.extend([
            f"theorem card_torsion_Emin{N}_dvd_four :",
            f"    Nat.card (AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point) ∣ 4 := by",
            f"  rw [← card_Emin{N}_zmod_p1]",
            f"  exact card_torsion_dvd_card_zmod Emin{N} (q := {p1}) (by norm_num) (by norm_num)",
            f"    (by rw [Δ_Emin{N}]; norm_num)",
            "",
            f"theorem not_isOfFinAddOrder_G{N} : ¬ IsOfFinAddOrder G{N}_min := by",
            "  intro hfin",
            f"  have hmem : G{N}_min ∈ AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point :=",
            "    (AddCommGroup.mem_torsion _).mpr hfin",
            f"  have hcard := card_nsmul_eq_zero' (x := (⟨G{N}_min, hmem⟩ : AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point))",
            f"  obtain ⟨k, hk⟩ := card_torsion_Emin{N}_dvd_four",
            f"  have h4sub : 4 • (⟨G{N}_min, hmem⟩ : AddCommGroup.torsion (Emin{N}⁄ℚ).toAffine.Point) = 0 := by",
            "    rw [hk, mul_nsmul, hcard, smul_zero]",
            f"  have h4 : 4 • G{N}_min = 0 := congrArg Subtype.val h4sub",
            f"  have h4' : 4 • G{N}_min = 2 • (2 • G{N}_min) := by rw [smul_smul]; rfl",
            f"  rw [h4', two_nsmul_G{N}_min, two_nsmul] at h4",
            f"  have hy : {_fmt_rat_Q(twoG_min[1])} ≠ (Emin{N}⁄ℚ).toAffine.negY {_fmt_rat_Q(twoG_min[0])} {_fmt_rat_Q(twoG_min[1])} := by",
            "    simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num",
            "  rw [Point.add_self_of_Y_ne hy] at h4",
            "  exact Point.some_ne_zero _ h4",
        ])

    # 5. DupBounds
    F_str = _poly_ab_hom4(dup["F"])
    G_str = _poly_ab_hom4(dup["G"])
    lines.extend([
        "",
        f"/-! ## 5. Explicit duplication height bounds for `Emin{N}` -/",
        "",
        f"theorem dupNum_Emin{N} (a b : ℤ) : dupNum Emin{N} a b = {F_str} := by",
        "  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]",
        "  ring",
        "",
        f"theorem dupDen_Emin{N} (a b : ℤ) : dupDen Emin{N} a b = {G_str} := by",
        "  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]",
        "  ring",
        "",
        f"private theorem le_max_Emin{N}_nonneg (a b : ℝ) (hb : 0 ≤ b) :",
        f"    a ^ 4 + b ^ 4 ≤ {dup['n0']} * max |{F_str}| |{G_str}| := by",
    ])

    pieces = dup["pieces"]
    # Emit nested rcases le_total over each breakpoint!
    indent = "  "
    for idx_p, (kind, p, q, tag, cc) in enumerate(pieces):
        h_lo_nm = f"h{idx_p - 1}" if idx_p > 0 else None
        h_hi_nm = f"h{idx_p}" if idx_p < len(pieces) - 1 else None
        if idx_p < len(pieces) - 1:
            # Breakpoint is `q` (for ray_lo, q == p; for seg, upper end is q)
            lines.append(f"{indent}rcases le_total a ({_fmt_rat_bare(q)} * b) with h{idx_p} | h{idx_p}")
            body = _emit_bernstein_piece_body(kind, p, q, tag, cc, dup["n0"], F_str, G_str, indent + "  ", h_lo_nm, h_hi_nm)
            lines.append(f"{indent}· {body[0].lstrip()}")
            lines.extend(body[1:])
            lines.append(f"{indent}·")
            indent += "  "
        else:
            body = _emit_bernstein_piece_body(kind, p, q, tag, cc, dup["n0"], F_str, G_str, indent, h_lo_nm, h_hi_nm)
            lines.extend(body)

    lines.extend([
        "",
        f"theorem dupBounds_Emin{N} : DupBounds Emin{N} {dup['eps']} {dup['n0']} {dup['K']} where",
        "  ε_pos := by norm_num",
        "  gcd_dvd a b hab := by",
        "    refine gcd_dvd_of_identities hab",
        f"      ⟨{_poly_ab_hom3(dup['A1'])},",
        f"       {_poly_ab_hom3(dup['B1'])}, ?_⟩",
        f"      ⟨{_poly_ab_hom3(dup['A2'])},",
        f"       {_poly_ab_hom3(dup['B2'])}, ?_⟩",
        f"    · rw [dupNum_Emin{N}, dupDen_Emin{N}]; push_cast; ring",
        f"    · rw [dupNum_Emin{N}, dupDen_Emin{N}]; push_cast; ring",
        "  le_max a b hb := by",
        f"    rw [dupNum_Emin{N}, dupDen_Emin{N}]",
        f"    exact_mod_cast le_max_Emin{N}_nonneg (a : ℝ) (b : ℝ) (by exact_mod_cast hb.le)",
        "  max_le a b := by",
        f"    rw [dupNum_Emin{N}, dupDen_Emin{N}]",
        "    push_cast",
        "    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)",
        "    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)",
        "    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)",
        "    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)",
        "    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)",
        "    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04",
        "    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith",
        "",
        f"/-! ## 6. Quadratic-residue sieve on `|X| ≤ {B_height}` -/",
        "",
    ])

    def _emit_cubic_neg_lemma(name: str, cub_fn: str, lo_val: int, d_tup: Tuple[int, int, int, int], unfold_name: str) -> None:
        d3, d2, d1, d0 = d_tup
        x0 = lo_val - 1
        lines.extend([
            f"private theorem {name} {{x : ℤ}} (hx : x < {lo_val}) : {cub_fn} x < 0 := by",
            f"  obtain ⟨u, rfl⟩ : ∃ u, x = {x0} - u := ⟨{x0} - x, by ring⟩",
            "  have hu : 0 ≤ u := by linarith",
            "  have h2 : 0 ≤ u ^ 2 := by positivity",
            "  have h3 : 0 ≤ u ^ 3 := by positivity",
            f"  have : {cub_fn} ({x0} - u) = -({d3} * u ^ 3 + {d2} * u ^ 2 + {d1} * u + {d0}) := by",
            f"    rw [{unfold_name}]; ring",
            "  rw [this]; linarith",
            "",
        ])

    def _make_blocks(lo_v: int, hi_v: int, step: int = 850) -> List[Tuple[int, int]]:
        blks = []
        cur = lo_v
        while cur <= hi_v:
            ln = min(step, hi_v - cur + 1)
            blks.append((cur, ln))
            cur += ln
        return blks

    surv_int_str = "[" + ", ".join(str(x) for x in surv_int) + "]"
    int_blocks = _make_blocks(neg_lo, B_height)

    if is_short:
        cub_fn_int = f"cubic ({ma2}) ({ma4}) ({ma6})"
        sieve_fn_int = f"sieve ({ma2}) ({ma4}) ({ma6})"
        sieve_sound_int = "sieve_sound"
        unfold_int = "cubic"
    else:
        c3, c2, c1, c0 = cub_int
        lines.extend([
            f"private def cubic{N} (x : ℤ) : ℤ := {c3} * x ^ 3 + ({c2}) * x ^ 2 + ({c1}) * x + ({c0})",
            "",
            f"private def sieve{N} (exc : List ℤ) : ℤ → ℕ → Bool",
            "  | _, 0 => true",
            f"  | lo, n + 1 => (nonSq (cubic{N} lo) || exc.contains lo) && sieve{N} exc (lo + 1) n",
            "",
            f"private theorem sieve{N}_sound {{exc : List ℤ}} : ∀ {{lo : ℤ}} {{n : ℕ}},",
            f"    sieve{N} exc lo n = true → ∀ x : ℤ, lo ≤ x → x < lo + n → IsSquare (cubic{N} x) → x ∈ exc",
            "  | lo, 0, _, x, h1, h2, _ => by simp at h2; omega",
            "  | lo, n + 1, h, x, h1, h2, hsq => by",
            f"    rw [sieve{N}, Bool.and_eq_true, Bool.or_eq_true] at h",
            "    rcases eq_or_lt_of_le h1 with rfl | hlt",
            "    · rcases h.1 with h0 | h0",
            "      · exact absurd hsq (not_isSquare_of_nonSq h0)",
            "      · simpa using h0",
            f"    · exact sieve{N}_sound h.2 x (by omega) (by push_cast at h2; omega) hsq",
            "",
        ])
        cub_fn_int = f"cubic{N}"
        sieve_fn_int = f"sieve{N}"
        sieve_sound_int = f"sieve{N}_sound"
        unfold_int = f"cubic{N}"

    for bi, (blo, bln) in enumerate(int_blocks):
        lines.append(
            f"private theorem sieve_Emin{N}_{bi} : {sieve_fn_int} {surv_int_str} ({blo}) {bln} = true := by decide +kernel"
        )
    lines.append("")
    _emit_cubic_neg_lemma(f"cubic_Emin{N}_neg", cub_fn_int, neg_lo, neg_d, unfold_int)

    lines.extend([
        f"theorem intCast_mem_of_isSquare_Emin{N} {{X : ℤ}} (hsq : IsSquare ({cub_fn_int} X))",
        f"    (hB : |X| ≤ {B_height}) : X ∈ ({surv_int_str} : List ℤ) := by",
        f"  have hhi : X ≤ {B_height} := (le_abs_self X).trans hB",
        f"  have hlo : {neg_lo} ≤ X := by",
        "    by_contra hlt",
        f"    exact absurd hsq.nonneg (not_le.mpr (cubic_Emin{N}_neg (not_le.mp hlt)))",
        f"  have H : ∀ {{lo : ℤ}} {{n : ℕ}}, {sieve_fn_int} {surv_int_str} lo n = true →",
        f"      lo ≤ X → X < lo + n → X ∈ ({surv_int_str} : List ℤ) :=",
        f"    fun hb h1 h2 ↦ {sieve_sound_int} hb X h1 h2 hsq",
    ])
    for bi, (blo, bln) in enumerate(int_blocks):
        if bi < len(int_blocks) - 1:
            nxt = blo + bln
            lines.append(f"  rcases lt_or_ge X ({nxt}) with hb{bi} | hb{bi}")
            lines.append(f"  · exact H sieve_Emin{N}_{bi} (by omega) (by omega)")
        else:
            lines.append(f"  exact H sieve_Emin{N}_{bi} (by omega) (by omega)")

    if q_den > 1:
        _, sa2, sa4, sa6 = cub_sc
        surv_sc_str = "[" + ", ".join(str(x) for x in surv_sc_all) + "]"
        sc_blocks = _make_blocks(sc_neg_lo, B_height)
        lines.append("")
        for bi, (blo, bln) in enumerate(sc_blocks):
            lines.append(
                f"private theorem sieve_Emin{N}_sc_{bi} : sieve ({sa2}) ({sa4}) ({sa6}) {surv_sc_str} ({blo}) {bln} = true := by decide +kernel"
            )
        lines.append("")
        _emit_cubic_neg_lemma(
            f"cubic_Emin{N}_sc_neg",
            f"cubic ({sa2}) ({sa4}) ({sa6})",
            sc_neg_lo,
            sc_neg_d,
            "cubic",
        )
        lines.extend([
            f"theorem scaled_mem_of_isSquare_Emin{N} {{X' : ℤ}}",
            f"    (hsq : IsSquare (cubic ({sa2}) ({sa4}) ({sa6}) X'))",
            f"    (hB : |X'| ≤ {B_height}) : X' ∈ ({surv_sc_str} : List ℤ) := by",
            f"  have hhi : X' ≤ {B_height} := (le_abs_self X').trans hB",
            f"  have hlo : {sc_neg_lo} ≤ X' := by",
            "    by_contra hlt",
            f"    exact absurd hsq.nonneg (not_le.mpr (cubic_Emin{N}_sc_neg (not_le.mp hlt)))",
            f"  have H : ∀ {{lo : ℤ}} {{n : ℕ}}, sieve ({sa2}) ({sa4}) ({sa6}) {surv_sc_str} lo n = true →",
            f"      lo ≤ X' → X' < lo + n → X' ∈ ({surv_sc_str} : List ℤ) :=",
            "    fun hb h1 h2 ↦ sieve_sound hb X' h1 h2 hsq",
        ])
        for bi, (blo, bln) in enumerate(sc_blocks):
            if bi < len(sc_blocks) - 1:
                nxt = blo + bln
                lines.append(f"  rcases lt_or_ge X' ({nxt}) with hb{bi} | hb{bi}")
                lines.append(f"  · exact H sieve_Emin{N}_sc_{bi} (by omega) (by omega)")
            else:
                lines.append(f"  exact H sieve_Emin{N}_sc_{bi} (by omega) (by omega)")

    # 7. Non-divisibility of G_min and yK
    H_2G = common.pt_height_Q(twoG_min)
    lines.extend([
        "",
        f"/-! ## 7. Non-divisibility of `G{N}_min` and `yK{N}` -/",
        "",
        f"private theorem ptHeight_two_G{N} : ptHeight (2 • G{N}_min) = {H_2G} := by",
        f"  rw [two_nsmul_G{N}_min, ptHeight]",
    ])
    if twoG_min[0].denominator == 1:
        lines.append("  simp [ratHeight_intCast]")
    else:
        lines.append(
            f"  have hdiv := ratHeight_intCast_div ({twoG_min[0].numerator}) ({twoG_min[0].denominator}) (by norm_num)"
        )
        lines.append("  norm_num at hdiv")
        if twoG_min[0].numerator < 0:
            lines.append("  simpa only [neg_div] using hdiv")
        else:
            lines.append("  exact hdiv")

    def _emit_survivor_case(x_val: int, is_scaled: bool, ind: str) -> List[str]:
        out: List[str] = []
        if is_scaled:
            x_rat = Fraction(x_val, q_den * q_den)
            p_term = f"Point.some ((({x_val} : ℤ) : ℚ) / ((({q_den} : ℕ) : ℚ) ^ 2)) y h"
        else:
            x_rat = Fraction(x_val, 1)
            p_term = f"Point.some (({x_val} : ℤ) : ℚ) y h"
        if is_scaled and x_val % q_den == 0:
            out.append(f"{ind}exact hndvd (by norm_num)")
            return out
        hx_tail = "; dsimp only [Point.xRep]; congr 1" if is_scaled else "; rfl"
        if T2 is not None and x_rat == T2[0]:
            out.append(f"{ind}have hx_eq : ({p_term}).xRep = T2_{N}.xRep := by rw [T2_{N}]{hx_tail}")
            out.append(f"{ind}rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e")
            out.append(f"{ind}· have h2G : (2 : ℤ) • G{N}_min = 0 := by")
            out.append(f"{ind}    rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, h2T, zsmul_zero]")
            out.append(f"{ind}  exact hfin 2 (by norm_num) h2G")
            out.append(f"{ind}· have h2G : (2 : ℤ) • G{N}_min = 0 := by")
            out.append(f"{ind}    rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, zsmul_neg, h2T, neg_zero, zsmul_zero]")
            out.append(f"{ind}  exact hfin 2 (by norm_num) h2G")
        elif x_rat == G_min[0]:
            out.append(f"{ind}have hx_eq : ({p_term}).xRep = G{N}_min.xRep := by rw [G{N}_min]{hx_tail}")
            out.append(f"{ind}rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e")
            out.append(f"{ind}· rw [e] at hS'")
            out.append(f"{ind}  exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])")
            out.append(f"{ind}· rw [e, zsmul_neg] at hS'")
            out.append(f"{ind}  exact hfin ((n : ℤ) + 1) (by omega)")
            out.append(f"{ind}    (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])")
        elif G_add_T2 is not None and x_rat == G_add_T2[0]:
            out.append(
                f"{ind}have hx_eq : ({p_term}).xRep = (G{N}_min + T2_{N}).xRep := by rw [G{N}_add_T2]{hx_tail}"
            )
            out.append(f"{ind}have h2add : (2 : ℤ) • (G{N}_min + T2_{N}) = (2 : ℤ) • G{N}_min := by rw [zsmul_add, h2T, add_zero]")
            out.append(f"{ind}rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e")
            out.append(f"{ind}· rw [e] at hS'")
            out.append(f"{ind}  have h2eq : (2 * (n : ℤ)) • G{N}_min = (2 : ℤ) • G{N}_min := by")
            out.append(f"{ind}    calc (2 * (n : ℤ)) • G{N}_min = (n : ℤ) • ((2 : ℤ) • G{N}_min) := by rw [mul_comm, mul_zsmul]")
            out.append(f"{ind}      _ = (n : ℤ) • ((2 : ℤ) • (G{N}_min + T2_{N})) := by rw [h2add]")
            out.append(f"{ind}      _ = (2 : ℤ) • ((n : ℤ) • (G{N}_min + T2_{N})) := by rw [← mul_zsmul, mul_comm, mul_zsmul]")
            out.append(f"{ind}      _ = (2 : ℤ) • G{N}_min := by rw [hS']")
            out.append(f"{ind}  exact hfin (2 * (n : ℤ) - 2) (by omega) (by rw [sub_zsmul, h2eq, add_neg_cancel])")
            out.append(f"{ind}· rw [e, zsmul_neg] at hS'")
            out.append(f"{ind}  have h2eq : (2 * (n : ℤ)) • G{N}_min = -((2 : ℤ) • G{N}_min) := by")
            out.append(f"{ind}    calc (2 * (n : ℤ)) • G{N}_min = (n : ℤ) • ((2 : ℤ) • G{N}_min) := by rw [mul_comm, mul_zsmul]")
            out.append(f"{ind}      _ = (n : ℤ) • ((2 : ℤ) • (G{N}_min + T2_{N})) := by rw [h2add]")
            out.append(f"{ind}      _ = (2 : ℤ) • ((n : ℤ) • (G{N}_min + T2_{N})) := by rw [← mul_zsmul, mul_comm, mul_zsmul]")
            out.append(f"{ind}      _ = (2 : ℤ) • (-G{N}_min) := by rw [neg_eq_iff_eq_neg.mp hS']")
            out.append(f"{ind}      _ = -((2 : ℤ) • G{N}_min) := zsmul_neg _ _")
            out.append(f"{ind}  exact hfin (2 * (n : ℤ) + 2) (by omega) (by rw [add_zsmul, h2eq, neg_add_cancel])")
        else:
            raise AssertionError(
                f"Unidentified sieve survivor x={x_rat} on {spec.label} (T2={T2}, G={G_min}, G+T2={G_add_T2})"
            )
        return out

    lines.extend([
        "",
        f"theorem nsmul_ne_G{N} {{n : ℕ}} (hn : 3 ≤ n) (S : (Emin{N}⁄ℚ).toAffine.Point) : n • S ≠ G{N}_min := by",
        "  intro hS",
        f"  have hfin : ∀ k : ℤ, k ≠ 0 → k • G{N}_min = 0 → False := fun k hk h0 ↦",
        f"    not_isOfFinAddOrder_G{N} (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)",
        f"  have hptS_le : ptHeight S ≤ {B_height} := by",
        "    by_contra hlt",
        f"    have h1 : {B_height + 1} ≤ ptHeight S := by omega",
        f"    have hpow := dupBounds_Emin{N}.ptHeight_pow_le_of_nsmul_eq (N := 3) (by norm_num) hn hS",
        f"    rw [ptHeight_two_G{N}] at hpow",
        "    have h3 := le_trans (Nat.pow_le_pow_left h1 (12 * 3 ^ 2)) hpow",
        "    norm_num at h3",
    ])
    if tors_ord == 2:
        lines.append(f"  have h2T : (2 : ℤ) • T2_{N} = 0 := by rw [two_zsmul, ← two_nsmul, two_nsmul_T2_{N}]")

    if q_den == 1:
        lines.extend([
            f"  obtain ⟨X, y, h, rfl⟩ := exists_intCast_eq_of_nsmul_eq_some Emin{N} S nonsingular_G{N} hS",
            f"  have hB : |X| ≤ {B_height} := by",
            "    rw [ptHeight, ratHeight_intCast] at hptS_le",
            "    have : X.natAbs ≤ " + str(B_height) + " := le_trans (le_max_left _ 1) hptS_le",
            "    rw [← Int.natCast_natAbs]; exact_mod_cast this",
            f"  have hsq : IsSquare ({cub_fn_int} X) := by",
        ])
        if is_short:
            lines.extend([
                "    refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩",
                "    have heq := (equation_iff _ _).mp h.1",
                "    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,",
                "      algebraMap_int_eq, eq_intCast] at heq",
                "    rw [cubic]; push_cast at heq ⊢; linear_combination -heq",
            ])
        else:
            lines.extend([
                f"    refine Rat.isSquare_intCast_iff.mp ⟨2 * y + ({ma1} : ℚ) * (X : ℚ) + ({ma3} : ℚ), ?_⟩",
                "    have heq := (equation_iff _ _).mp h.1",
                "    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,",
                "      algebraMap_int_eq, eq_intCast] at heq",
                f"    rw [cubic{N}]; push_cast at heq ⊢; linear_combination -4 * heq",
            ])
        lines.extend([
            f"  have hmem := intCast_mem_of_isSquare_Emin{N} hsq hB",
            "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem",
            f"  have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G{N}_min := by rw [natCast_zsmul, hS]",
        ])
        if len(surv_int) == 1:
            lines.append("  subst hmem")
            lines.extend(_emit_survivor_case(surv_int[0], False, "  "))
        else:
            pat = " | ".join(["rfl"] * len(surv_int))
            lines.append(f"  rcases hmem with {pat}")
            for xv in surv_int:
                body = _emit_survivor_case(xv, False, "    ")
                lines.append(f"  · {body[0].lstrip()}")
                lines.extend(body[1:])
    else:
        # q_den > 1: use HeegnerDenom.exists_int_or_div_sq_of_nsmul_eq!
        u_G = G_min[0].numerator
        lines.extend([
            f"  have hG_eq : G{N}_min = .some ((({u_G} : ℤ) : ℚ) / (({q_den} : ℚ) ^ 2)) {_fmt_rat_Q(G_min[1])} (by",
            f"      convert nonsingular_G{N} using 1; norm_num) := by",
            f"    rw [G{N}_min]; exact some_eq_some (by norm_num) rfl",
            "  rw [hG_eq] at hS",
            f"  rcases exists_int_or_div_sq_of_nsmul_eq ({ma2}) ({ma4}) ({ma6}) (q := {q_den}) (by norm_num) _ S hS with",
            "    ⟨X, y, h, rfl, hXle, hsq⟩ | ⟨X', y, h, rfl, hndvd, hXle, hsq⟩",
            "  · rw [← hG_eq] at hS",
            f"    have hB : |X| ≤ {B_height} := by",
            "      rw [← Int.natCast_natAbs]; exact_mod_cast le_trans hXle hptS_le",
            f"    have hmem := intCast_mem_of_isSquare_Emin{N} hsq hB",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem",
            f"    have hS' : (n : ℤ) • Point.some (X : ℚ) y h = G{N}_min := by rw [natCast_zsmul, hS]",
        ])
        if len(surv_int) == 1:
            lines.append("    subst hmem")
            lines.extend(_emit_survivor_case(surv_int[0], False, "    "))
        else:
            pat = " | ".join(["rfl"] * len(surv_int))
            lines.append(f"    rcases hmem with {pat}")
            for xv in surv_int:
                body = _emit_survivor_case(xv, False, "      ")
                lines.append(f"    · {body[0].lstrip()}")
                lines.extend(body[1:])

        lines.extend([
            "  · rw [← hG_eq] at hS",
            f"    have hB : |X'| ≤ {B_height} := by",
            "      rw [← Int.natCast_natAbs]; exact_mod_cast le_trans hXle hptS_le",
            f"    have hsq' : IsSquare (cubic ({cub_sc[1]}) ({cub_sc[2]}) ({cub_sc[3]}) X') := by",
            "      convert hsq using 2 <;> norm_num",
            f"    have hmem := scaled_mem_of_isSquare_Emin{N} hsq' hB",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem",
            f"    have hS' : (n : ℤ) • Point.some ((X' : ℚ) / ((({q_den} : ℕ) : ℚ) ^ 2)) y h = G{N}_min := by",
            "      rw [natCast_zsmul, hS]",
        ])
        if len(surv_sc_all) == 1:
            lines.append("    subst hmem")
            lines.extend(_emit_survivor_case(surv_sc_all[0], True, "    "))
        else:
            pat = " | ".join(["rfl"] * len(surv_sc_all))
            lines.append(f"    rcases hmem with {pat}")
            for xv in surv_sc_all:
                body = _emit_survivor_case(xv, True, "      ")
                lines.append(f"    · {body[0].lstrip()}")
                lines.extend(body[1:])

    # Final yK_not_mem_nsmul
    lines.extend([
        "",
        f"/-- **Kolyvagin `(h5)` for `{spec.label}` over `{K}` at every odd prime `p`**. -/",
        f"theorem yK{N}_not_mem_nsmul {{p : ℕ}} (hp : p.Prime) (hp2 : p ≠ 2)",
        f"    (Q : (E{N}Q⁄{K}).toAffine.Point) : p • Q ≠ yK{N} := by",
        "  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)",
    ])
    if k_mult == 1 and has_t2 == 0:
        lines.append(f"  have hPm : ∀ S : (Emin{N}⁄ℚ).toAffine.Point, p • S ≠ G{N}_min := nsmul_ne_G{N} hp3")
    elif k_mult == 1 and has_t2 == 1:
        lines.extend([
            "  obtain ⟨k, hk⟩ : Odd p := hp.odd_of_ne_two hp2",
            f"  have hpT : p • T2_{N} = T2_{N} := by",
            f"    rw [hk, add_nsmul, mul_nsmul, two_nsmul_T2_{N}, nsmul_zero, zero_add, one_nsmul]",
            f"  have hPm : ∀ S : (Emin{N}⁄ℚ).toAffine.Point, p • S ≠ G{N}_min + T2_{N} := by",
            "    intro S hS",
            f"    apply nsmul_ne_G{N} hp3 (S + T2_{N})",
            f"    rw [nsmul_add, hS, hpT, add_assoc, ← two_nsmul, two_nsmul_T2_{N}, add_zero]",
        ])
    elif k_mult == 2 and has_t2 == 0:
        lines.extend([
            "  have hodd : Odd p := hp.odd_of_ne_two hp2",
            f"  have hPm : ∀ S : (Emin{N}⁄ℚ).toAffine.Point, p • S ≠ 2 • G{N}_min :=",
            f"    ne_nsmul_two_nsmul_of_odd hodd (nsmul_ne_G{N} hp3)",
        ])

    lines.extend([
        f"  exact ne_nsmul_of_twistEquiv_sub curve{N} (D := {d_tw}) (by norm_num) {sqrt_sq}",
        f"    {gal_ne} {gal_sqrt} quadTwistEquiv_yK{N}_sub",
        f"    (ne_nsmul_of_addEquiv equivEmin{N} hPm) Q",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])

    path = out_dir / f"Saturation{N}.lean"
    _write(path, "\n".join(lines))
    return path
