"""Emit TightSaturation (`Saturation{tag}.lean`) and Strong BSD (`StrongBSD{tag}.lean`)
for T018 prime-level curves (`300 < N < 700`).

Supports:
  - All three CM fields: `Kneg2` (`d_tw = -2`), `Kneg7` (`d_tw = -7`), `Kneg19` (`d_tw = -19`).
  - `TightSaturation.ScaledDupBounds` (`S`-scaled height `max(|a|, S|b|)` + 1-var projective Hensel
    `liftRoots` local `gcd(dupNum, dupDen)` cap + exact `S`-scaled Bernstein positivity).
  - Arbitrary composite generator denominator `q_den` via `exists_divisor_sq_of_nsmul_eq` and
    `sieveB` in `<= 850`-element blocks, handling arbitrary small multiples `m * G + j * T2` and
    false QR positives automatically.
  - Both Neumann–Setzer (`353a1/2`, `593a1/2`) and trivial-torsion `#Sha = 1` curves (`431a1`,
    `503a1/b1`, `659a1`, `443a1`, `307a1/b1/c1/d1`, `557a1`) through `PrimeLevelCertificate`
    and `strongBSD_of_primeLevelCertificate`!
"""

from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import common
import t018_registry as reg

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


def _fmt_int_paren(n: int) -> str:
    return f"({n})" if n < 0 else str(n)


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


def _lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def _poly_ab_hom4(coeffs: Sequence[int], a_var: str = "a", b_var: str = "b") -> str:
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


def _emit_scaled_bernstein_piece(
    kind: str,
    p: Fraction,
    q: Fraction,
    tag_fg: str,
    cc: Sequence[Fraction],
    S4: int,
    n0: int,
    FS_str: str,
    GS_str: str,
    indent: str,
    h_lo: Optional[str] = None,
    h_hi: Optional[str] = None,
) -> List[str]:
    """Emit Lean proof lines proving `S4 * (a ^ 4 + u ^ 4) <= n0 * max |FS(a, u)| |GS(a, u)|`."""
    out: List[str] = []
    if tag_fg == "F":
        target = FS_str
        max_lem = "le_max_of_le_left (le_abs_self _)"
    elif tag_fg == "-F":
        target = f"-({FS_str})"
        max_lem = "le_max_of_le_left (neg_le_abs _)"
    elif tag_fg == "G":
        target = GS_str
        max_lem = "le_max_of_le_right (le_abs_self _)"
    else:
        target = f"-({GS_str})"
        max_lem = "le_max_of_le_right (neg_le_abs _)"

    if kind == "ray_lo":
        D = 1
        for c in cc:
            D = _lcm(D, c.denominator)
        int_c = [int(c * D) for c in cc]
        assert all(v >= 0 for v in int_c)
        poly_s = _poly_ab_hom4(int_c, "s", "u")
        out.append(f"{indent}set s : ℝ := {_fmt_rat_bare(p)} * u - a")
        out.append(f"{indent}have hs : 0 ≤ s := sub_nonneg.mpr {h_hi}")
        out.append(f"{indent}have key : 0 ≤ {poly_s} := by positivity")
        out.append(
            f"{indent}have hid : ({D} : ℝ) * ({n0} * ({target}) - {S4} * (a ^ 4 + u ^ 4)) = {poly_s} := by"
        )
        out.append(f"{indent}  dsimp only [s]; ring")
        out.append(
            f"{indent}refine le_trans ?_ (mul_le_mul_of_nonneg_left ({max_lem}) (by norm_num))"
        )
        out.append(f"{indent}linarith")
    elif kind == "ray_hi":
        D = 1
        for c in cc:
            D = _lcm(D, c.denominator)
        int_c = [int(c * D) for c in cc]
        assert all(v >= 0 for v in int_c)
        poly_s = _poly_ab_hom4(int_c, "s", "u")
        out.append(f"{indent}set s : ℝ := a - {_fmt_rat_bare(p)} * u")
        out.append(f"{indent}have hs : 0 ≤ s := sub_nonneg.mpr {h_lo}")
        out.append(f"{indent}have key : 0 ≤ {poly_s} := by positivity")
        out.append(
            f"{indent}have hid : ({D} : ℝ) * ({n0} * ({target}) - {S4} * (a ^ 4 + u ^ 4)) = {poly_s} := by"
        )
        out.append(f"{indent}  dsimp only [s]; ring")
        out.append(
            f"{indent}refine le_trans ?_ (mul_le_mul_of_nonneg_left ({max_lem}) (by norm_num))"
        )
        out.append(f"{indent}linarith")
    else:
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
        out.append(f"{indent}set s : ℝ := {_fmt_rat_bare(q)} * u - a")
        out.append(f"{indent}set t : ℝ := a - {_fmt_rat_bare(p)} * u")
        out.append(f"{indent}have hs : 0 ≤ s := sub_nonneg.mpr {h_hi}")
        out.append(f"{indent}have ht : 0 ≤ t := sub_nonneg.mpr {h_lo}")
        out.append(f"{indent}have key : 0 ≤ {poly_st} := by positivity")
        out.append(
            f"{indent}have hid : ({scale.numerator} : ℝ) * ({n0} * ({target}) - {S4} * (a ^ 4 + u ^ 4)) = {poly_st} := by"
        )
        out.append(f"{indent}  dsimp only [s, t]; ring")
        out.append(
            f"{indent}refine le_trans ?_ (mul_le_mul_of_nonneg_left ({max_lem}) (by norm_num))"
        )
        out.append(f"{indent}linarith")
    return out


# ============================================================================
# 1. TightSaturation emitter: Saturation{tag}.lean
# ============================================================================

def emit_saturation(
    out_dir: Path,
    spec: reg.T018Spec,
    mod_data: Dict,
    sat: Dict,
) -> Path:
    N = spec.N
    tag = spec.tag
    K = spec.cm_field
    is_k2 = K == "Kneg2"
    is_k7 = K == "Kneg7"
    is_k19 = K == "Kneg19"
    d_tw = sat["d_tw"]
    cm_eval = mod_data["cm_eval"]
    d_K, t_K = cm_eval["dK"], cm_eval["tK"]
    xK, yK = cm_eval["xK"], cm_eval["yK"]

    Emin = sat["Emin_ainvs"]
    ma1, ma2, ma3, ma4, ma6 = Emin
    tb2, tb4, tb6, tb8 = common.binv(Emin)
    disc_min = common.curve_invariants(Emin)["disc"]
    vc_u, vc_r, vc_s, vc_t = sat["vc"]
    G_min = sat["G_min"]
    twoG_min = sat["twoG_min"]
    lam_2G = sat["lam_2G"]
    T2 = sat["T2"]
    tors_ord = sat["tors_ord"]
    k_mult = sat["k_mult"]
    pow2 = sat["pow2"]
    has_t2 = sat["has_t2"]
    gal_is_neg = sat["gal_is_neg"]
    q_den = sat["q_den"]
    u_G = sat["u_G"]
    P_qt = sat["P_qt"]
    P_min = sat["P_min"]
    dup = sat["dup"]
    local_caps = sat["local_caps"]
    S_opt = sat["S_opt"]
    B_opt = sat["B_opt"]
    active_divs = sat["active_divs"]
    sieve_by_div = sat["sieve_by_div"]
    assert len(sat["odd_index_divs"]) == 0, f"{spec.label}: odd Heegner index {sat['odd_index_divs']}!"

    # Precompute small multiples m * G_min (m = 1..max_m) and m * G_min + T2 so we can match EVERY
    # genuine point in sieve_by_div and build the exact halving chain for P_min / Y_min!
    mult_pts: Dict[int, Tuple[Fraction, Fraction]] = {1: G_min, 2: twoG_min}
    mult_lams: Dict[int, Tuple[str, int, int, Fraction]] = {2: ("double", 1, 1, lam_2G)}
    max_needed_m = max(k_mult, 2)
    # Build up to max(max_needed_m, 12)
    lim_m = max(max_needed_m, 12)
    for m in range(3, lim_m + 1):
        if m % 2 == 0:
            half = m // 2
            pt, lam = common.ell_add_Q(Emin, mult_pts[half], mult_pts[half])
            mult_pts[m] = pt
            mult_lams[m] = ("double", half, half, lam)
        else:
            pt, lam = common.ell_add_Q(Emin, mult_pts[m - 1], G_min)
            mult_pts[m] = pt
            mult_lams[m] = ("add", m - 1, 1, lam)

    t2_pts: Dict[int, Tuple[Fraction, Fraction]] = {}
    t2_lams: Dict[int, Fraction] = {}
    if T2 is not None:
        for m in range(1, lim_m + 1):
            pt, lam = common.ell_add_Q(Emin, mult_pts[m], T2)
            t2_pts[m] = pt
            t2_lams[m] = lam

    # Match every genuine sieve survivor across all active_divs to (kind, m):
    # kind in {"T2", "mG", "mG_T2"}
    surv_ident: Dict[Tuple[int, int], Tuple[str, int]] = {}
    used_mG = {1, 2}
    used_mG_T2: set[int] = set()
    if k_mult > 1:
        used_mG.add(k_mult)
    if has_t2:
        used_mG_T2.add(k_mult)
    for d in active_divs:
        for X_v, xR, _ in sieve_by_div[d]["pts"]:
            if (d, X_v) in surv_ident:
                continue
            if T2 is not None and xR == T2[0]:
                surv_ident[(d, X_v)] = ("T2", 0)
                continue
            found = None
            for m in range(1, lim_m + 1):
                if xR == mult_pts[m][0]:
                    found = ("mG", m)
                    used_mG.add(m)
                    break
                if T2 is not None and xR == t2_pts[m][0]:
                    found = ("mG_T2", m)
                    used_mG_T2.add(m)
                    break
            assert found is not None, (
                f"{spec.label}: unidentified sieve point d={d}, X={X_v}, x={xR} (increase lim_m or check rank!)"
            )
            surv_ident[(d, X_v)] = found

    # Check gal_is_neg direct point Y_min (such that quadTwistEquiv(yK) = bcRat(equivEmin Y_min) and 2*Y_min = P_min)
    a1, a2, a3, a4, a6 = spec.work_ainvs
    xKc = (xK[0] + t_K * xK[1], -xK[1])
    yKc = (yK[0] + t_K * yK[1], -yK[1])
    sqrt_K = (Fraction(0), Fraction(1)) if is_k2 else (Fraction(-1), Fraction(2))
    qx1 = (4 * d_tw * xK[0], 4 * d_tw * xK[1])
    inner1 = (2 * yK[0] + a1 * xK[0] + a3, 2 * yK[1] + a1 * xK[1])
    qy1 = common.quad_mul((4 * d_tw * sqrt_K[0], 4 * d_tw * sqrt_K[1]), inner1, d_K, t_K)
    qx2 = (4 * d_tw * xKc[0], 4 * d_tw * xKc[1])
    inner2 = (2 * yKc[0] + a1 * xKc[0] + a3, 2 * yKc[1] + a1 * xKc[1])
    qy2 = common.quad_mul((4 * d_tw * sqrt_K[0], 4 * d_tw * sqrt_K[1]), inner2, d_K, t_K)

    gal_y_target: Optional[Tuple[str, int, int]] = None  # (kind, m, sign in {1, -1})
    if gal_is_neg:
        assert qx1[1] == 0 and qy1[1] == 0
        Y_qt = (qx1[0], qy1[0])
        Y_min_x = (Y_qt[0] - vc_r) / (vc_u ** 2)
        Y_min_y = (Y_qt[1] - vc_s * (vc_u ** 2) * Y_min_x - vc_t) / (vc_u ** 3)
        Y_min = (Y_min_x, Y_min_y)
        Y_min_neg = (Y_min_x, -Y_min_y - ma1 * Y_min_x - ma3)
        m_half = k_mult // 2
        assert k_mult >= 2 and k_mult % 2 == 0
        if Y_min == mult_pts[m_half]:
            gal_y_target = ("mG", m_half, 1)
            used_mG.add(m_half)
        elif Y_min_neg == mult_pts[m_half]:
            gal_y_target = ("mG", m_half, -1)
            used_mG.add(m_half)
        elif T2 is not None and Y_min == t2_pts[m_half]:
            gal_y_target = ("mG_T2", m_half, 1)
            used_mG.add(m_half)
            used_mG_T2.add(m_half)
        elif T2 is not None and Y_min_neg == t2_pts[m_half]:
            gal_y_target = ("mG_T2", m_half, -1)
            used_mG.add(m_half)
            used_mG_T2.add(m_half)
        else:
            raise AssertionError(f"{spec.label}: gal_is_neg Y_min={Y_min} does not match ±({m_half}G [+ T2])!")

    # Close dependency set of used_mG under doubling/addition chain
    def _add_deps(m: int) -> None:
        if m <= 2:
            return
        used_mG.add(m)
        kind, a, b, _ = mult_lams[m]
        _add_deps(a)
        _add_deps(b)

    for m in list(used_mG) + list(used_mG_T2):
        _add_deps(m)
    ordered_mG = sorted(m for m in used_mG if m >= 2)
    ordered_mG_T2 = sorted(used_mG_T2)

    def _mG_expr(m: int) -> str:
        return f"G{tag}_min" if m == 1 else f"({m} • G{tag}_min)"

    def _mG_ns(m: int) -> str:
        return f"nonsingular_G{tag}" if m == 1 else f"nonsingular_m{m}_G{tag}"

    def _mG_thm(m: int) -> str:
        return f"m{m}_nsmul_G{tag}_min"

    # P_min symbolic expression
    if has_t2 == 0:
        Pmin_expr = _mG_expr(k_mult)
    else:
        Pmin_expr = f"({_mG_expr(k_mult)} + T2_{tag})"

    # Pick torsion primes on Emin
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

    # Imports
    lines = [
        HEADER,
        f"import TauTrack.Level{N}.BasePoint{tag}",
        "import TauTrack.PrimeLevel.TightSaturation",
        "import TauTrack.HeegnerBridge.BaseOne.QuadTwist",
        "import TauTrack.Index11.HeightBoundFields",
        "import TauTrack.Index11.IntegralDescent",
        "import TauTrack.Index11.IntegralPoints",
        "import TauTrack.Index11.MinusPartFields",
        "import TauTrack.Index11.Saturation",
    ]
    if is_k19:
        lines.append("import TauTrack.PrimeLevel.Kneg19")
    if tors_ord == 1:
        lines.append("import TauTrack.S51.RankLower")
    else:
        lines.append("import TauTrack.GenusOneBSD.PrimeLevelInvariants")

    fact_inst = (
        "TauTrack.Index11.fact_neg2"
        if is_k2
        else ("TauTrack.Index11.fact_neg7" if is_k7 else "TauTrack.PrimeLevel.fact_neg19")
    )

    lines.extend([
        "",
        "/-!",
        f"# Kolyvagin non-divisibility `(h5)` for `{spec.label}` over `{K}` at every odd prime",
        "",
        f"Establishes `yK{tag}_not_mem_nsmul : ∀ {{p : ℕ}}, p.Prime → p ≠ 2 → ∀ Q, p • Q ≠ yK{tag}`",
        f"using `TightSaturation.ScaledDupBounds` (`S = {S_opt}`, `ε = {dup['eps']}`, `B = {B_opt}`)",
        f"on minimal quadratic twist `Emin{tag} = {list(Emin)}` (`Δ = {disc_min}`).",
        "-/",
        "",
        "open WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra",
        "open TauTrack.Kolyvagin TauTrack.Index11 TauTrack.HeegnerBridge.BaseOne",
        "open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom TauTrack.PrimeLevel",
    ])
    if tors_ord == 2:
        lines.append("open TauTrack.GenusOneBSD")
    lines.extend([
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"attribute [local instance] {fact_inst}",
        "",
    ])

    # Local prime Fact instances for torsion
    if tors_choice[0] in ("bot", "dvd2_pair"):
        (p1, _), (p2, _) = tors_choice[1]
        lines.append(f"private theorem fact_p1_{tag} : Fact (Nat.Prime {p1}) := ⟨by norm_num⟩")
        lines.append(f"private theorem fact_p2_{tag} : Fact (Nat.Prime {p2}) := ⟨by norm_num⟩")
        lines.append(f"attribute [local instance] fact_p1_{tag} fact_p2_{tag}")
    else:
        p1, _ = tors_choice[1]
        lines.append(f"private theorem fact_p1_{tag} : Fact (Nat.Prime {p1}) := ⟨by norm_num⟩")
        lines.append(f"attribute [local instance] fact_p1_{tag}")

    # 1. Minimal model Emin{tag}
    vc_u_str = "1" if vc_u == 1 else f"Units.mk0 {_fmt_rat_bare(vc_u)} (by norm_num)"
    lines.extend([
        "",
        f"/-! ## 1. Minimal twist model `Emin{tag}` -/",
        "",
        f"abbrev Emin{tag} : WeierstrassCurve ℤ := ⟨{ma1}, {ma2}, {ma3}, {ma4}, {ma6}⟩",
        "",
        f"theorem Δ_Emin{tag} : Emin{tag}.Δ = {disc_min} := by",
        "  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,",
        "    WeierstrassCurve.b₆, WeierstrassCurve.b₈]",
        "  norm_num",
        "",
        f"instance isElliptic_Emin{tag} : (Emin{tag}⁄ℚ).IsElliptic := by",
        "  rw [isElliptic_iff]",
        f"  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_Emin{tag}]",
        "  exact IsUnit.mk0 _ (by norm_num)",
        "",
        f"theorem changeEmin{tag}_smul :",
        f"    (⟨{vc_u_str}, {_fmt_rat_bare(vc_r)}, {_fmt_rat_bare(vc_s)}, {_fmt_rat_bare(vc_t)}⟩ : VariableChange ℚ) •",
        f"        ((quadTwist curve{tag} ({d_tw}))⁄ℚ) = (Emin{tag}⁄ℚ) := by",
        "  ext <;>",
        "    simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,",
        "      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.b₂,",
        "      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;>",
        "    norm_num",
        "",
        f"noncomputable def equivEmin{tag} :",
        f"    (Emin{tag}⁄ℚ).toAffine.Point ≃+ ((quadTwist curve{tag} ({d_tw}))⁄ℚ).toAffine.Point :=",
        f"  modelEquiv _ changeEmin{tag}_smul",
        "",
        f"/-! ## 2. Generator `G{tag}_min`, multiples, and torsion -/",
        "",
        f"theorem nonsingular_G{tag} : (Emin{tag}⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(G_min[0])} {_fmt_rat_Q(G_min[1])} := by",
        "  rw [nonsingular_iff, equation_iff]",
        "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
        "  norm_num",
        "",
        f"def G{tag}_min : (Emin{tag}⁄ℚ).toAffine.Point := .some {_fmt_rat_Q(G_min[0])} {_fmt_rat_Q(G_min[1])} nonsingular_G{tag}",
    ])

    for m in ordered_mG:
        pt_m = mult_pts[m]
        kind, a, b, lam = mult_lams[m]
        lines.extend([
            "",
            f"theorem {_mG_ns(m)} :",
            f"    (Emin{tag}⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(pt_m[0])} {_fmt_rat_Q(pt_m[1])} := by",
            "  rw [nonsingular_iff, equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
            "  norm_num",
            "",
            f"theorem {_mG_thm(m)} :",
            f"    {m} • G{tag}_min = .some {_fmt_rat_Q(pt_m[0])} {_fmt_rat_Q(pt_m[1])} {_mG_ns(m)} := by",
        ])
        if kind == "double":
            if a == 1:
                lines.append(
                    f"  refine two_nsmul_some nonsingular_G{tag} {_mG_ns(m)} (ℓ := {_fmt_rat_bare(lam)}) ?_ ?_ ?_ ?_"
                )
            else:
                lines.append(f"  rw [show ({m} : ℕ) • G{tag}_min = 2 • ({a} • G{tag}_min) by rw [smul_smul]; rfl, {_mG_thm(a)}]")
                lines.append(
                    f"  refine two_nsmul_some {_mG_ns(a)} {_mG_ns(m)} (ℓ := {_fmt_rat_bare(lam)}) ?_ ?_ ?_ ?_"
                )
            lines.extend([
                "  all_goals",
                "    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,",
                "      Affine.negAddY, map_a₁, map_a₂, map_a₃, map_a₄]",
                "    norm_num",
            ])
        else:
            lines.append(
                f"  rw [show ({m} : ℕ) • G{tag}_min = ({a} • G{tag}_min) + G{tag}_min by rw [succ_nsmul], {_mG_thm(a)}, G{tag}_min]"
            )
            lines.append(
                f"  refine some_add_some {_mG_ns(a)} nonsingular_G{tag} {_mG_ns(m)} (ℓ := {_fmt_rat_bare(lam)})"
            )
            lines.append("    (by norm_num) (by norm_num) ?_ ?_")
            lines.extend([
                "  all_goals",
                "    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,",
                "      Affine.negAddY, map_a₁, map_a₂, map_a₃]",
                "    norm_num",
            ])

    if tors_ord == 2:
        assert T2 is not None
        lines.extend([
            "",
            f"theorem nonsingular_T2_{tag} : (Emin{tag}⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(T2[0])} {_fmt_rat_Q(T2[1])} := by",
            "  rw [nonsingular_iff, equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
            "  norm_num",
            "",
            f"def T2_{tag} : (Emin{tag}⁄ℚ).toAffine.Point := .some {_fmt_rat_Q(T2[0])} {_fmt_rat_Q(T2[1])} nonsingular_T2_{tag}",
            "",
            f"theorem two_nsmul_T2_{tag} : 2 • T2_{tag} = 0 := by",
            f"  rw [two_nsmul, T2_{tag}, Point.add_self_of_Y_eq (by simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num)]",
        ])
        for m in ordered_mG_T2:
            pt_mt = t2_pts[m]
            lam_mt = t2_lams[m]
            rw_m = f"  rw [{_mG_thm(m)}]\n" if m > 1 else f"  rw [G{tag}_min]\n"
            lines.extend([
                "",
                f"theorem nonsingular_m{m}_G{tag}_add_T2 :",
                f"    (Emin{tag}⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(pt_mt[0])} {_fmt_rat_Q(pt_mt[1])} := by",
                "  rw [nonsingular_iff, equation_iff]",
                "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]",
                "  norm_num",
                "",
                f"theorem m{m}_G{tag}_add_T2 :",
                f"    {_mG_expr(m)} + T2_{tag} = .some {_fmt_rat_Q(pt_mt[0])} {_fmt_rat_Q(pt_mt[1])} nonsingular_m{m}_G{tag}_add_T2 := by",
                f"{rw_m}  rw [T2_{tag}]",
                f"  refine some_add_some {_mG_ns(m)} nonsingular_T2_{tag} nonsingular_m{m}_G{tag}_add_T2 (ℓ := {_fmt_rat_bare(lam_mt)})",
                "    (by norm_num) (by norm_num) ?_ ?_",
                "  all_goals",
                "    simp only [WeierstrassCurve.baseChange, Affine.negY, Affine.addX, Affine.addY,",
                "      Affine.negAddY, map_a₁, map_a₂, map_a₃]",
                "    norm_num",
            ])

    # equivEmin on Y_min (if gal_is_neg) or P_min (otherwise)
    if gal_is_neg:
        assert gal_y_target is not None
        yk_kind, yk_m, yk_sgn = gal_y_target
        y_base_expr = _mG_expr(yk_m) if yk_kind == "mG" else f"({_mG_expr(yk_m)} + T2_{tag})"
        y_expr = y_base_expr if yk_sgn == 1 else f"(-{y_base_expr})"
        y_qt_base_x, y_qt_base_y = qx1[0], (qy1[0] if yk_sgn == 1 else -qy1[0])
        rw_y = ""
        ns_y = _mG_ns(yk_m)
        if yk_kind == "mG" and yk_m > 1:
            rw_y = f"  rw [{_mG_thm(yk_m)}]\n"
        elif yk_kind == "mG_T2":
            rw_y = f"  rw [m{yk_m}_G{tag}_add_T2]\n"
            ns_y = f"nonsingular_m{yk_m}_G{tag}_add_T2"
        lines.extend([
            "",
            f"private theorem nonsingular_equivEmin{tag}_Y :",
            f"    ((quadTwist curve{tag} ({d_tw}))⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(y_qt_base_x)} {_fmt_rat_Q(y_qt_base_y)} := by",
            "  rw [nonsingular_iff, equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,",
            "    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]",
            "  norm_num",
            "",
            f"theorem equivEmin{tag}_Y :",
            f"    equivEmin{tag} {y_base_expr} = .some {_fmt_rat_Q(y_qt_base_x)} {_fmt_rat_Q(y_qt_base_y)} nonsingular_equivEmin{tag}_Y := by",
            f"{rw_y}  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin{tag}_smul {ns_y}",
            "  refine he.trans (some_eq_some ?_ ?_)",
            "  · dsimp; norm_num",
            "  · dsimp; norm_num",
        ])
    else:
        rw_pmin = ""
        ns_pmin = _mG_ns(k_mult)
        if has_t2 == 1:
            rw_pmin = f"  rw [m{k_mult}_G{tag}_add_T2]\n"
            ns_pmin = f"nonsingular_m{k_mult}_G{tag}_add_T2"
        elif k_mult > 1:
            rw_pmin = f"  rw [{_mG_thm(k_mult)}]\n"
        lines.extend([
            "",
            f"private theorem nonsingular_equivEmin{tag}_Pmin :",
            f"    ((quadTwist curve{tag} ({d_tw}))⁄ℚ).toAffine.Nonsingular {_fmt_rat_Q(P_qt[0])} {_fmt_rat_Q(P_qt[1])} := by",
            "  rw [nonsingular_iff, equation_iff]",
            "  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,",
            "    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]",
            "  norm_num",
            "",
            f"theorem equivEmin{tag}_Pmin :",
            f"    equivEmin{tag} {Pmin_expr} = .some {_fmt_rat_Q(P_qt[0])} {_fmt_rat_Q(P_qt[1])} nonsingular_equivEmin{tag}_Pmin := by",
            f"{rw_pmin}  obtain ⟨h', he⟩ := exists_modelEquiv_some _ changeEmin{tag}_smul {ns_pmin}",
            "  refine he.trans (some_eq_some ?_ ?_)",
            "  · dsimp; norm_num",
            "  · dsimp; norm_num",
        ])

    # 3. Minus part of yK
    lines.extend([
        "",
        f"/-! ## 3. Identification of the minus part of `yK{tag}` -/",
        "",
    ])
    if is_k2:
        gal_conj = "galConjKneg2"
        sqrt_sym = "(QuadraticAlgebra.omega : Kneg2)"
        sqrt_sq = f"omega_sq_neg2_int_{tag}"
        gal_sqrt = f"galConjKneg2_omega_{tag}"
        gal_ne = f"galConjKneg2_ne_one_{tag}"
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
    elif is_k7:
        gal_conj = "galConjKneg7"
        sqrt_sym = f"sqrtNeg7K{tag}"
        sqrt_sq = f"sqrtNeg7K{tag}_sq"
        gal_sqrt = f"galConjKneg7_sqrtNeg7K{tag}"
        gal_ne = f"galConjKneg7_ne_one_{tag}"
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
    else:
        gal_conj = "galConjKneg19"
        sqrt_sym = f"sqrtNeg19K{tag}"
        sqrt_sq = f"sqrtNeg19K{tag}_sq"
        gal_sqrt = f"galConjKneg19_sqrtNeg19K{tag}"
        gal_ne = f"galConjKneg19_ne_one_{tag}"
        lines.extend([
            f"private def {sqrt_sym} : Kneg19 := ⟨-1, 2⟩",
            "",
            f"private theorem {sqrt_sq} : {sqrt_sym} ^ 2 = ((-19 : ℤ) : Kneg19) := by",
            f"  ext <;> simp [{sqrt_sym}, pow_two] <;> norm_num",
            "",
            f"private theorem {gal_sqrt} : galConjKneg19 {sqrt_sym} = -{sqrt_sym} := by",
            f"  simp [QuadraticAlgebra.ext_iff, galConjKneg19, {sqrt_sym}]; norm_num",
            "",
            f"private theorem {gal_ne} : galConjKneg19 ≠ 1 := by",
            "  intro h",
            f"  have h1 : galConjKneg19 {sqrt_sym} = {sqrt_sym} := by rw [h]; rfl",
            f"  rw [{gal_sqrt}] at h1",
            f"  have him := congrArg QuadraticAlgebra.im h1; simp [{sqrt_sym}] at him; norm_num at him",
        ])

    if gal_is_neg:
        assert gal_y_target is not None
        yk_kind, yk_m, yk_sgn = gal_y_target
        y_base_expr = _mG_expr(yk_m) if yk_kind == "mG" else f"({_mG_expr(yk_m)} + T2_{tag})"
        target_pmin_stmt = f"({k_mult} • G{tag}_min)" if yk_sgn == 1 else f"(-({k_mult} • G{tag}_min))"
    else:
        target_pmin_stmt = Pmin_expr

    lines.extend([
        "",
        f"theorem quadTwistEquiv_yK{tag}_sub :",
        f"    quadTwistEquiv curve{tag} (D := {d_tw}) (by norm_num) {sqrt_sq}",
        f"        (yK{tag} - Affine.Point.map {gal_conj}.toAlgHom yK{tag}) =",
        f"      bcRat {K} ((quadTwist curve{tag} ({d_tw}))⁄ℚ) (equivEmin{tag} {target_pmin_stmt}) := by",
    ])
    if gal_is_neg:
        assert gal_y_target is not None
        yk_kind, yk_m, yk_sgn = gal_y_target
        y_base_expr = _mG_expr(yk_m) if yk_kind == "mG" else f"({_mG_expr(yk_m)} + T2_{tag})"
        y_signed_expr = y_base_expr if yk_sgn == 1 else f"(-{y_base_expr})"
        lines.extend([
            f"  have hx1 : 4 * (({d_tw} : ℤ) : {K}) * {_fmt_K(xK, K)} = ({_fmt_rat_bare(qx1[0])} : {K}) := by",
            "    rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]",
            f"  have hy1 : 4 * (({d_tw} : ℤ) : {K}) * {sqrt_sym} *",
            f"      (2 * {_fmt_K(yK, K)} + (curve{tag}.a₁ : {K}) * {_fmt_K(xK, K)} + (curve{tag}.a₃ : {K})) =",
            f"      ({_fmt_rat_bare(qy1[0])} : {K}) := by",
            f"    simp [QuadraticAlgebra.ext_iff{'' if is_k2 else f', {sqrt_sym}'}]; norm_num [QuadraticAlgebra.norm_def]",
            f"  have he1 : quadTwistEquiv curve{tag} (D := {d_tw}) (by norm_num) {sqrt_sq} yK{tag} =",
            f"      bcRat {K} ((quadTwist curve{tag} ({d_tw}))⁄ℚ) (equivEmin{tag} {y_signed_expr}) := by",
        ])
        if yk_sgn == 1:
            lines.extend([
                f"    rw [equivEmin{tag}_Y]",
                f"    obtain ⟨hbc, ebc⟩ := bcK_some (K := {K}) nonsingular_equivEmin{tag}_Y",
                f"    rw [ebc, yK{tag}]",
                f"    refine (quadTwistEquiv_some curve{tag} (D := {d_tw}) (by norm_num) {sqrt_sq}",
                f"      nonsingular_yK{tag}).trans (some_eq_some ?_ ?_)",
                "    · exact hx1.trans (by rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
                "    · exact hy1.trans (by rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
            ])
        else:
            lines.extend([
                f"    rw [map_neg, map_neg, equivEmin{tag}_Y]",
                f"    obtain ⟨hbc, ebc⟩ := bcK_some (K := {K}) nonsingular_equivEmin{tag}_Y",
                f"    rw [ebc, Affine.Point.neg_some, yK{tag}]",
                f"    refine (quadTwistEquiv_some curve{tag} (D := {d_tw}) (by norm_num) {sqrt_sq}",
                f"      nonsingular_yK{tag}).trans (some_eq_some ?_ ?_)",
                "    · exact hx1.trans (by rw [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
                "    · exact hy1.trans (by simp [Affine.negY, WeierstrassCurve.baseChange, quadTwist, QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def])",
            ])
        lines.extend([
            f"  have hxs : {gal_conj}.toAlgHom {_fmt_K(xK, K)} = {_fmt_K(xKc, K)} := by",
            "    ext",
            f"    · simp [{gal_conj}]" + ("" if is_k2 else "; norm_num [QuadraticAlgebra.norm_def]"),
            f"    · simp [{gal_conj}]; norm_num",
            f"  have hys : {gal_conj}.toAlgHom {_fmt_K(yK, K)} = {_fmt_K(yKc, K)} := by",
            "    ext",
            f"    · simp [{gal_conj}]" + ("" if is_k2 else "; norm_num [QuadraticAlgebra.norm_def]"),
            f"    · simp [{gal_conj}]; norm_num",
            f"  have hgal_neg : Affine.Point.map {gal_conj}.toAlgHom yK{tag} = -yK{tag} := by",
            f"    rw [yK{tag}, Affine.Point.map_some, Affine.Point.neg_some]",
            "    refine some_eq_some ?_ ?_",
            "    · exact hxs",
            f"    · simp only [Affine.negY, E{tag}Q, curve{tag}, WeierstrassCurve.baseChange,",
            "        map_a₁, map_a₃, hys]",
            "      simp [QuadraticAlgebra.ext_iff]; norm_num [QuadraticAlgebra.norm_def]",
            f"  have h2y : 2 • ({y_signed_expr}) = {target_pmin_stmt} := by",
        ])
        if yk_kind == "mG":
            if yk_sgn == 1:
                lines.append("    rw [smul_smul]" if yk_m > 1 else "    rfl")
            else:
                lines.append("    rw [smul_neg, smul_smul]" if yk_m > 1 else "    rw [smul_neg]")
        else:
            if yk_sgn == 1:
                lines.append(f"    rw [smul_add, two_nsmul_T2_{tag}, add_zero" + (", smul_smul]" if yk_m > 1 else "]"))
            else:
                lines.append(f"    rw [smul_neg, smul_add, two_nsmul_T2_{tag}, add_zero" + (", smul_smul]" if yk_m > 1 else "]"))
        lines.append("  rw [hgal_neg, sub_neg_eq_add, ← two_nsmul, map_nsmul, he1, ← map_nsmul, ← map_nsmul, h2y]")
    else:
        num_l = (-qy2[0] - qy1[0], -qy2[1] - qy1[1])
        den_l = (qx2[0] - qx1[0], qx2[1] - qx1[1])
        slope_K = common.quad_mul(num_l, common.quad_inv(den_l, d_K, t_K), d_K, t_K)
        lines.extend([
            f"  have hx1 : 4 * (({d_tw} : ℤ) : {K}) * {_fmt_K(xK, K)} = {_fmt_K(qx1, K)} := by",
            "    ext <;> (simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,",
            "      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)",
            f"  have hy1 : 4 * (({d_tw} : ℤ) : {K}) * {sqrt_sym} *",
            f"      (2 * {_fmt_K(yK, K)} + (curve{tag}.a₁ : {K}) * {_fmt_K(xK, K)} + (curve{tag}.a₃ : {K})) =",
            f"      {_fmt_K(qy1, K)} := by",
            f"    ext <;> simp{'' if is_k2 else f' [{sqrt_sym}]'} <;> norm_num",
            "  obtain ⟨h1, e1⟩ : ∃ h1,",
            f"      quadTwistEquiv curve{tag} (D := {d_tw}) (by norm_num) {sqrt_sq} yK{tag} =",
            f"        Point.some {_fmt_K(qx1, K)} {_fmt_K(qy1, K)} h1 :=",
            f"    ⟨_, (quadTwistEquiv_some curve{tag} (D := {d_tw}) (by norm_num) {sqrt_sq}",
            f"      nonsingular_yK{tag}).trans (some_eq_some hx1 hy1)⟩",
            f"  have hxs : {gal_conj}.toAlgHom {_fmt_K(xK, K)} = {_fmt_K(xKc, K)} := by",
            "    ext",
            f"    · simp [{gal_conj}]" + ("" if is_k2 else "; norm_num [QuadraticAlgebra.norm_def]"),
            f"    · simp [{gal_conj}]; norm_num",
            f"  have hys : {gal_conj}.toAlgHom {_fmt_K(yK, K)} = {_fmt_K(yKc, K)} := by",
            "    ext",
            f"    · simp [{gal_conj}]" + ("" if is_k2 else "; norm_num [QuadraticAlgebra.norm_def]"),
            f"    · simp [{gal_conj}]; norm_num",
            "  obtain ⟨hs, es⟩ : ∃ hs,",
            f"      Affine.Point.map {gal_conj}.toAlgHom yK{tag} =",
            f"        Point.some (W' := (E{tag}Q⁄{K}).toAffine) {_fmt_K(xKc, K)} {_fmt_K(yKc, K)} hs :=",
            f"    ⟨_, (Affine.Point.map_some _ nonsingular_yK{tag}).trans (some_eq_some hxs hys)⟩",
            f"  have hx2 : 4 * (({d_tw} : ℤ) : {K}) * {_fmt_K(xKc, K)} = {_fmt_K(qx2, K)} := by",
            "    ext <;> (simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,",
            "      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]; norm_num)",
            f"  have hy2 : 4 * (({d_tw} : ℤ) : {K}) * {sqrt_sym} *",
            f"      (2 * {_fmt_K(yKc, K)} + (curve{tag}.a₁ : {K}) * {_fmt_K(xKc, K)} + (curve{tag}.a₃ : {K})) =",
            f"      {_fmt_K(qy2, K)} := by",
            f"    ext <;> simp{'' if is_k2 else f' [{sqrt_sym}]'} <;> norm_num",
            "  obtain ⟨h2, e2⟩ : ∃ h2,",
            f"      quadTwistEquiv curve{tag} (D := {d_tw}) (by norm_num) {sqrt_sq}",
            f"          (Point.some {_fmt_K(xKc, K)} {_fmt_K(yKc, K)} hs) =",
            f"        Point.some {_fmt_K(qx2, K)} {_fmt_K(qy2, K)} h2 :=",
            f"    ⟨_, (quadTwistEquiv_some curve{tag} (D := {d_tw}) (by norm_num) {sqrt_sq} hs).trans",
            "      (some_eq_some hx2 hy2)⟩",
            "  obtain ⟨h3, e3⟩ : ∃ h3,",
            f"      bcRat {K} ((quadTwist curve{tag} ({d_tw}))⁄ℚ) (equivEmin{tag} {Pmin_expr}) =",
            f"        Point.some {_fmt_K((P_qt[0], Fraction(0)), K)} {_fmt_K((P_qt[1], Fraction(0)), K)} h3 := by",
            f"    rw [equivEmin{tag}_Pmin]",
            f"    obtain ⟨h3', e3'⟩ := bcK_some (K := {K}) nonsingular_equivEmin{tag}_Pmin",
            "    refine ⟨_, e3'.trans (some_eq_some ?_ ?_)⟩",
            "    · ext",
            "      · simp; norm_num [QuadraticAlgebra.norm_def]",
            "      · simp",
            "    · ext",
            "      · simp; norm_num [QuadraticAlgebra.norm_def]",
            "      · simp",
            "  rw [map_sub, e1, es, e2, e3]",
            f"  refine some_sub_some _ _ _ ?_ (ℓ := {_fmt_K(slope_K, K)}) ?_ ?_ ?_",
            "  · intro h",
            "    have him := congrArg QuadraticAlgebra.im h",
            "    simp at him; norm_num at him",
            "  · simp [QuadraticAlgebra.ext_iff, Affine.negY, WeierstrassCurve.baseChange];",
            "      norm_num [QuadraticAlgebra.norm_def]",
            "  · simp [QuadraticAlgebra.ext_iff, Affine.addX, WeierstrassCurve.baseChange,",
            "      WeierstrassCurve.b₂]; norm_num [QuadraticAlgebra.norm_def]",
            "  · simp [QuadraticAlgebra.ext_iff, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,",
            "      WeierstrassCurve.baseChange, WeierstrassCurve.b₂]; norm_num [QuadraticAlgebra.norm_def]",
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
        f"/-! ## 4. Infinite order of `G{tag}_min` -/",
        "",
        f"private theorem equation_Emin{tag}_zmod_iff (p : ℕ) (x y : ZMod p) :",
        f"    (Emin{tag}.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔",
        f"      {zmod_eq_xy} := by",
        "  rw [Affine.equation_iff]",
        f"  simp only [{', '.join(zmod_simp)}]",
        "  constructor <;> intro h <;> linear_combination h",
        "",
        f"private theorem card_point_Emin{tag}_zmod (p : ℕ) [Fact p.Prime]",
        f"    [(Emin{tag}.map (Int.castRingHom (ZMod p))).IsElliptic] :",
        f"    Nat.card (Emin{tag}.map (Int.castRingHom (ZMod p))).toAffine.Point =",
        f"      Fintype.card {{xy : ZMod p × ZMod p // {zmod_eq_pair}}} + 1 := by",
        "  rw [← pointCount_eq_card_point, pointCount_def,",
        "    Nat.card_congr (Equiv.subtypeEquivRight",
        f"      (q := fun xy : ZMod p × ZMod p ↦ {zmod_eq_pair})",
        f"      fun xy ↦ equation_Emin{tag}_zmod_iff p xy.1 xy.2),",
        "    Nat.card_eq_fintype_card]",
        "",
    ])

    def _emit_card_zmod(p: int, cnt: int, ptag: str) -> None:
        lines.extend([
            f"private theorem isElliptic_Emin{tag}_zmod_{ptag} : (Emin{tag}.map (Int.castRingHom (ZMod {p}))).IsElliptic := by",
            "  rw [isElliptic_iff]; decide +kernel",
            "",
            f"private theorem card_Emin{tag}_zmod_{ptag} :",
            f"    Nat.card (Emin{tag}.map (Int.castRingHom (ZMod {p}))).toAffine.Point = {cnt} := by",
            f"  have := isElliptic_Emin{tag}_zmod_{ptag}",
            f"  rw [card_point_Emin{tag}_zmod]; decide +kernel",
            "",
        ])

    if tors_choice[0] == "bot":
        (p1, c1), (p2, c2) = tors_choice[1]
        _emit_card_zmod(p1, c1, "p1")
        _emit_card_zmod(p2, c2, "p2")
        lines.extend([
            f"theorem torsion_Emin{tag}_eq_bot : AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point = ⊥ :=",
            f"  S51.torsion_eq_bot_of_coprime Emin{tag} (p := {p1}) (q := {p2})",
            f"    (by rw [Δ_Emin{tag}]; norm_num) (by rw [Δ_Emin{tag}]; norm_num)",
            f"    card_Emin{tag}_zmod_p1 card_Emin{tag}_zmod_p2 (by norm_num)",
            "",
            f"theorem not_isOfFinAddOrder_G{tag} : ¬ IsOfFinAddOrder G{tag}_min := by",
            "  intro hfin",
            f"  have hmem : G{tag}_min ∈ AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point :=",
            "    (AddCommGroup.mem_torsion _).mpr hfin",
            f"  rw [torsion_Emin{tag}_eq_bot, AddSubgroup.mem_bot] at hmem",
            "  exact Point.some_ne_zero _ hmem",
        ])
    elif tors_choice[0] == "dvd2_single":
        p1, c1 = tors_choice[1]
        _emit_card_zmod(p1, c1, "p1")
        lines.extend([
            f"theorem card_torsion_Emin{tag}_dvd_two :",
            f"    Nat.card (AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point) ∣ 2 := by",
            f"  rw [← card_Emin{tag}_zmod_p1]",
            f"  exact card_torsion_dvd_card_zmod Emin{tag} (q := {p1}) (by norm_num) (by norm_num)",
            f"    (by rw [Δ_Emin{tag}]; norm_num)",
            "",
            f"theorem not_isOfFinAddOrder_G{tag} : ¬ IsOfFinAddOrder G{tag}_min := by",
            "  intro hfin",
            f"  have hmem : G{tag}_min ∈ AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point :=",
            "    (AddCommGroup.mem_torsion _).mpr hfin",
            f"  have hcard := card_nsmul_eq_zero' (x := (⟨G{tag}_min, hmem⟩ : AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point))",
            f"  obtain ⟨k, hk⟩ := card_torsion_Emin{tag}_dvd_two",
            f"  have h2sub : 2 • (⟨G{tag}_min, hmem⟩ : AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point) = 0 := by",
            "    rw [hk, mul_nsmul, hcard, smul_zero]",
            f"  have h2 : 2 • G{tag}_min = 0 := congrArg Subtype.val h2sub",
            f"  rw [m2_nsmul_G{tag}_min] at h2",
            "  exact Point.some_ne_zero _ h2",
        ])
    elif tors_choice[0] == "dvd2_pair":
        (p1, c1), (p2, c2) = tors_choice[1]
        _emit_card_zmod(p1, c1, "p1")
        _emit_card_zmod(p2, c2, "p2")
        lines.extend([
            f"theorem card_torsion_Emin{tag}_dvd_two :",
            f"    Nat.card (AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point) ∣ 2 := by",
            f"  have h1 : Nat.card (AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point) ∣ {c1} := by",
            f"    rw [← card_Emin{tag}_zmod_p1]",
            f"    exact card_torsion_dvd_card_zmod Emin{tag} (q := {p1}) (by norm_num) (by norm_num)",
            f"      (by rw [Δ_Emin{tag}]; norm_num)",
            f"  have h2 : Nat.card (AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point) ∣ {c2} := by",
            f"    rw [← card_Emin{tag}_zmod_p2]",
            f"    exact card_torsion_dvd_card_zmod Emin{tag} (q := {p2}) (by norm_num) (by norm_num)",
            f"      (by rw [Δ_Emin{tag}]; norm_num)",
            "  simpa using Nat.dvd_gcd h1 h2",
            "",
            f"theorem not_isOfFinAddOrder_G{tag} : ¬ IsOfFinAddOrder G{tag}_min := by",
            "  intro hfin",
            f"  have hmem : G{tag}_min ∈ AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point :=",
            "    (AddCommGroup.mem_torsion _).mpr hfin",
            f"  have hcard := card_nsmul_eq_zero' (x := (⟨G{tag}_min, hmem⟩ : AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point))",
            f"  obtain ⟨k, hk⟩ := card_torsion_Emin{tag}_dvd_two",
            f"  have h2sub : 2 • (⟨G{tag}_min, hmem⟩ : AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point) = 0 := by",
            "    rw [hk, mul_nsmul, hcard, smul_zero]",
            f"  have h2 : 2 • G{tag}_min = 0 := congrArg Subtype.val h2sub",
            f"  rw [m2_nsmul_G{tag}_min] at h2",
            "  exact Point.some_ne_zero _ h2",
        ])
    else:
        p1, c1 = tors_choice[1]
        _emit_card_zmod(p1, c1, "p1")
        lines.extend([
            f"theorem card_torsion_Emin{tag}_dvd_four :",
            f"    Nat.card (AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point) ∣ 4 := by",
            f"  rw [← card_Emin{tag}_zmod_p1]",
            f"  exact card_torsion_dvd_card_zmod Emin{tag} (q := {p1}) (by norm_num) (by norm_num)",
            f"    (by rw [Δ_Emin{tag}]; norm_num)",
            "",
            f"theorem not_isOfFinAddOrder_G{tag} : ¬ IsOfFinAddOrder G{tag}_min := by",
            "  intro hfin",
            f"  have hmem : G{tag}_min ∈ AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point :=",
            "    (AddCommGroup.mem_torsion _).mpr hfin",
            f"  have hcard := card_nsmul_eq_zero' (x := (⟨G{tag}_min, hmem⟩ : AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point))",
            f"  obtain ⟨k, hk⟩ := card_torsion_Emin{tag}_dvd_four",
            f"  have h4sub : 4 • (⟨G{tag}_min, hmem⟩ : AddCommGroup.torsion (Emin{tag}⁄ℚ).toAffine.Point) = 0 := by",
            "    rw [hk, mul_nsmul, hcard, smul_zero]",
            f"  have h4 : 4 • G{tag}_min = 0 := congrArg Subtype.val h4sub",
            f"  have h4' : 4 • G{tag}_min = 2 • (2 • G{tag}_min) := by rw [smul_smul]; rfl",
            f"  rw [h4', m2_nsmul_G{tag}_min, two_nsmul] at h4",
            f"  have hy : {_fmt_rat_Q(twoG_min[1])} ≠ (Emin{tag}⁄ℚ).toAffine.negY {_fmt_rat_Q(twoG_min[0])} {_fmt_rat_Q(twoG_min[1])} := by",
            "    simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]; norm_num",
            "  rw [Point.add_self_of_Y_ne hy] at h4",
            "  exact Point.some_ne_zero _ h4",
        ])

    # 5. ScaledDupBounds (local liftRoots + S-scaled Bernstein!)
    S = S_opt
    S2, S3, S4, S5 = S * S, S ** 3, S ** 4, S ** 5
    F_poly = [1, 0, -tb4, -2 * tb6, -tb8]
    G_poly = [0, 4, tb2, 2 * tb4, tb6]
    FS_poly = [S4, 0, -S2 * tb4, -2 * S * tb6, -tb8]
    GS_poly = [0, 4 * S4, S3 * tb2, 2 * S2 * tb4, S * tb6]
    F_str = _poly_ab_hom4(F_poly, "a", "b")
    G_str = _poly_ab_hom4(G_poly, "a", "b")
    FS_au = _poly_ab_hom4(FS_poly, "a", "u")
    GS_au = _poly_ab_hom4(GS_poly, "a", "u")
    FS_aSb = _poly_ab_hom4(FS_poly, "a", f"({S} * b)")
    GS_aSb = _poly_ab_hom4(GS_poly, "a", f"({S} * b)")

    lines.extend([
        "",
        f"/-! ## 5. Explicit `S`-scaled duplication height bounds (`S = {S}`, `ε = {dup['eps']}`) -/",
        "",
        f"theorem dupNum_Emin{tag} (a b : ℤ) : dupNum Emin{tag} a b = {F_str} := by",
        "  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]",
        "  ring",
        "",
        f"theorem dupDen_Emin{tag} (a b : ℤ) : dupDen Emin{tag} a b = {G_str} := by",
        "  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]",
        "  ring",
        "",
    ])

    peel_primes = [(pf, vf, cap_e) for (pf, vf, cap_e) in local_caps if cap_e < vf]
    for pf, vf, cap_e in peel_primes:
        lines.extend([
            "set_option maxRecDepth 200000 in",
            f"private theorem liftRoots_Emin{tag}_{pf} :",
            f"    liftRoots Emin{tag}.b₂ Emin{tag}.b₄ Emin{tag}.b₆ Emin{tag}.b₈ {pf} {cap_e + 1} = [] := by",
            "  decide +kernel",
            "",
        ])

    lines.extend([
        f"private theorem le_max_Emin{tag}_nonneg (a u : ℝ) (hu : 0 ≤ u) :",
        f"    ({S4} : ℝ) * (a ^ 4 + u ^ 4) ≤ {dup['n0']} * max |{FS_au}| |{GS_au}| := by",
    ])
    pieces = dup["pieces"]
    indent = "  "
    for idx_p, (kind, p, q, tag_fg, cc) in enumerate(pieces):
        h_lo_nm = f"h{idx_p - 1}" if idx_p > 0 else None
        h_hi_nm = f"h{idx_p}" if idx_p < len(pieces) - 1 else None
        if idx_p < len(pieces) - 1:
            lines.append(f"{indent}rcases le_total a ({_fmt_rat_bare(q)} * u) with h{idx_p} | h{idx_p}")
            body = _emit_scaled_bernstein_piece(
                kind, p, q, tag_fg, cc, S4, dup["n0"], FS_au, GS_au, indent + "  ", h_lo_nm, h_hi_nm
            )
            lines.append(f"{indent}· {body[0].lstrip()}")
            lines.extend(body[1:])
            lines.append(f"{indent}·")
            indent += "  "
        else:
            body = _emit_scaled_bernstein_piece(
                kind, p, q, tag_fg, cc, S4, dup["n0"], FS_au, GS_au, indent, h_lo_nm, h_hi_nm
            )
            lines.extend(body)

    lines.extend([
        "",
        f"theorem scaledDupBounds_Emin{tag} : ScaledDupBounds Emin{tag} {S} {dup['eps']} {dup['n0']} {dup['K']} where",
        "  S_pos := by norm_num",
        "  ε_pos := by norm_num",
        "  gcd_dvd a b hab := by",
        f"    have hg0 : Int.gcd (dupNum Emin{tag} a b) (dupDen Emin{tag} a b) ∣ {dup['eps_res']} := by",
        "      refine gcd_dvd_of_identities hab",
        f"        ⟨{_poly_ab_hom3(dup['A1'])},",
        f"         {_poly_ab_hom3(dup['B1'])}, ?_⟩",
        f"        ⟨{_poly_ab_hom3(dup['A2'])},",
        f"         {_poly_ab_hom3(dup['B2'])}, ?_⟩",
        f"      · rw [dupNum_Emin{tag}, dupDen_Emin{tag}]; push_cast; ring",
        f"      · rw [dupNum_Emin{tag}, dupDen_Emin{tag}]; push_cast; ring",
    ])
    cur_eps = dup["eps_res"]
    cur_h = "hg0"
    for idx_peel, (pf, vf, cap_e) in enumerate(peel_primes, start=1):
        e_peel = vf - cap_e
        next_eps = cur_eps // (pf ** e_peel)
        assert cur_eps == next_eps * (pf ** e_peel)
        lines.extend([
            f"    have hnot_{pf} := not_pow_dvd_gcd_of_liftRoots_nil Emin{tag} (p := {pf}) (k := {cap_e + 1})",
            f"      (by norm_num) (by norm_num) liftRoots_Emin{tag}_{pf} hab",
            f"    have hg{idx_peel} : Int.gcd (dupNum Emin{tag} a b) (dupDen Emin{tag} a b) ∣ {next_eps} :=",
            f"      dvd_of_dvd_mul_pow_of_not_dvd (p := {pf}) (e := {e_peel}) (k := {cap_e})",
            f"        (by norm_num) (by norm_num) (by norm_num) (by rwa [show ({next_eps} : ℕ) * {pf} ^ {e_peel} = {cur_eps} by norm_num]) hnot_{pf}",
        ])
        cur_eps = next_eps
        cur_h = f"hg{idx_peel}"
    assert cur_eps == dup["eps"]
    lines.extend([
        f"    exact {cur_h}",
        "  le_max a b hb := by",
        f"    have hR := le_max_Emin{tag}_nonneg (a : ℝ) (({S} : ℝ) * (b : ℝ)) (by positivity)",
        f"    have hF : ({FS_aSb.replace('a', '(a : ℝ)').replace('b', '(b : ℝ)')}) =",
        f"        ({S4} : ℝ) * ((dupNum Emin{tag} a b : ℤ) : ℝ) := by",
        f"      rw [dupNum_Emin{tag}]; push_cast; ring",
        f"    have hG : ({GS_aSb.replace('a', '(a : ℝ)').replace('b', '(b : ℝ)')}) =",
        f"        ({S4} : ℝ) * (({S} : ℝ) * ((dupDen Emin{tag} a b : ℤ) : ℝ)) := by",
        f"      rw [dupDen_Emin{tag}]; push_cast; ring",
        "    rw [hF, hG, abs_mul, abs_mul, abs_mul,",
        f"      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ {S4}),",
        f"      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ {S}),",
        f"      ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ {S4})] at hR",
        f"    have hZ : ((a ^ 4 + (({S} : ℤ) * b) ^ 4 : ℤ) : ℝ) ≤",
        f"        ((({dup['n0']} : ℤ) * max |dupNum Emin{tag} a b| (({S} : ℤ) * |dupDen Emin{tag} a b|) : ℤ) : ℝ) := by",
        "      push_cast; nlinarith",
        "    exact_mod_cast hZ",
        "  max_le a b := by",
        "    push_cast",
        f"    set u : ℤ := ({S} : ℤ) * b",
        f"    have hu : |u| = ({S} : ℤ) * |b| := by",
        f"      rw [show u = ({S} : ℤ) * b from rfl, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ {S})]",
        "    have h40 := abs_le.mp (abs_pow_mul_pow_le a u 4 0)",
        "    have h31 := abs_le.mp (abs_pow_mul_pow_le a u 3 1)",
        "    have h22 := abs_le.mp (abs_pow_mul_pow_le a u 2 2)",
        "    have h13 := abs_le.mp (abs_pow_mul_pow_le a u 1 3)",
        "    have h04 := abs_le.mp (abs_pow_mul_pow_le a u 0 4)",
        "    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd, hu] at h40 h31 h22 h13 h04",
        f"    have hF : ({S4} : ℤ) * dupNum Emin{tag} a b = {FS_au} := by",
        f"      rw [dupNum_Emin{tag}]; dsimp only [u]; ring",
        f"    have hG : ({S5} : ℤ) * dupDen Emin{tag} a b = {GS_au} := by",
        f"      rw [dupDen_Emin{tag}]; dsimp only [u]; ring",
        f"    have hF_bd : -({S4 * dup['K']} * max |a| (({S} : ℤ) * |b|) ^ 4) ≤ ({S4} : ℤ) * dupNum Emin{tag} a b ∧",
        f"        ({S4} : ℤ) * dupNum Emin{tag} a b ≤ {S4 * dup['K']} * max |a| (({S} : ℤ) * |b|) ^ 4 := ⟨by linarith, by linarith⟩",
        f"    have hG_bd : -({S4 * dup['K']} * max |a| (({S} : ℤ) * |b|) ^ 4) ≤ ({S5} : ℤ) * dupDen Emin{tag} a b ∧",
        f"        ({S5} : ℤ) * dupDen Emin{tag} a b ≤ {S4 * dup['K']} * max |a| (({S} : ℤ) * |b|) ^ 4 := ⟨by linarith, by linarith⟩",
        "    refine max_le (abs_le.mpr ⟨by linarith, by linarith⟩) ?_",
        f"    have hS_abs : |({S} : ℤ) * dupDen Emin{tag} a b| = ({S} : ℤ) * |dupDen Emin{tag} a b| := by",
        f"      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ {S})]",
        "    rw [← hS_abs, abs_le]",
        "    constructor <;> linarith",
        "",
        f"/-! ## 6. Completed-square `sieveB` on `|X| ≤ {B_opt}` for active divisors `d ∈ {active_divs}` -/",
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

    for d in active_divs:
        sd = sieve_by_div[d]
        cb2 = (d ** 2) * tb2
        cb4 = (d ** 4) * tb4
        cb6 = (d ** 6) * tb6
        neg_lo = sd["neg_lo"]
        d3, d2, d1, d0 = sd["neg_d"]
        surv_all = sd["surv_all"]
        surv_str = "[" + ", ".join(str(x) for x in surv_all) + "]"
        blks = _make_blocks(neg_lo, B_opt)
        for bi, (blo, bln) in enumerate(blks):
            lines.append(
                f"private theorem sieveB_Emin{tag}_d{d}_{bi} : sieveB ({cb2}) ({cb4}) ({cb6}) {surv_str} ({blo}) {bln} = true := by decide +kernel"
            )
        x0 = neg_lo - 1
        lines.extend([
            "",
            f"private theorem cubicB_Emin{tag}_d{d}_neg {{x : ℤ}} (hx : x < {neg_lo}) : cubicB ({cb2}) ({cb4}) ({cb6}) x < 0 := by",
            f"  obtain ⟨u, rfl⟩ : ∃ u, x = {x0} - u := ⟨{x0} - x, by ring⟩",
            "  have hu : 0 ≤ u := by linarith",
            "  have h2 : 0 ≤ u ^ 2 := by positivity",
            "  have h3 : 0 ≤ u ^ 3 := by positivity",
            f"  have : cubicB ({cb2}) ({cb4}) ({cb6}) ({x0} - u) = -({d3} * u ^ 3 + {d2} * u ^ 2 + {d1} * u + {d0}) := by",
            "    rw [cubicB]; ring",
            "  rw [this]; linarith",
            "",
            f"theorem mem_of_isSquare_Emin{tag}_d{d} {{X : ℤ}} (hsq : IsSquare (cubicB ({cb2}) ({cb4}) ({cb6}) X))",
            f"    (hB : X.natAbs ≤ {B_opt}) : X ∈ ({surv_str} : List ℤ) := by",
            f"  have hhi : X ≤ {B_opt} := by omega",
            f"  have hlo : {neg_lo} ≤ X := by",
            "    by_contra hlt",
            f"    exact absurd hsq.nonneg (not_le.mpr (cubicB_Emin{tag}_d{d}_neg (not_le.mp hlt)))",
            f"  have H : ∀ {{lo : ℤ}} {{n : ℕ}}, sieveB ({cb2}) ({cb4}) ({cb6}) {surv_str} lo n = true →",
            f"      lo ≤ X → X < lo + n → X ∈ ({surv_str} : List ℤ) :=",
            "    fun hb h1 h2 ↦ sieveB_sound hb X h1 h2 hsq",
        ])
        for bi, (blo, bln) in enumerate(blks):
            if bi < len(blks) - 1:
                nxt = blo + bln
                lines.append(f"  rcases lt_or_ge X ({nxt}) with hb{bi} | hb{bi}")
                lines.append(f"  · exact H sieveB_Emin{tag}_d{d}_{bi} (by omega) (by omega)")
            else:
                lines.append(f"  exact H sieveB_Emin{tag}_d{d}_{bi} (by omega) (by omega)")
        lines.append("")

    # 7. Non-divisibility of G_min and yK
    H2G = max(abs(twoG_min[0].numerator), S * twoG_min[0].denominator)
    lines.extend([
        f"/-! ## 7. Non-divisibility of `G{tag}_min` and `yK{tag}` -/",
        "",
        f"private theorem scaledPtHeight_two_G{tag} : scaledPtHeight {S} (2 • G{tag}_min) = {H2G} := by",
        f"  rw [m2_nsmul_G{tag}_min, scaledPtHeight]",
        f"  have hdiv := scaledRatHeight_intCast_div {S} ({twoG_min[0].numerator}) ({twoG_min[0].denominator}) (by norm_num)",
        "  norm_num at hdiv",
        f"  exact Eq.trans (congrArg (scaledRatHeight {S}) (by norm_num)) hdiv",
        "",
    ])

    d_max = math.isqrt(B_opt // S)
    adivs_str = "[" + ", ".join(str(d) for d in active_divs) + "]"
    lines.extend([
        f"private theorem active_divs_Emin{tag} : ∀ d ∈ List.range {d_max + 1}, 0 < d → d ∣ {q_den} → {S} * d ^ 2 ≤ {B_opt} → d ∈ ({adivs_str} : List ℕ) := by",
        "  decide",
        "",
        f"theorem nsmul_ne_G{tag} {{n : ℕ}} (hn : 3 ≤ n) (R : (Emin{tag}⁄ℚ).toAffine.Point) : n • R ≠ G{tag}_min := by",
        "  intro hR",
        f"  have hfin : ∀ k : ℤ, k ≠ 0 → k • G{tag}_min = 0 → False := fun k hk h0 ↦",
        f"    not_isOfFinAddOrder_G{tag} (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)",
        f"  have hptR_le : scaledPtHeight {S} R ≤ {B_opt} :=",
        f"    scaledDupBounds_Emin{tag}.le_of_nsmul_eq hn hR (by rw [scaledPtHeight_two_G{tag}]; norm_num)",
    ])
    if tors_ord == 2:
        lines.append(f"  have h2T : (2 : ℤ) • T2_{tag} = 0 := by rw [two_zsmul, ← two_nsmul, two_nsmul_T2_{tag}]")
    lines.extend([
        f"  have hG_eq : G{tag}_min = .some ((({u_G} : ℤ) : ℚ) / (({q_den} : ℚ) ^ 2)) {_fmt_rat_Q(G_min[1])} (by",
        f"      convert nonsingular_G{tag} using 1; norm_num) := by",
        f"    rw [G{tag}_min]; exact some_eq_some (by norm_num) rfl",
        "  have hR_eq : n • R = _ := hR.trans hG_eq",
        f"  obtain ⟨d, hd_dvd, hd_pos, hSd2, X, y, h, rfl, hcop, hXle, hsq⟩ :=",
        f"    exists_divisor_sq_of_nsmul_eq Emin{tag} (q := {q_den}) (by norm_num) _ R hR_eq hptR_le",
        f"  have hd_mem := active_divs_Emin{tag} d (List.mem_range.mpr (by nlinarith)) hd_pos hd_dvd hSd2",
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem",
    ])

    def _emit_surv_case_d(d: int, X_v: int, ind: str) -> List[str]:
        out: List[str] = []
        if math.gcd(abs(X_v), d) > 1:
            out.append(f"{ind}have hg1 := Int.isCoprime_iff_nat_coprime.mp hcop")
            out.append(f"{ind}norm_num at hg1")
            return out
        sd = sieve_by_div[d]
        non_sq_map = dict(sd["non_sq"])
        if X_v in non_sq_map:
            val = non_sq_map[X_v]
            if val < 0:
                out.append(f"{ind}exact absurd hsq'.nonneg (by rw [cubicB]; norm_num)")
            else:
                r_lo = math.isqrt(val)
                assert r_lo * r_lo < val < (r_lo + 1) * (r_lo + 1)
                out.append(f"{ind}obtain ⟨k, hk⟩ := hsq'")
                out.append(f"{ind}have hk2 : |k| ^ 2 = {val} := by rw [sq_abs, sq, ← hk, cubicB]; norm_num")
                out.append(f"{ind}rcases le_or_gt |k| {r_lo} with hle | hgt <;> nlinarith [abs_nonneg k]")
            return out
        kind, m = surv_ident[(d, X_v)]
        p_term = f"Point.some ((({X_v} : ℤ) : ℚ) / ((({d} : ℕ) : ℚ) ^ 2)) y h"
        if kind == "T2":
            out.append(
                f"{ind}have hx_eq : ({p_term}).xRep = T2_{tag}.xRep := by rw [T2_{tag}]; dsimp only [Point.xRep]; congr 1; norm_num"
            )
            out.append(f"{ind}rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e")
            out.append(f"{ind}· have h2G : (2 : ℤ) • G{tag}_min = 0 := by")
            out.append(f"{ind}    rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, h2T, zsmul_zero]")
            out.append(f"{ind}  exact hfin 2 (by norm_num) h2G")
            out.append(f"{ind}· have h2G : (2 : ℤ) • G{tag}_min = 0 := by")
            out.append(f"{ind}    rw [← hS', ← mul_zsmul, mul_comm, mul_zsmul, e, zsmul_neg, h2T, neg_zero, zsmul_zero]")
            out.append(f"{ind}  exact hfin 2 (by norm_num) h2G")
        elif kind == "mG":
            rw_t = f"G{tag}_min" if m == 1 else _mG_thm(m)
            out.append(
                f"{ind}have hx_eq : ({p_term}).xRep = ({_mG_expr(m)}).xRep := by rw [{rw_t}]; dsimp only [Point.xRep]; congr 1; norm_num"
            )
            out.append(f"{ind}rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e")
            out.append(f"{ind}· rw [e] at hS'")
            if m == 1:
                out.append(f"{ind}  exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hS', add_neg_cancel])")
            else:
                out.append(f"{ind}  have hnm : ((n : ℤ) * {m}) • G{tag}_min = G{tag}_min := by rw [mul_zsmul, ← natCast_zsmul]; exact hS'")
                out.append(f"{ind}  exact hfin ((n : ℤ) * {m} - 1) (by omega) (by rw [sub_zsmul, one_zsmul, hnm, add_neg_cancel])")
            out.append(f"{ind}· rw [e, zsmul_neg] at hS'")
            if m == 1:
                out.append(f"{ind}  exact hfin ((n : ℤ) + 1) (by omega) (by rw [add_zsmul, one_zsmul, neg_eq_iff_eq_neg.mp hS', neg_add_cancel])")
            else:
                out.append(f"{ind}  have hnm : ((n : ℤ) * {m}) • G{tag}_min = -G{tag}_min := by rw [mul_zsmul, ← natCast_zsmul]; exact neg_eq_iff_eq_neg.mp hS'")
                out.append(f"{ind}  exact hfin ((n : ℤ) * {m} + 1) (by omega) (by rw [add_zsmul, one_zsmul, hnm, neg_add_cancel])")
        else:
            # kind == "mG_T2"
            out.append(
                f"{ind}have hx_eq : ({p_term}).xRep = ({_mG_expr(m)} + T2_{tag}).xRep := by rw [m{m}_G{tag}_add_T2]; dsimp only [Point.xRep]; congr 1; norm_num"
            )
            out.append(
                f"{ind}have h2add : (2 : ℤ) • ({_mG_expr(m)} + T2_{tag}) = ({2 * m} : ℤ) • G{tag}_min := by"
            )
            if m == 1:
                out.append(f"{ind}  rw [zsmul_add, h2T, add_zero]")
            else:
                out.append(f"{ind}  rw [zsmul_add, h2T, add_zero, ← natCast_zsmul, ← mul_zsmul]; rfl")
            out.append(f"{ind}rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hx_eq with e | e")
            out.append(f"{ind}· rw [e] at hS'")
            out.append(f"{ind}  have h2eq : ({2 * m} * (n : ℤ)) • G{tag}_min = (2 : ℤ) • G{tag}_min := by")
            out.append(f"{ind}    calc ({2 * m} * (n : ℤ)) • G{tag}_min = (n : ℤ) • (({2 * m} : ℤ) • G{tag}_min) := by rw [mul_comm, mul_zsmul]")
            out.append(f"{ind}      _ = (n : ℤ) • ((2 : ℤ) • ({_mG_expr(m)} + T2_{tag})) := by rw [h2add]")
            out.append(f"{ind}      _ = (2 : ℤ) • ((n : ℤ) • ({_mG_expr(m)} + T2_{tag})) := by rw [← mul_zsmul, mul_comm, mul_zsmul]")
            out.append(f"{ind}      _ = (2 : ℤ) • G{tag}_min := by rw [hS']")
            out.append(f"{ind}  exact hfin ({2 * m} * (n : ℤ) - 2) (by omega) (by rw [sub_zsmul, h2eq, add_neg_cancel])")
            out.append(f"{ind}· rw [e, zsmul_neg] at hS'")
            out.append(f"{ind}  have h2eq : ({2 * m} * (n : ℤ)) • G{tag}_min = -((2 : ℤ) • G{tag}_min) := by")
            out.append(f"{ind}    calc ({2 * m} * (n : ℤ)) • G{tag}_min = (n : ℤ) • (({2 * m} : ℤ) • G{tag}_min) := by rw [mul_comm, mul_zsmul]")
            out.append(f"{ind}      _ = (n : ℤ) • ((2 : ℤ) • ({_mG_expr(m)} + T2_{tag})) := by rw [h2add]")
            out.append(f"{ind}      _ = (2 : ℤ) • ((n : ℤ) • ({_mG_expr(m)} + T2_{tag})) := by rw [← mul_zsmul, mul_comm, mul_zsmul]")
            out.append(f"{ind}      _ = (2 : ℤ) • (-G{tag}_min) := by rw [neg_eq_iff_eq_neg.mp hS']")
            out.append(f"{ind}      _ = -((2 : ℤ) • G{tag}_min) := zsmul_neg _ _")
            out.append(f"{ind}  exact hfin ({2 * m} * (n : ℤ) + 2) (by omega) (by rw [add_zsmul, h2eq, neg_add_cancel])")
        return out

    def _emit_div_branch(d: int, ind: str) -> List[str]:
        out: List[str] = []
        sd = sieve_by_div[d]
        cb2 = (d ** 2) * tb2
        cb4 = (d ** 4) * tb4
        cb6 = (d ** 6) * tb6
        out.append(f"{ind}have hsq' : IsSquare (cubicB ({cb2}) ({cb4}) ({cb6}) X) := by")
        out.append(f"{ind}  convert hsq using 2 <;> simp [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]")
        out.append(f"{ind}have hmem := mem_of_isSquare_Emin{tag}_d{d} hsq' hXle")
        out.append(f"{ind}simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem")
        out.append(f"{ind}have hS' : (n : ℤ) • Point.some ((X : ℚ) / ((({d} : ℕ) : ℚ) ^ 2)) y h = G{tag}_min := by rw [natCast_zsmul, hR]")
        surv_all = sd["surv_all"]
        if len(surv_all) == 0:
            out.append(f"{ind}exact hmem.elim")
        elif len(surv_all) == 1:
            out.append(f"{ind}subst hmem")
            out.extend(_emit_surv_case_d(d, surv_all[0], ind))
        else:
            pat = " | ".join(["rfl"] * len(surv_all))
            out.append(f"{ind}rcases hmem with {pat}")
            for xv in surv_all:
                body = _emit_surv_case_d(d, xv, ind + "  ")
                out.append(f"{ind}· {body[0].lstrip()}")
                out.extend(body[1:])
        return out

    if len(active_divs) == 1:
        lines.append("  subst hd_mem")
        lines.extend(_emit_div_branch(active_divs[0], "  "))
    else:
        pat_d = " | ".join(["rfl"] * len(active_divs))
        lines.append(f"  rcases hd_mem with {pat_d}")
        for d in active_divs:
            body_d = _emit_div_branch(d, "    ")
            lines.append(f"  · {body_d[0].lstrip()}")
            lines.extend(body_d[1:])

    # Final yK_not_mem_nsmul
    lines.extend([
        "",
        f"/-- **Kolyvagin `(h5)` for `{spec.label}` over `{K}` at every odd prime `p`**. -/",
        f"theorem yK{tag}_not_mem_nsmul {{p : ℕ}} (hp : p.Prime) (hp2 : p ≠ 2)",
        f"    (Q : (E{tag}Q⁄{K}).toAffine.Point) : p • Q ≠ yK{tag} := by",
        "  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)",
        f"  have h0 : ∀ S : (Emin{tag}⁄ℚ).toAffine.Point, p • S ≠ G{tag}_min := nsmul_ne_G{tag} hp3",
    ])
    if pow2 > 0 or (not gal_is_neg and has_t2 == 1):
        lines.append("  have hodd : Odd p := hp.odd_of_ne_two hp2")
    cur_h = "h0"
    for j in range(1, pow2 + 1):
        prev_m = 1 << (j - 1)
        next_m = 1 << j
        prev_e = f"G{tag}_min" if prev_m == 1 else f"({prev_m} • G{tag}_min)"
        lines.extend([
            f"  have h{j} : ∀ S : (Emin{tag}⁄ℚ).toAffine.Point, p • S ≠ {next_m} • G{tag}_min := by",
            f"    have := ne_nsmul_two_nsmul_of_odd hodd {cur_h}",
            f"    simpa [smul_smul] using this",
        ])
        cur_h = f"h{j}"
    if gal_is_neg and gal_y_target is not None and gal_y_target[2] == -1:
        lines.extend([
            f"  have hPm : ∀ S : (Emin{tag}⁄ℚ).toAffine.Point, p • S ≠ {target_pmin_stmt} := by",
            "    intro S hS",
            f"    exact {cur_h} (-S) (by rw [smul_neg, hS, neg_neg])",
        ])
    elif (not gal_is_neg) and has_t2 == 1:
        lines.extend([
            "  obtain ⟨k, hk⟩ := hodd",
            f"  have hpT : p • T2_{tag} = T2_{tag} := by",
            f"    rw [hk, add_nsmul, mul_nsmul, two_nsmul_T2_{tag}, nsmul_zero, zero_add, one_nsmul]",
            f"  have hPm : ∀ S : (Emin{tag}⁄ℚ).toAffine.Point, p • S ≠ {Pmin_expr} := by",
            "    intro S hS",
            f"    apply {cur_h} (S + T2_{tag})",
            f"    rw [nsmul_add, hS, hpT, add_assoc, ← two_nsmul, two_nsmul_T2_{tag}, add_zero]",
        ])
    else:
        lines.append(f"  have hPm := {cur_h}")

    lines.extend([
        f"  exact ne_nsmul_of_twistEquiv_sub curve{tag} (D := {d_tw}) (by norm_num) {sqrt_sq}",
        f"    {gal_ne} {gal_sqrt} quadTwistEquiv_yK{tag}_sub",
        f"    (ne_nsmul_of_addEquiv equivEmin{tag} hPm) Q",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    path = out_dir / f"Saturation{tag}.lean"
    _write(path, "\n".join(lines))
    return path


# ============================================================================
# 2. StrongBSD emitter: StrongBSD{tag}.lean via `PrimeLevelCertificate`
# ============================================================================

def emit_strong_bsd(
    out_dir: Path,
    spec: reg.T018Spec,
    mod_data: Dict,
    br_data: Dict,
) -> Path:
    N = spec.N
    tag = spec.tag
    K = spec.cm_field
    lbl1 = spec.label
    if K == "Kneg2":
        finrank_K = "finrank_Kneg2"
        fact_K = "TauTrack.Index11.fact_neg2"
        gal_insts = "TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2"
    elif K == "Kneg7":
        finrank_K = "finrank_Kneg7"
        fact_K = "TauTrack.Index11.fact_neg7"
        gal_insts = "TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7"
    else:
        finrank_K = "finrank_Kneg19"
        fact_K = "TauTrack.PrimeLevel.fact_neg19"
        gal_insts = "TauTrack.PrimeLevel.isGalois_Kneg19 TauTrack.PrimeLevel.isTotallyComplex_Kneg19"

    if spec.ns_k is not None:
        # Neumann-Setzer (353a1/2, 593a1/2): derive `lbl1` directly through `strongBSD_of_primeLevelCertificate`
        # AND transfer to partner `lbl2` via `strongBSD_nsE2_of_nsE1` + `strongBSD_of_variableChange_general`!
        k = spec.ns_k
        k_str = f"({k})" if k < 0 else str(k)
        assert spec.target2_name is not None and spec.target2_ainvs is not None and spec.ns_vc is not None
        lbl2 = spec.target2_name.removeprefix("curve")
        r_vc, s_vc, t_vc = spec.ns_vc
        vc_tuple = f"1, {r_vc}, {s_vc}, {t_vc}"
        a1_1, a2_1, a3_1, a4_1, a6_1 = spec.target1_ainvs
        a1_2, a2_2, a3_2, a4_2, a6_2 = spec.target2_ainvs

        lines = [
            HEADER,
            "import TauTrack.PrimeLevel.Certificate",
            "import TauTrack.NeumannSetzer.Family",
            f"import TauTrack.Level{N}.Saturation{tag}",
            "",
            "/-!",
            f"# Unconditional Strong Birch–Swinnerton-Dyer for `{lbl1}` and `{lbl2}`",
            "",
            f"Instantiates `PrimeLevel.PrimeLevelCertificate {N} E{lbl1}Q` and derives",
            f"`strongBSD_curve{lbl1} : FormalConjectures.StrongBSD E{lbl1}Q.toAffine` through",
            "`strongBSD_of_primeLevelCertificate`, then transfers across the Neumann–Setzer",
            f"2-isogeny (`k = {k}`) to `strongBSD_curve{lbl2} : FormalConjectures.StrongBSD E{lbl2}Q.toAffine`.",
            "-/",
            "",
            "open WeierstrassCurve WeierstrassCurve.Affine",
            "open TauCeti TauTrack.PrimeLevel TauTrack.NeumannSetzer TauTrack.HeegnerDenom",
            "open TauTrack.BSDBridge TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin",
            "",
            f"namespace TauTrack.Level{N}",
            "",
            "noncomputable section",
            "",
            f"attribute [local instance] {fact_K} {gal_insts}",
            f"private theorem fact_prime_{tag}_bsd : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
            f"private theorem isElliptic_nsE1_{tag} : (nsE1 {k_str}).IsElliptic := isElliptic_nsE1 {k_str}",
            f"private theorem isElliptic_nsE2_{tag} : (nsE2 {k_str}).IsElliptic := isElliptic_nsE2 {k_str}",
            f"attribute [local instance] fact_prime_{tag}_bsd isElliptic_nsE1_{tag} isElliptic_nsE2_{tag}",
            "",
            f"/-- LMFDB/Cremona minimal model `{lbl1} = {list(spec.target1_ainvs)}`. -/",
            f"abbrev curve{lbl1} : WeierstrassCurve ℤ := ⟨{a1_1}, {a2_1}, {a3_1}, {a4_1}, {a6_1}⟩",
            f"abbrev E{lbl1}Q : WeierstrassCurve ℚ := curve{lbl1}.baseChange ℚ",
            "",
            f"/-- LMFDB/Cremona minimal model `{lbl2} = {list(spec.target2_ainvs)}`. -/",
            f"abbrev curve{lbl2} : WeierstrassCurve ℤ := ⟨{a1_2}, {a2_2}, {a3_2}, {a4_2}, {a6_2}⟩",
            f"abbrev E{lbl2}Q : WeierstrassCurve ℚ := curve{lbl2}.baseChange ℚ",
            "",
            f"instance isElliptic_E{lbl1}Q : E{lbl1}Q.IsElliptic := by",
            "  rw [isElliptic_iff]",
            "  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,",
            "    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]",
            "  exact IsUnit.mk0 _ (by norm_num)",
            "",
            f"instance isElliptic_E{lbl2}Q : E{lbl2}Q.IsElliptic := by",
            "  rw [isElliptic_iff]",
            "  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,",
            "    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]",
            "  exact IsUnit.mk0 _ (by norm_num)",
            "",
            f"private theorem vc_{lbl1} : (⟨{vc_tuple}⟩ : VariableChange ℚ) • nsE1 {k_str} = E{lbl1}Q := by",
            "  ext <;> simp [nsE1, nsCurve1, variableChange_a₁, variableChange_a₂, variableChange_a₃,",
            "    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num",
            "",
            f"private theorem vc_{lbl2} : (⟨{vc_tuple}⟩ : VariableChange ℚ) • nsE2 {k_str} = E{lbl2}Q := by",
            "  ext <;> simp [nsE2, nsCurve2, variableChange_a₁, variableChange_a₂, variableChange_a₃,",
            "    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num",
            "",
            f"/-- `PrimeLevelCertificate` for `{lbl1} = {list(spec.target1_ainvs)}`. -/",
            f"def cert{lbl1} : PrimeLevelCertificate {N} E{lbl1}Q where",
            f"  W := nsCurve1 {k_str}",
            f"  vc := ⟨{vc_tuple}⟩",
            f"  hvc := vc_{lbl1}",
            "  hN2 := by norm_num",
            "  discExp := 2",
            "  hdiscExp_pos := by norm_num",
            "  hΔ := by",
            f"    rw [Δ_nsCurve1 (k := {k_str}) (N := {N}) (by norm_num)]",
            "    norm_num",
            f"  hcop := isCoprime_c₄_Δ_nsCurve1 (k := {k_str}) (N := {N}) (by norm_num)",
            f"  x₀ := (exists_nsCurve1_split_I2_node (k := {k_str}) (N := {N}) (by norm_num)).choose",
            f"  y₀ := (exists_nsCurve1_split_I2_node (k := {k_str}) (N := {N}) (by norm_num)).choose_spec.choose",
            f"  α := (exists_nsCurve1_split_I2_node (k := {k_str}) (N := {N}) (by norm_num)).choose_spec.choose_spec.choose",
            f"  heq := (exists_nsCurve1_split_I2_node (k := {k_str}) (N := {N}) (by norm_num)).choose_spec.choose_spec.choose_spec.1",
            f"  hdy := (exists_nsCurve1_split_I2_node (k := {k_str}) (N := {N}) (by norm_num)).choose_spec.choose_spec.choose_spec.2.1",
            f"  hdx := (exists_nsCurve1_split_I2_node (k := {k_str}) (N := {N}) (by norm_num)).choose_spec.choose_spec.choose_spec.2.2.1",
            f"  hα_dvd := (exists_nsCurve1_split_I2_node (k := {k_str}) (N := {N}) (by norm_num)).choose_spec.choose_spec.choose_spec.2.2.2.1",
            "  tam := 2",
            "  htam_pos := by norm_num",
            f"  htam := tamagawaProduct_nsE1 (k := {k_str}) (N := {N}) (by norm_num)",
            "  tors := 2",
            "  htors_pos := by norm_num",
            f"  htors := card_torsion_nsE1 (k := {k_str}) (N := {N}) prime_{N} (by norm_num)",
            "  shaCard := 1",
            "  hshaCard_pos := by norm_num",
            "  badPrimes := {2}",
            "  h2_mem := by simp",
            "  hdvd_mem := fun p hp hd ↦ by",
            "    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd",
            "    simp [this]",
            "  hlarge := fun {p} hp hnot ↦ by",
            "    have hp2 : p ≠ 2 := fun h ↦ hnot (by simp [h])",
            f"    exact prime_witness_of_two (nsCurve1 {k_str}) (by norm_num) hp2",
            f"      (frobeniusTrace_nsCurve1_two_ne_three {k_str} hp hp2)",
            f"  D := denom{tag}",
            f"  fr := fricke{tag}",
            f"  hhecke := fun {{_}} _ hℓ _ ↦ heckeT_cusp{tag}_prime hℓ",
            f"  htraces := fun {{ℓ}} _ _ ↦ traces{tag} ℓ",
            f"  hL_eq := L_one_eq_of_fricke_torsion_two_neg fricke{tag}",
            f"    (isGlobalMinimal_nsE1 (k := {k_str}) (N := {N}) (by norm_num))",
            "    (by",
            f"      change ((nsCurve1 {k_str}).map (algebraMap ℤ ℚ)).Δ < 0",
            f"      rw [map_Δ, Δ_nsCurve1 (k := {k_str}) (N := {N}) (by norm_num)]",
            "      norm_num)",
            f"    (card_torsion_nsE1 (k := {k_str}) (N := {N}) prime_{N} (by norm_num))",
            f"    fricke{tag}_T₀_ne_zero L{tag}_re_pos L{tag}_re_lt_three_halves",
            f"  K := {K}",
            f"  hK := {finrank_K}",
            "  hsep := fun {p} hp hnot ↦",
            f"    UnifiedChartSeparation.frickeLight bezout{tag} heckeBaseOne{tag}",
            f"      (yK{tag}_not_mem_nsmul hp (fun h ↦ hnot (by simp [h])))",
            "  hsha := ShaSpec.trivial rfl fun p hm _ ↦ by",
            "    have : p = 2 := by simpa using hm",
            "    subst this",
            f"    exact sha_torsionBy_two_nsE1 (k := {k_str}) (N := {N}) prime_{N} (by norm_num)",
            "",
            f"theorem strongBSD_curve{lbl1}_full :",
            f"    Module.finrank ℤ E{lbl1}Q.toAffine.Point = 0 ∧",
            f"      Finite E{lbl1}Q.sha ∧",
            f"      Nat.card E{lbl1}Q.sha = 1 ∧",
            f"      E{lbl1}Q.BirchSwinnertonDyer ∧",
            f"      FormalConjectures.StrongBSD E{lbl1}Q.toAffine :=",
            f"  strongBSD_full_of_primeLevelCertificate cert{lbl1}",
            "",
            f"/-- **Unconditional `FormalConjectures.StrongBSD` for `{lbl1} = {list(spec.target1_ainvs)}`**. -/",
            f"theorem strongBSD_curve{lbl1} : FormalConjectures.StrongBSD E{lbl1}Q.toAffine :=",
            f"  strongBSD_of_primeLevelCertificate cert{lbl1}",
            "",
            f"private theorem strongBSD_nsE2_{tag}_full :",
            f"    Module.finrank ℤ (nsE2 {k_str}).toAffine.Point = 0 ∧",
            f"      (nsE2 {k_str}).sha = ⊥ ∧",
            f"      (nsE2 {k_str}).BirchSwinnertonDyer ∧",
            f"      FormalConjectures.StrongBSD (nsE2 {k_str}).toAffine := by",
            f"  have h1 := strongBSD_of_variableChange_general (E₁ := E{lbl1}Q) (E₂ := nsE1 {k_str})",
            f"    (⟨{vc_tuple}⟩ : VariableChange ℚ)⁻¹ (by rw [← vc_{lbl1}, inv_smul_smul])",
            f"    strongBSD_curve{lbl1}_full.1 strongBSD_curve{lbl1}_full.2.1",
            f"    strongBSD_curve{lbl1}_full.2.2.1 strongBSD_curve{lbl1}_full.2.2.2.1",
            f"    ((TauTrack.IsogenyBSD.exists_isContinuationOn_univ_iff_of_isogeny",
            f"      (TauCeti.Isogeny.variableChangeIsogeny (⟨{vc_tuple}⟩ : VariableChange ℚ) (congrArg WeierstrassCurve.toAffine vc_{lbl1}))).mp",
            f"      denom{tag}.base.exists_isContinuationOn_univ)",
            f"  have hbot : (nsE1 {k_str}).sha = ⊥ := by",
            "    have := h1.2.1",
            "    have hcard1 := h1.2.2.1",
            "    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_",
            "    have : Subsingleton (nsE1 " + k_str + ").sha := (Nat.card_eq_one_iff_unique.mp hcard1).1",
            "    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : (nsE1 " + k_str + ").sha) 0)",
            f"  exact strongBSD_nsE2_of_nsE1 (k := {k_str}) (N := {N}) (by norm_num)",
            f"    h1.1 hbot h1.2.2.2.1 denom{tag}.base.exists_isContinuationOn_univ",
            "",
            f"theorem strongBSD_curve{lbl2}_full :",
            f"    Module.finrank ℤ E{lbl2}Q.toAffine.Point = 0 ∧",
            f"      E{lbl2}Q.sha = ⊥ ∧",
            f"      E{lbl2}Q.BirchSwinnertonDyer ∧",
            f"      FormalConjectures.StrongBSD E{lbl2}Q.toAffine :=",
            f"  @strongBSD_of_variableChange (nsE2 {k_str}) E{lbl2}Q",
            f"    (isElliptic_nsE2 {k_str}) isElliptic_E{lbl2}Q",
            f"    ⟨{vc_tuple}⟩ vc_{lbl2}",
            f"    strongBSD_nsE2_{tag}_full.1 strongBSD_nsE2_{tag}_full.2.1 strongBSD_nsE2_{tag}_full.2.2.1",
            "    ((TauTrack.IsogenyBSD.exists_isContinuationOn_univ_iff_of_isogeny",
            f"      (isogeny_ns {k_str} (N := {N}) (by norm_num))).mp denom{tag}.base.exists_isContinuationOn_univ)",
            "",
            f"/-- **Unconditional `FormalConjectures.StrongBSD` for `{lbl2} = {list(spec.target2_ainvs)}`**. -/",
            f"theorem strongBSD_curve{lbl2} : FormalConjectures.StrongBSD E{lbl2}Q.toAffine :=",
            f"  strongBSD_curve{lbl2}_full.2.2.2",
            "",
            "end",
            "",
            f"end TauTrack.Level{N}",
            "",
        ]
        p = out_dir / f"StrongBSD{tag}.lean"
        _write(p, "\n".join(lines))
        return p

    # Non-NS `#Sha = 1` curves (`431a1`, `503a1/b1`, `659a1`, `443a1`, `307a1/b1/c1/d1`, `557a1`)
    assert spec.sha_card == 1, f"Use dedicated Stage 4 emitter for sha_card={spec.sha_card} ({spec.label})"
    node_x, node_y, node_a = br_data["node"]
    disc_sign = br_data["disc_sign"]
    an = mod_data["an"]
    a2_val = an[2]
    # Check large-image witness: if (3 - a2) is a power of 2 -> prime_witness_of_two;
    # else (307a1: a2 = 0 -> 3 - a2 = 3) -> prime_witness_of_two_primes (ℓ₁=2, ℓ₂=5)
    n2_cnt = 3 - a2_val
    is_pow2_n2 = (n2_cnt > 0 and (n2_cnt & (n2_cnt - 1)) == 0)
    a5_val = an[5]

    # Pick torsion reduction prime(s) q in {3, 5}:
    # Notice `ShaTwo{tag}` proves `card_ker_nsmul_two_E{tag}Q = 1` (no 2-torsion!) AND
    # `card_torsion_dvd_card_zmod` at q=3 or q=5 gives `#E(Q)_tors | 2^r` (or `| 1` directly)!
    n3_cnt = 4 - an[3]
    n5_cnt = 6 - an[5]

    lines = [
        HEADER,
        "import TauTrack.PrimeLevel.Certificate",
        f"import TauTrack.Level{N}.Saturation{tag}",
        f"import TauTrack.Level{N}.ShaTwo{tag}",
        "import TauTrack.GenusOneBSD.PrimeLevelInvariants",
        "import TauTrack.IsogenyBSD.LocalTamagawa",
        "",
        "/-!",
        f"# Unconditional Strong Birch–Swinnerton-Dyer for `{lbl1} = {list(spec.work_ainvs)}`",
        "",
        f"Instantiates `PrimeLevel.PrimeLevelCertificate {N} E{tag}Q` and derives",
        f"`strongBSD_curve{lbl1} : FormalConjectures.StrongBSD E{tag}Q.toAffine` through",
        "`strongBSD_of_primeLevelCertificate` with no hypotheses.",
        "-/",
        "",
        "open WeierstrassCurve WeierstrassCurve.Affine",
        "open TauCeti TauTrack.PrimeLevel TauTrack.HeegnerDenom TauTrack.GenusOneBSD",
        "open TauTrack.BSDBridge TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        "noncomputable section",
        "",
        f"attribute [local instance] {fact_K} {gal_insts}",
        f"private theorem fact_prime_{tag}_bsd : Fact (Nat.Prime {N}) := ⟨prime_{N}⟩",
        "private theorem fact_prime_2_bsd : Fact (Nat.Prime 2) := ⟨by norm_num⟩",
        "private theorem fact_prime_3_bsd : Fact (Nat.Prime 3) := ⟨by norm_num⟩",
        "private theorem fact_prime_5_bsd : Fact (Nat.Prime 5) := ⟨by norm_num⟩",
        f"attribute [local instance] fact_prime_{tag}_bsd fact_prime_2_bsd fact_prime_3_bsd fact_prime_5_bsd",
        "",
        f"private theorem isCoprime_c₄_Δ_curve{tag} : IsCoprime curve{tag}.c₄ curve{tag}.Δ := by",
        f"  rw [Δ_curve{tag}, Int.isCoprime_iff_gcd_eq_one]",
        "  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; decide",
        "",
        f"theorem tamagawaProduct_E{tag}Q : E{tag}Q.tamagawaProduct (R := ℤ) = 1 := by",
        f"  have h := TauTrack.IsogenyBSD.tamagawaProduct_of_prime_pow_disc curve{tag} (N := {N}) (k := 1)",
        f"    (by rw [Δ_curve{tag}]; norm_num) isCoprime_c₄_Δ_curve{tag}",
        f"    (x₀ := {node_x}) (y₀ := {node_y}) (α := {node_a})",
        "    (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        "  simpa using h",
        "",
    ]

    # Point count at q = 3 (and q = 5 if needed) for card_torsion_E{tag}Q = 1
    zmod_eq_xy = _fmt_zmod_eq(spec.work_ainvs, "x", "y")
    zmod_eq_pair = _fmt_zmod_eq(spec.work_ainvs, "xy.1", "xy.2")
    zmod_simp = ["WeierstrassCurve.map"]
    if any(v == 0 for v in spec.work_ainvs):
        zmod_simp.append("map_zero")
    if any(abs(v) == 1 for v in spec.work_ainvs):
        zmod_simp.append("map_one")
    if any(v < 0 for v in spec.work_ainvs):
        zmod_simp.append("map_neg")
    if any(abs(v) >= 2 for v in spec.work_ainvs):
        zmod_simp.append("map_ofNat")

    lines.extend([
        f"private theorem equation_curve{tag}_zmod_iff (p : ℕ) (x y : ZMod p) :",
        f"    (curve{tag}.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔ {zmod_eq_xy} := by",
        "  rw [Affine.equation_iff]",
        f"  simp only [{', '.join(zmod_simp)}]",
        "  constructor <;> intro h <;> linear_combination h",
        "",
        f"private theorem card_point_curve{tag}_zmod (p : ℕ) [Fact p.Prime]",
        f"    [(curve{tag}.map (Int.castRingHom (ZMod p))).IsElliptic] :",
        f"    Nat.card (curve{tag}.map (Int.castRingHom (ZMod p))).toAffine.Point =",
        f"      Fintype.card {{xy : ZMod p × ZMod p // {zmod_eq_pair}}} + 1 := by",
        "  rw [← pointCount_eq_card_point, pointCount_def,",
        "    Nat.card_congr (Equiv.subtypeEquivRight",
        f"      (q := fun xy : ZMod p × ZMod p ↦ {zmod_eq_pair})",
        f"      fun xy ↦ equation_curve{tag}_zmod_iff p xy.1 xy.2),",
        "    Nat.card_eq_fintype_card]",
        "",
    ])

    def _is_pow2(n: int) -> bool:
        return n > 0 and (n & (n - 1)) == 0

    def _emit_curve_card_zmod(q: int, cnt: int) -> None:
        lines.extend([
            f"private theorem isElliptic_curve{tag}_zmod_{q} : (curve{tag}.map (Int.castRingHom (ZMod {q}))).IsElliptic := by",
            "  rw [isElliptic_iff]; decide +kernel",
            f"private theorem card_curve{tag}_zmod_{q} :",
            f"    Nat.card (curve{tag}.map (Int.castRingHom (ZMod {q}))).toAffine.Point = {cnt} := by",
            f"  have := isElliptic_curve{tag}_zmod_{q}; rw [card_point_curve{tag}_zmod]; decide +kernel",
            "",
        ])

    if _is_pow2(n3_cnt):
        _emit_curve_card_zmod(3, n3_cnt)
        tors_q, tors_cnt = 3, n3_cnt
        tors_pair = None
    elif _is_pow2(n5_cnt):
        _emit_curve_card_zmod(5, n5_cnt)
        tors_q, tors_cnt = 5, n5_cnt
        tors_pair = None
    else:
        assert math.gcd(n3_cnt, n5_cnt) == 1
        _emit_curve_card_zmod(3, n3_cnt)
        _emit_curve_card_zmod(5, n5_cnt)
        tors_pair = ((3, n3_cnt), (5, n5_cnt))

    if tors_pair is not None:
        lines.extend([
            f"theorem card_torsion_E{tag}Q : Nat.card (AddCommGroup.torsion E{tag}Q.toAffine.Point) = 1 := by",
            f"  have h1 : Nat.card (AddCommGroup.torsion E{tag}Q.toAffine.Point) ∣ {n3_cnt} := by",
            f"    rw [← card_curve{tag}_zmod_3]",
            f"    exact card_torsion_dvd_card_zmod curve{tag} (q := 3) (by norm_num) (by norm_num) (by rw [Δ_curve{tag}]; norm_num)",
            f"  have h2 : Nat.card (AddCommGroup.torsion E{tag}Q.toAffine.Point) ∣ {n5_cnt} := by",
            f"    rw [← card_curve{tag}_zmod_5]",
            f"    exact card_torsion_dvd_card_zmod curve{tag} (q := 5) (by norm_num) (by norm_num) (by rw [Δ_curve{tag}]; norm_num)",
            "  exact Nat.dvd_one.mp (by simpa using Nat.dvd_gcd h1 h2)",
            "",
        ])
    elif tors_cnt == 1:
        lines.extend([
            f"theorem card_torsion_E{tag}Q : Nat.card (AddCommGroup.torsion E{tag}Q.toAffine.Point) = 1 := by",
            f"  have h1 : Nat.card (AddCommGroup.torsion E{tag}Q.toAffine.Point) ∣ 1 := by",
            f"    rw [← card_curve{tag}_zmod_{tors_q}]",
            f"    exact card_torsion_dvd_card_zmod curve{tag} (q := {tors_q}) (by norm_num) (by norm_num) (by rw [Δ_curve{tag}]; norm_num)",
            "  exact Nat.dvd_one.mp h1",
            "",
        ])
    else:
        # tors_cnt in {2, 4}: use card_ker_nsmul_two_E{tag}Q = 1 to rule out even order!
        lines.extend([
            f"theorem card_torsion_E{tag}Q : Nat.card (AddCommGroup.torsion E{tag}Q.toAffine.Point) = 1 := by",
            f"  have hdvd : Nat.card (AddCommGroup.torsion E{tag}Q.toAffine.Point) ∣ {tors_cnt} := by",
            f"    rw [← card_curve{tag}_zmod_{tors_q}]",
            f"    exact card_torsion_dvd_card_zmod curve{tag} (q := {tors_q}) (by norm_num) (by norm_num) (by rw [Δ_curve{tag}]; norm_num)",
            f"  have hpos : 0 < Nat.card (AddCommGroup.torsion E{tag}Q.toAffine.Point) :=",
            f"    Nat.pos_of_dvd_of_pos hdvd (by norm_num)",
            f"  have hfin : Finite (AddCommGroup.torsion E{tag}Q.toAffine.Point) := (Nat.card_pos_iff.mp hpos).2",
            "  by_contra hne1",
            f"  have h2dvd : 2 ∣ Nat.card (AddCommGroup.torsion E{tag}Q.toAffine.Point) := by",
            "    have hle := Nat.le_of_dvd (by norm_num) hdvd; interval_cases h : Nat.card (AddCommGroup.torsion E" + tag + "Q.toAffine.Point) <;> simp_all",
            "  obtain ⟨⟨P, hP⟩, hord⟩ := exists_prime_addOrderOf_dvd_card (p := 2) (by rwa [Nat.card_eq_fintype_card] at h2dvd)",
            "  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hord",
            f"  have h2P : (2 : ℕ) • P = 0 := congrArg Subtype.val (hord ▸ addOrderOf_nsmul_eq_zero (⟨P, hP⟩ : AddCommGroup.torsion E{tag}Q.toAffine.Point))",
            f"  have hker : P ∈ (nsmulAddMonoidHom (α := E{tag}Q.toAffine.Point) 2).ker := h2P",
            f"  have hsub : Subsingleton (nsmulAddMonoidHom (α := E{tag}Q.toAffine.Point) 2).ker :=",
            f"    (Nat.card_eq_one_iff_unique.mp card_ker_nsmul_two_E{tag}Q).1",
            f"  exact hP0 (congrArg Subtype.val (Subsingleton.elim (⟨P, hker⟩ : (nsmulAddMonoidHom (α := E{tag}Q.toAffine.Point) 2).ker) 0))",
            "",
        ])

    # Frobenius trace lemmas for hlarge
    lines.extend([
        f"private theorem frobeniusTrace_curve{tag}_two : (curve{tag}.baseChange (ZMod 2)).frobeniusTrace = {a2_val} := by",
        f"  have h := traces{tag} 2",
        f"  have ha : an{tag}.getD 2 0 = {a2_val} := by decide",
        f"  rw [qExpansion_cusp{tag}_coeff_eq 2 (by norm_num), ha] at h",
        "  exact_mod_cast h",
        "",
    ])
    if not is_pow2_n2:
        lines.extend([
            f"private theorem frobeniusTrace_curve{tag}_five : (curve{tag}.baseChange (ZMod 5)).frobeniusTrace = {a5_val} := by",
            f"  have h := traces{tag} 5",
            f"  have ha : an{tag}.getD 5 0 = {a5_val} := by decide",
            f"  rw [qExpansion_cusp{tag}_coeff_eq 5 (by norm_num), ha] at h",
            "  exact_mod_cast h",
            "",
        ])

    # PrimeLevelCertificate
    lines.extend([
        f"/-- `PrimeLevelCertificate` for `{lbl1} = {list(spec.work_ainvs)}`. -/",
        f"def cert{lbl1} : PrimeLevelCertificate {N} E{tag}Q where",
        f"  W := curve{tag}",
        "  vc := 1",
        "  hvc := one_smul _ _",
        "  hN2 := by norm_num",
        "  discExp := 1",
        "  hdiscExp_pos := by norm_num",
        f"  hΔ := by rw [Δ_curve{tag}]; norm_num",
        f"  hcop := isCoprime_c₄_Δ_curve{tag}",
        f"  x₀ := {node_x}",
        f"  y₀ := {node_y}",
        f"  α := {node_a}",
        "  heq := by norm_num",
        "  hdy := by norm_num",
        "  hdx := by norm_num",
        "  hα_dvd := by norm_num",
        "  tam := 1",
        "  htam_pos := by norm_num",
        f"  htam := tamagawaProduct_E{tag}Q",
        "  tors := 1",
        "  htors_pos := by norm_num",
        f"  htors := card_torsion_E{tag}Q",
        "  shaCard := 1",
        "  hshaCard_pos := by norm_num",
        "  badPrimes := {2}",
        "  h2_mem := by simp",
        "  hdvd_mem := fun _ hp hd ↦ absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one",
    ])

    if is_pow2_n2:
        # 3 - a2 in {1, 2, 4} -> nonzero in ZMod p for every odd prime p!
        lines.extend([
            "  hlarge := fun {p} hp hnot ↦ by",
            "    have hp2 : p ≠ 2 := fun h ↦ hnot (by simp [h])",
            f"    refine prime_witness_of_two curve{tag} (by norm_num) hp2 ?_",
            f"    rw [frobeniusTrace_curve{tag}_two]",
            "    intro h",
            f"    have h0 : (({n2_cnt} : ℕ) : ZMod p) = 0 := by",
            f"      have h1 : (({a2_val} : ℤ) : ZMod p) = 3 := by simpa using h",
            "      push_cast; linear_combination -h1",
        ])
        if n2_cnt == 1:
            lines.append("    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one")
            lines.append("    simp at h0")
        elif n2_cnt == 2:
            lines.append("    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0))")
        elif n2_cnt == 4:
            lines.append("    have hd : p ∣ 2 ^ 2 := by simpa using (ZMod.natCast_eq_zero_iff 4 p).mp h0")
            lines.append("    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))")
    else:
        # n2_cnt == 3 (`307a1`): ℓ₁ = 2 for p ≠ 3, ℓ₂ = 5 for p = 3 (6 - a5 = 2)!
        n5_w = 6 - a5_val
        assert n2_cnt == 3 and n5_w in (2, 4, 8)
        lines.extend([
            "  hlarge := fun {p} hp hnot ↦ by",
            "    have hp2 : p ≠ 2 := fun h ↦ hnot (by simp [h])",
            f"    refine prime_witness_of_two_primes curve{tag} (ℓ₁ := 2) (ℓ₂ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_",
            "    by_cases hp3 : p = 3",
            "    · right; refine ⟨by omega, fun [_] h ↦ ?_⟩",
            "      subst hp3",
            f"      have ha5 := frobeniusTrace_curve{tag}_five",
            "      rw [ha5] at h; norm_num at h",
            "    · left; refine ⟨Ne.symm hp2, fun [_] h ↦ ?_⟩",
            f"      have ha2 := frobeniusTrace_curve{tag}_two",
            "      rw [ha2] at h",
            "      have h0 : ((3 : ℕ) : ZMod p) = 0 := by",
            "        have h1 : ((0 : ℤ) : ZMod p) = 1 + 2 := by simpa using h",
            "        push_cast; linear_combination -h1",
            "      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h0))",
        ])

    lines.extend([
        f"  D := denom{tag}",
        f"  fr := fricke{tag}",
        f"  hhecke := fun {{_}} _ hℓ _ ↦ heckeT_cusp{tag}_prime hℓ",
        f"  htraces := fun {{ℓ}} _ _ ↦ traces{tag} ℓ",
    ])
    if disc_sign < 0:
        lines.extend([
            "  hL_eq := by",
            f"    have hΔneg : E{tag}Q.Δ < 0 := by change (curve{tag}.map (algebraMap ℤ ℚ)).Δ < 0; rw [map_Δ, Δ_curve{tag}]; norm_num",
            f"    have hord : addOrderOf fricke{tag}.T₀ = 1 := by rw [fricke{tag}_T₀, addOrderOf_zero]",
            f"    have hL := fricke{tag}.L_one_eq_minimalRealPeriod_div_of_lt isGlobalMinimal_E{tag}Q hΔneg",
            f"      L{tag}_re_pos hord (r := 2) (fun m hm _ ↦ by omega)",
            f"      (by change ((1 : ℕ) : ℝ) * (ModularForm.L two_pos cusp{tag} 1).re < 2 * E{tag}Q.minimalRealPeriod; simpa using L{tag}_re_lt_two_minimalRealPeriod)",
            f"    change ModularForm.L two_pos cusp{tag} 1 = _",
            "    rw [hL]; congr 1; push_cast; ring",
        ])
    else:
        lines.extend([
            "  hL_eq := by",
            f"    change ModularForm.L two_pos cusp{tag} 1 = _",
            f"    rw [L{tag}_eq_minimalRealPeriod]; congr 1; push_cast; ring",
        ])

    lines.extend([
        f"  K := {K}",
        f"  hK := {finrank_K}",
        "  hsep := fun {p} hp hnot ↦ by",
        "    have hp2 : p ≠ 2 := fun h ↦ hnot (by simp [h])",
        "    have : NeZero p := ⟨hp.ne_zero⟩",
        "    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one",
    ])
    if spec.chart_kind in ("wt2_hecke", "sqrt_hecke"):
        ell = spec.ells[0]
        a_ell = an[ell]
        abs_a = abs(a_ell)
        lines.append(f"    refine UnifiedChartSeparation.hecke heckeBezout{tag} heckeBaseOne{tag} ?_ (yK{tag}_not_mem_nsmul hp hp2)")
        lines.append(f"    rw [heckeBezout{tag}_a]")
        if abs_a == 1:
            lines.append("    simp")
        elif abs_a == 2:
            lines.append("    intro h; have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa using h" if a_ell > 0 else "    intro h; have h2 : ((2 : ℕ) : ZMod p) = 0 := by have := neg_eq_zero.mpr h; simpa using this")
            lines.append("    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))")
        elif abs_a == 4:
            lines.append("    intro h; have h4 : ((4 : ℕ) : ZMod p) = 0 := by simpa using h" if a_ell > 0 else "    intro h; have h4 : ((4 : ℕ) : ZMod p) = 0 := by have := neg_eq_zero.mpr h; simpa using this")
            lines.append("    have hd : p ∣ 2 ^ 2 := by simpa using (ZMod.natCast_eq_zero_iff 4 p).mp h4")
            lines.append("    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))")
        else:
            raise ValueError(f"Unsupported a_ell={a_ell} for {spec.label}")
    elif spec.chart_kind == "sqrt_hecke_two":
        e1, e2 = spec.ells
        lines.append(f"    refine UnifiedChartSeparation.heckeTwo heckeBezoutTwo{tag} heckeBaseOne{tag} ?_ ?_ (yK{tag}_not_mem_nsmul hp hp2)")
        for idx_e, el in enumerate((e1, e2), start=1):
            a_el = an[el]
            assert abs(a_el) in (1, 2)
            lines.append(f"    · rw [heckeBezoutTwo{tag}_a{idx_e}]")
            if abs(a_el) == 1:
                lines.append("      simp")
            else:
                lines.append("      intro h; have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa using h" if a_el > 0 else "      intro h; have h2 : ((2 : ℕ) : ZMod p) = 0 := by have := neg_eq_zero.mpr h; simpa using this")
                lines.append("      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2))")
    elif spec.chart_kind == "sqrt_hecke_4prim":
        lines.append(f"    refine UnifiedChartSeparation.heckeFour heckeBezout4_{tag} heckeBaseOne{tag} ?_ (yK{tag}_not_mem_nsmul hp hp2)")
        lines.append(f"    rw [heckeBezout4_{tag}_a2]; norm_num")
    else:
        raise ValueError(spec.chart_kind)

    lines.extend([
        "  hsha := ShaSpec.trivial rfl fun p hm _ ↦ by",
        "    have : p = 2 := by simpa using hm",
        "    subst this",
        f"    exact sha_torsionBy_two_E{tag}Q",
        "",
        f"theorem strongBSD_curve{lbl1}_full :",
        f"    Module.finrank ℤ E{tag}Q.toAffine.Point = 0 ∧",
        f"      Finite E{tag}Q.sha ∧",
        f"      Nat.card E{tag}Q.sha = 1 ∧",
        f"      E{tag}Q.BirchSwinnertonDyer ∧",
        f"      FormalConjectures.StrongBSD E{tag}Q.toAffine :=",
        f"  strongBSD_full_of_primeLevelCertificate cert{lbl1}",
        "",
        f"/-- **Unconditional `FormalConjectures.StrongBSD` for `{lbl1} = {list(spec.work_ainvs)}`**. -/",
        f"theorem strongBSD_curve{lbl1} : FormalConjectures.StrongBSD E{tag}Q.toAffine :=",
        f"  strongBSD_of_primeLevelCertificate cert{lbl1}",
        "",
        "end",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])
    p = out_dir / f"StrongBSD{tag}.lean"
    _write(p, "\n".join(lines))
    return p
