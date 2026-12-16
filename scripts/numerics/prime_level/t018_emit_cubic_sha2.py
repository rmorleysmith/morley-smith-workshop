"""T018 General Cubic 2-Descent Emitter (`Cubic{field_tag}.lean` + `ShaTwo{tag}.lean`).

Handles ALL 10 non-Neumann-Setzer `#Sha = 1` prime-conductor curves in T018 uniformly:
  - Monogenic h=3, (2) = p^3:           307a1, 307c1, 307d1
  - Monogenic h=1, (2) = p1 * p2:       307b1
  - Index-2 h=1, (2) = p1 * p2 * p3:    431a1, 503a1, 503b1 (shared Cubic503)
  - Index-2 h=1, (r1,r2)=(3,0):         443a1 ((2) = p1^2 * p2), 557a1 ((2) = p^3)
  - Index-2 h=1, (r1,r2)=(1,1), (2)=p^3: 659a1

Every curve exports:
  - `finrank_point_E{tag}Q : Module.finrank ℤ E{tag}Q.toAffine.Point = 0`
  - `card_ker_nsmul_two_E{tag}Q : Nat.card (nsmulAddMonoidHom (α := E{tag}Q.toAffine.Point) 2).ker = 1`
  - `sha_torsionBy_two_E{tag}Q : AddSubgroup.torsionBy E{tag}Q.sha 2 = ⊥`
"""

from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

from cypari2 import Pari
import sympy as sp

import common
import t018_registry as reg

pari = Pari()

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


# ---------------------------------------------------------------------------
# Polynomial formatting helpers (ℤ[X], ℚ[X], 𝓞 K, A, L)
# ---------------------------------------------------------------------------

def _fmt_int_poly(coeffs: Sequence[int], var: str = "X") -> str:
    """Format polynomial sum coeffs[i] * var^i in descending order (monic or general)."""
    terms: List[Tuple[int, str]] = []
    for deg in range(len(coeffs) - 1, -1, -1):
        c = coeffs[deg]
        if c == 0:
            continue
        if deg == 0:
            body = str(abs(c))
        elif deg == 1:
            body = var if abs(c) == 1 else f"{abs(c)} * {var}"
        else:
            body = f"{var} ^ {deg}" if abs(c) == 1 else f"{abs(c)} * {var} ^ {deg}"
        terms.append((1 if c > 0 else -1, body))
    if not terms:
        return "0"
    out = terms[0][1] if terms[0][0] > 0 else f"-{terms[0][1]}"
    for sgn, body in terms[1:]:
        out += f" + {body}" if sgn > 0 else f" - {body}"
    return out


def _fmt_lin3(c0: int, c1: int, c2: int, b1: str = "θ", b2: str = "θ ^ 2") -> str:
    """Format c0 + c1*b1 + c2*b2 (descending: b2, b1, const) cleanly."""
    parts: List[Tuple[int, str]] = []
    for c, v in ((c2, b2), (c1, b1), (c0, "")):
        if c == 0:
            continue
        if not v:
            body = str(abs(c))
        else:
            body = v if abs(c) == 1 else f"{abs(c)} * {v}"
        parts.append((1 if c > 0 else -1, body))
    if not parts:
        return "0"
    out = parts[0][1] if parts[0][0] > 0 else f"-{parts[0][1]}"
    for sgn, body in parts[1:]:
        out += f" + {body}" if sgn > 0 else f" - {body}"
    return out


def _fmt_quad_form(qs: Sequence[int], u: str = "U", v: str = "V", w: str = "W") -> str:
    """Format qs[0]*u^2 + qs[1]*u*v + qs[2]*u*w + qs[3]*v^2 + qs[4]*v*w + qs[5]*w^2."""
    mons = [f"{u} ^ 2", f"{u} * {v}", f"{u} * {w}", f"{v} ^ 2", f"{v} * {w}", f"{w} ^ 2"]
    parts: List[Tuple[int, str]] = []
    for c, m in zip(qs, mons):
        if c == 0:
            continue
        body = m if abs(c) == 1 else f"{abs(c)} * {m}"
        parts.append((1 if c > 0 else -1, body))
    if not parts:
        return "0"
    out = parts[0][1] if parts[0][0] > 0 else f"-{parts[0][1]}"
    for sgn, body in parts[1:]:
        out += f" + {body}" if sgn > 0 else f" - {body}"
    return out


def _fmt_rat_expr(q: Fraction) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"({q.numerator} / {q.denominator})"


def _fmt_int_cast(c: int, ty: str = "𝓞 K") -> str:
    return f"(({c} : ℤ) : {ty})"


def _poly_to_fracs(p, deg: int = 2) -> List[Fraction]:
    out = []
    for i in range(deg + 1):
        c = pari.polcoef(p, i)
        out.append(Fraction(int(pari.numerator(c)), int(pari.denominator(c))))
    return out


def _poly_to_ints(p, deg: int = 2) -> List[int]:
    fr = _poly_to_fracs(p, deg)
    assert all(q.denominator == 1 for q in fr), f"Non-integral poly: {p}"
    return [q.numerator for q in fr]


def _safe_deg(p) -> int:
    return 0 if p == 0 else max(0, int(pari.poldegree(p)))


def _poly_div_exact_int(num_p, den_p) -> List[int]:
    """Return integer coefficients of num_p / den_p asserting exact division over Z[X]."""
    q = pari.divrem(num_p, den_p)
    assert q[1] == 0, f"Non-exact division: rem={q[1]}"
    if q[0] == 0:
        return [0]
    deg = int(pari.poldegree(q[0]))
    if deg < 0:
        return [0]
    return _poly_to_ints(q[0], deg)


def _v2_int(n: int) -> int:
    assert n != 0
    a = abs(n)
    return (a & -a).bit_length() - 1


def _norm_poly_formula(g0: int, g1: int, g2: int) -> List[Tuple[Tuple[int, int, int], int]]:
    """Compute exact integer cubic norm polynomial N(c0 + c1*θ + c2*θ²) for θ³ + g2*θ² + g1*θ + g0 = 0.
    Returns list of ((e0, e1, e2), coeff) for c0^e0 * c1^e1 * c2^e2.
    """
    c0, c1, c2 = sp.symbols("c0 c1 c2")
    # Multiplication by θ:
    # θ * 1 = θ
    # θ * θ = θ²
    # θ * θ² = -g0 - g1*θ - g2*θ²
    # θ² * θ² = -g0*θ - g1*θ² - g2*(-g0 - g1*θ - g2*θ²)
    #         = g0*g2 + (g1*g2 - g0)*θ + (g2^2 - g1)*θ²
    # Left-mul matrix columns for x = c0 + c1*θ + c2*θ²:
    m00, m10, m20 = c0, c1, c2
    m01 = -g0 * c2
    m11 = c0 - g1 * c2
    m21 = c1 - g2 * c2
    m02 = -g0 * c1 + g0 * g2 * c2
    m12 = -g1 * c1 + (g1 * g2 - g0) * c2
    m22 = c0 - g2 * c1 + (g2 * g2 - g1) * c2
    M = sp.Matrix([[m00, m01, m02], [m10, m11, m12], [m20, m21, m22]])
    det_expr = sp.expand(M.det())
    poly = sp.Poly(det_expr, c0, c1, c2)
    return [(mon, int(coeff)) for mon, coeff in poly.terms()]


def _fmt_norm_formula(terms: Sequence[Tuple[Tuple[int, int, int], int]]) -> str:
    parts: List[Tuple[int, str]] = []
    for (e0, e1, e2), c in terms:
        if c == 0:
            continue
        facs = []
        for nm, e in (("c0", e0), ("c1", e1), ("c2", e2)):
            if e == 1:
                facs.append(nm)
            elif e > 1:
                facs.append(f"{nm} ^ {e}")
        mon = " * ".join(facs)
        body = mon if abs(c) == 1 else f"{abs(c)} * {mon}"
        parts.append((1 if c > 0 else -1, body))
    out = parts[0][1] if parts[0][0] > 0 else f"-{parts[0][1]}"
    for sgn, body in parts[1:]:
        out += f" + {body}" if sgn > 0 else f" - {body}"
    return out


# ---------------------------------------------------------------------------
# 1. Exact algebraic 2-descent data solver (PARI + SymPy, 100% verified!)
# ---------------------------------------------------------------------------

def _express_in_pow3(f_red, p: int, fac_poly, alpha) -> List[Tuple[int, int, int]]:
    """Express alpha (mod f_red) as sum c_{k,j} * x^j * p^{3-k} * fac_poly^k over Z."""
    cols = []
    labels = []
    for k in range(4):
        base = pari.lift(pari.Mod((p ** (3 - k)) * (fac_poly ** k), f_red))
        for j in range(3):
            v = pari.lift(pari.Mod(base * (pari("x") ** j), f_red))
            cols.append([int(pari.polcoef(v, r)) for r in range(3)])
            labels.append((k, j))
    t = [int(pari.polcoef(alpha, r)) for r in range(3)]
    M_pari = pari.matrix(3, len(cols), [cols[c][r] for r in range(3) for c in range(len(cols))])
    H, U = pari.mathnf(M_pari, 1)
    y = pari.matsolve(H, pari.Col(t))
    assert all(int(pari.denominator(yi)) == 1 for yi in y), f"Not in span! y={y}"
    pad = [0] * (len(cols) - 3) + [int(yi) for yi in y]
    u = [int(x) for x in (U * pari.Col(pad))]
    chk = pari(0)
    for idx_c, (k, j) in enumerate(labels):
        if u[idx_c] != 0:
            chk += u[idx_c] * (pari("x") ** j) * (p ** (3 - k)) * (fac_poly ** k)
    assert pari.Mod(chk - alpha, f_red) == 0
    return [(k, j, u[idx_c]) for idx_c, (k, j) in enumerate(labels) if u[idx_c] != 0]


def _poly_to_basis_coords(p, w0: int, w1: int, idx: int) -> Tuple[int, int, int]:
    """Express p ∈ ℤ[1, x, ω] (where ω = (w0 + w1*x + x²)/2 if idx=2 else x²) as integer (c0, c1, c2)."""
    fr = _poly_to_fracs(p, 2)
    if idx == 1:
        assert all(q.denominator == 1 for q in fr), f"Non-integral in Z[t]: {p}"
        return (fr[0].numerator, fr[1].numerator, fr[2].numerator)
    # p = c0 + c1*x + c2*(w0 + w1*x + x^2)/2 => c2 = 2*fr[2], c1 = fr[1] - c2*w1/2, c0 = fr[0] - c2*w0/2
    c2_f = 2 * fr[2]
    assert c2_f.denominator == 1, f"Bad c2 in O_K: {p}"
    c2 = c2_f.numerator
    c1_f = fr[1] - Fraction(c2 * w1, 2)
    c0_f = fr[0] - Fraction(c2 * w0, 2)
    assert c1_f.denominator == 1 and c0_f.denominator == 1, f"Non-integral in [1,t,w]: {p}"
    return (c0_f.numerator, c1_f.numerator, c2)


def _norm_of_pol(p, f_red) -> int:
    val = pari.norm(pari.Mod(p, f_red))
    assert int(pari.denominator(val)) == 1
    return int(pari.numerator(val))


def _inv_pol_mod(p, f_red):
    """Inverse of p modulo f_red (in Q[x])."""
    return pari.lift(pari.Mod(p, f_red) ** (-1))


def solve_cubic_2descent_full(spec: reg.T018Spec) -> Dict:
    """Compute and assert ALL exact algebraic certificates for `Cubic{field_tag}` and `ShaTwo{tag}`."""
    assert spec.ns_k is None and spec.sha_card == 1
    N = spec.N
    a1, a2, a3, a4, a6 = spec.work_ainvs
    b2, b4, b6, _ = common.binv(spec.work_ainvs)
    disc_E = common.curve_invariants(spec.work_ainvs)["disc"]
    assert abs(disc_E) == N

    # Short model y^2 = f(x) = x^3 + (b2/4)x^2 + (b4/2)x + (b6/4), f4(4x) = (4x)^3 + b2*(4x)^2 + 8*b4*(4x) + 16*b6
    f4 = pari(f"x^3 + ({b2})*x^2 + ({8 * b4})*x + ({16 * b6})")
    f_red, ch_f4 = pari.polredabs(f4, 1)
    assert pari.subst(f4, "x", ch_f4) == 0
    ch_t = pari.modreverse(ch_f4)
    assert pari.subst(f_red, "x", ch_t) == 0

    g_coeffs = _poly_to_ints(f_red, 3)  # [g0, g1, g2, 1]
    assert g_coeffs[3] == 1
    g0, g1, g2 = g_coeffs[0], g_coeffs[1], g_coeffs[2]

    bnf = pari.bnfinit(f_red, 1)
    nf = bnf[6]
    disc_L = int(nf[2])
    disc_f = int(pari.poldisc(f_red))
    idx = math.isqrt(disc_f // disc_L)
    assert idx in (1, 2) and idx * idx * disc_L == disc_f
    r1, r2 = int(nf[1][0]), int(nf[1][1])
    h = int(bnf[7][0][0])
    assert h in (1, 3)
    mink = ((4 / math.pi) ** r2) * (6 / 27) * math.sqrt(abs(disc_L))
    M_mink = int(mink)
    assert mink < M_mink + 1

    # Find small prime p_irr where f_red has no root mod p_irr (for irreducibility proof!)
    p_irr = None
    for q in [2, 3, 5, 7, 11, 13, 17, 19, 23]:
        if len(pari.polrootsmod(f_red, q)) == 0:
            p_irr = q
            break
    assert p_irr is not None

    # If idx == 2: normalize ω = (w0 + w1*x + x^2)/2 with w0, w1 in {0, 1}
    w0, w1 = 0, 0
    omega_poly = pari("x^2")
    g_omega_coeffs = None
    if idx == 2:
        zk2 = pari.lift(nf[6][2])  # integer polynomial with denominator 2 in nf[6]
        # nf[6] has integral basis [1, x, zk2/2] (wait: PARI nf.zk stores zk[2] already divided by 2, or denom 2)
        c_zk = _poly_to_fracs(zk2, 2)
        if c_zk[2].denominator == 1:
            # PARI nf[6] is [2, 2*x, x^2 + ...] (scaled by 2!)
            c_zk = [q / 2 for q in c_zk]
        assert c_zk[2] == Fraction(1, 2), f"Unexpected zk2={zk2} -> {c_zk}"
        w0 = int((2 * c_zk[0]).numerator) % 2
        w1 = int((2 * c_zk[1]).numerator) % 2
        omega_poly = pari(f"({w0} + {w1}*x + x^2)/2")
        ch_w = pari.charpoly(pari.Mod(omega_poly, f_red))
        g_omega_coeffs = _poly_to_ints(ch_w, 3)
        assert g_omega_coeffs[3] == 1

    # Rational transformation between r (root of f_short) and t (root of f_red):
    # 4*r = ch_f4(t) = r0 + r1*t + r2*t^2 (may have /2 denom if idx=2!)
    ch_f4_fr = _poly_to_fracs(pari.lift(ch_f4), 2)
    den_4r = 1
    for q in ch_f4_fr:
        den_4r = math.lcm(den_4r, q.denominator)
    # dr_mult * r = sum (4*den_4r * r_i) ... wait: ch_f4(t) = 4*r, so den_4r * 4 * r = int poly(t)!
    dr_mult = 4 * den_4r
    r_of_t_ints = [int(q * den_4r) for q in ch_f4_fr]

    # t = ch_t(4*r) = sum c_i * (4*r)^i = sum (c_i * 4^i) * r^i
    ch_t_fr = _poly_to_fracs(pari.lift(ch_t), 2)
    t_of_r_fr = [ch_t_fr[i] * (4 ** i) for i in range(3)]
    den_t = 1
    for q in t_of_r_fr:
        den_t = math.lcm(den_t, q.denominator)
    # den_t * t = sum t_of_r_ints[i] * r^i
    t_of_r_ints = [int(q * den_t) for q in t_of_r_fr]

    # Primes above 2
    dec2 = pari.idealprimedec(bnf, 2)
    split2 = [(int(pr[2]), int(pr[3])) for pr in dec2]
    two_info: Dict = {"split2": split2}
    if h == 3:
        assert split2 == [(3, 1)]
        # Find β in {x, x+1} with β^3 = 2 * γ and Odd(N(γ))
        beta_pol = None
        for cand in [pari("x"), pari("x + 1")]:
            c3 = pari.lift(pari.Mod(cand ** 3, f_red))
            cs = _poly_to_ints(c3, 2)
            if all(v % 2 == 0 for v in cs):
                gamma_pol = c3 / 2
                nm_g = _norm_of_pol(gamma_pol, f_red)
                if nm_g % 2 != 0:
                    beta_pol = cand
                    two_info["beta"] = _poly_to_ints(cand, 2)
                    two_info["gamma"] = _poly_to_ints(gamma_pol, 2)
                    two_info["norm_gamma"] = nm_g
                    break
        assert beta_pol is not None
    else:
        p2_gens = []
        prod_all = pari(1)
        for pr in dec2:
            e, f = int(pr[2]), int(pr[3])
            gen = pari.lift(pari.nfbasistoalg(bnf, pari.bnfisprincipal(bnf, pr)[1]))
            nm = _norm_of_pol(gen, f_red)
            assert abs(nm) == 2 ** f
            coords = _poly_to_basis_coords(gen, w0, w1, idx)
            p2_gens.append({"e": e, "f": f, "pol": gen, "coords": coords, "norm": nm})
            prod_all = pari.lift(pari.Mod(prod_all * (gen ** e), f_red))
        # prod_all = 2 * u where u is a unit of O_K!
        u_two = prod_all / 2
        u_two_inv = _inv_pol_mod(u_two, f_red)
        u_two_coords = _poly_to_basis_coords(u_two, w0, w1, idx)
        u_two_inv_coords = _poly_to_basis_coords(u_two_inv, w0, w1, idx)
        assert abs(_norm_of_pol(u_two, f_red)) == 1
        # Pairwise distinctness witnesses: a*p_i + b*p_j with ODD norm (proves span p_i != span p_j!)
        diff_wits = {}
        for i in range(len(p2_gens)):
            for j in range(i + 1, len(p2_gens)):
                if p2_gens[i]["f"] != p2_gens[j]["f"]:
                    diff_wits[(i, j)] = ("norm", None)
                else:
                    found = None
                    c_cands = [
                        (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0),
                        (1, 1, 0), (-1, 1, 0), (0, 0, 1), (0, 0, -1),
                        (1, 0, 1), (0, 1, 1), (1, 1, 1), (2, 1, 0), (1, 2, 0),
                    ]
                    for cc in c_cands:
                        c_pol = cc[0] + cc[1] * pari("x") + cc[2] * omega_poly
                        d_pol = pari.lift(pari.Mod(p2_gens[i]["pol"] + c_pol * p2_gens[j]["pol"], f_red))
                        nm_d = _norm_of_pol(d_pol, f_red)
                        if nm_d % 2 != 0:
                            found = ("odd_comb", cc, c_pol, d_pol, _poly_to_basis_coords(d_pol, w0, w1, idx), nm_d)
                            break
                    assert found is not None, f"No odd comb for p2_{i}, p2_{j} on {spec.label}"
                    diff_wits[(i, j)] = found
        two_info["gens"] = p2_gens
        two_info["u_two_coords"] = u_two_coords
        two_info["u_two_inv_coords"] = u_two_inv_coords
        two_info["diff_wits"] = diff_wits

    # Odd primes p <= M_mink for class group proof
    odd_primes_info = []
    for p in [3, 5, 7, 11, 13]:
        if p > M_mink:
            break
        facs = pari.factormod(f_red, p)
        roots_mod_p = sorted(int(r.lift()) for r in pari.polrootsmod(f_red, p))
        if len(roots_mod_p) == 0:
            odd_primes_info.append({"p": p, "kind": "inert"})
            continue
        dec_p = pari.idealprimedec(bnf, p)
        if h == 1:
            # Principal generators for all primes above p of norm <= M_mink
            root_gens = []
            for r in roots_mod_p:
                # Match unique prime ideal containing x - r and p
                matched = None
                for pr in dec_p:
                    if int(pr[3]) == 1 and pari.idealval(bnf, pari(f"x - {r}"), pr) > 0:
                        gen = pari.lift(pari.nfbasistoalg(bnf, pari.bnfisprincipal(bnf, pr)[1]))
                        nm = _norm_of_pol(gen, f_red)
                        assert abs(nm) == p
                        # Express idx * gen (in Z[x]) = (r - x)*Q(x) + p*R(x)
                        scaled = gen * idx
                        rem_val = int(pari.subst(scaled, "x", r))
                        assert rem_val % p == 0
                        q_poly = (scaled - rem_val) / pari(f"x - {r}")
                        # Since r - x = -(x - r): scaled = (r - x)*(-q_poly) + p*(rem_val//p)
                        matched = {
                            "r": r,
                            "pol": gen,
                            "coords": _poly_to_basis_coords(gen, w0, w1, idx),
                            "norm": nm,
                            "neg_q": _poly_to_ints(-q_poly, 2),
                            "rem_div_p": rem_val // p,
                        }
                        break
                assert matched is not None
                root_gens.append(matched)
            deg2_info = None
            if p * p <= M_mink:
                # Check if there is a prime of degree 2 (norm p^2 <= M_mink)
                for pr in dec_p:
                    if int(pr[3]) == 2:
                        gen2 = pari.lift(pari.nfbasistoalg(bnf, pari.bnfisprincipal(bnf, pr)[1]))
                        nm2 = _norm_of_pol(gen2, f_red)
                        assert abs(nm2) == p * p
                        # Product of the deg-1 generator and deg-2 generator equals p * unit!
                        assert len(root_gens) == 1
                        gen1 = root_gens[0]["pol"]
                        u_p = pari.lift(pari.Mod(gen1 * gen2, f_red)) / p
                        assert abs(_norm_of_pol(u_p, f_red)) == 1
                        u_p_inv = _inv_pol_mod(u_p, f_red)
                        deg2_info = {
                            "pol": gen2,
                            "coords": _poly_to_basis_coords(gen2, w0, w1, idx),
                            "norm": nm2,
                            "u_p_coords": _poly_to_basis_coords(u_p, w0, w1, idx),
                            "u_p_inv_coords": _poly_to_basis_coords(u_p_inv, w0, w1, idx),
                        }
                        break
            odd_primes_info.append({
                "p": p,
                "kind": "split_h1",
                "roots": roots_mod_p,
                "root_gens": root_gens,
                "deg2": deg2_info,
            })
        else:
            # h == 3, idx == 1: cube generators alpha_i with alpha_i in span{p, fac}^3
            root_cubes = []
            for r in roots_mod_p:
                for pr in dec_p:
                    if int(pr[3]) == 1 and pari.idealval(bnf, pari(f"x - {r}"), pr) > 0:
                        pk = pari.idealpow(bnf, pr, 3)
                        alpha = pari.lift(pari.nfbasistoalg(bnf, pari.bnfisprincipal(bnf, pk)[1]))
                        nm = _norm_of_pol(alpha, f_red)
                        assert abs(nm) == p ** 3
                        comb = _express_in_pow3(f_red, p, pari(f"{r} - x"), alpha)
                        root_cubes.append({
                            "r": r,
                            "alpha_coords": _poly_to_ints(alpha, 2),
                            "norm": nm,
                            "comb": comb,
                        })
                        break
            deg2_cube = None
            if p * p <= M_mink:
                # f_red = (x - r)*(x^2 + q1*x + q0) + p*R(x)
                r0 = roots_mod_p[0]
                for row in range(int(facs.nrows())):
                    fp = pari.lift(facs[row, 0])
                    if int(pari.poldegree(fp)) == 2:
                        fp_ints = _poly_to_ints(fp, 2)
                        lin_fac = pari(f"{r0} - x")
                        # (r0 - x) * (-fp) = f_red mod p -> check exact diff / p
                        prod_fac = pari(f"x - {r0}") * fp
                        diff_p = (f_red - prod_fac) / p
                        diff_p_ints = _poly_to_ints(diff_p, 2)
                        for pr in dec_p:
                            if int(pr[3]) == 2:
                                pk = pari.idealpow(bnf, pr, 3)
                                alpha2 = pari.lift(pari.nfbasistoalg(bnf, pari.bnfisprincipal(bnf, pk)[1]))
                                nm2 = _norm_of_pol(alpha2, f_red)
                                assert abs(nm2) == p ** 6
                                comb2 = _express_in_pow3(f_red, p, fp, alpha2)
                                deg2_cube = {
                                    "r0": r0,
                                    "fp_ints": fp_ints,
                                    "diff_p_ints": diff_p_ints,
                                    "alpha_coords": _poly_to_ints(alpha2, 2),
                                    "norm": nm2,
                                    "comb": comb2,
                                }
                                break
            odd_primes_info.append({
                "p": p,
                "kind": "split_h3",
                "roots": roots_mod_p,
                "root_cubes": root_cubes,
                "deg2_cube": deg2_cube,
            })

    # Units (fundamental units adjusted to norm +1)
    fus = []
    for u_raw in bnf[7][4]:
        u = pari.lift(u_raw)
        if _norm_of_pol(u, f_red) == -1:
            u = -u
        assert _norm_of_pol(u, f_red) == 1
        u_inv = _inv_pol_mod(u, f_red)
        fus.append({
            "pol": u,
            "inv_pol": u_inv,
            "coords": _poly_to_basis_coords(u, w0, w1, idx),
            "inv_coords": _poly_to_basis_coords(u_inv, w0, w1, idx),
        })

    # 2-elements for cosets (when >1 prime above 2)
    pi_elems = []
    if len(split2) == 2 and split2[0][1] != split2[1][1]:
        # (1, 1) + (1, 2): single generator pi = p2 (norm +4)
        p2_g = [g for g in two_info["gens"] if g["f"] == 2][0]
        p_pol = p2_g["pol"] if p2_g["norm"] > 0 else -p2_g["pol"]
        assert _norm_of_pol(p_pol, f_red) == 4
        pi_elems.append({
            "name": "Pi",
            "pol": p_pol,
            "inv_pol": _inv_pol_mod(p_pol, f_red),
            "coords": _poly_to_basis_coords(p_pol, w0, w1, idx),
            "norm": 4,
            "idx_pair": (None, 1),
        })
    elif len(split2) == 2 and split2[0][1] == 1 and split2[1][1] == 1:
        # (2, 1) + (1, 1): single generator pi = p1 * p2 (norm +4)
        p_pol = pari.lift(pari.Mod(two_info["gens"][0]["pol"] * two_info["gens"][1]["pol"], f_red))
        if _norm_of_pol(p_pol, f_red) < 0:
            p_pol = -p_pol
        assert _norm_of_pol(p_pol, f_red) == 4
        pi_elems.append({
            "name": "Pi",
            "pol": p_pol,
            "inv_pol": _inv_pol_mod(p_pol, f_red),
            "coords": _poly_to_basis_coords(p_pol, w0, w1, idx),
            "norm": 4,
            "idx_pair": (0, 1),
        })
    elif len(split2) == 3:
        # (1, 1)^3: two generators pi12 = p0*p1 (norm +4) and pi13 = p0*p2 (norm +4)
        for nm_p, i, j in (("Pi12", 0, 1), ("Pi13", 0, 2)):
            p_pol = pari.lift(pari.Mod(two_info["gens"][i]["pol"] * two_info["gens"][j]["pol"], f_red))
            if _norm_of_pol(p_pol, f_red) < 0:
                p_pol = -p_pol
            assert _norm_of_pol(p_pol, f_red) == 4
            pi_elems.append({
                "name": nm_p,
                "pol": p_pol,
                "inv_pol": _inv_pol_mod(p_pol, f_red),
                "coords": _poly_to_basis_coords(p_pol, w0, w1, idx),
                "norm": 4,
                "idx_pair": (i, j),
            })

    # Real root e_min (only needed when r1 == 3: 443a1 and 557a1)
    real_info = None
    if r1 == 3:
        f_short = pari(f"x^3 + ({b2}/4)*x^2 + ({b4}/2)*x + ({b6}/4)")
        roots_f = sorted(float(r) for r in pari.polrootsreal(f_short))
        e_min = roots_f[0]
        # Find tight dyadic interval [lo, hi] isolating e_min with f_short(lo) < 0 < f_short(hi)
        # AND every negative candidate stays < 0 on [lo, hi]!
        den_box = 16
        while True:
            lo = Fraction(math.floor(e_min * den_box), den_box)
            hi = Fraction(math.ceil(e_min * den_box), den_box)
            if lo == hi:
                lo -= Fraction(1, den_box)
                hi += Fraction(1, den_box)
            flo = lo**3 + Fraction(b2, 4)*lo**2 + Fraction(b4, 2)*lo + Fraction(b6, 4)
            fhi = hi**3 + Fraction(b2, 4)*hi**2 + Fraction(b4, 2)*hi + Fraction(b6, 4)
            if flo < 0 and fhi > 0 and float(hi) < roots_f[1]:
                # Check sign of every real-killed unit on [lo, hi] via Bernstein/interval!
                break
            den_box *= 2
        t_real = float(pari.subst(pari.lift(ch_t), "x", 4 * e_min))
        real_info = {"e_min": e_min, "lo": lo, "hi": hi, "t_real": t_real}

    # Build all candidate nontrivial classes and classify obstruction
    # Generators list: units + pi_elems
    all_gens = [(f"Eta{i}", u["pol"]) for i, u in enumerate(fus)] + [(pe["name"], pe["pol"]) for pe in pi_elems]
    basis_polys = [pari(1), pari("x"), omega_poly]
    B_fr = [_poly_to_fracs(bp, 2) for bp in basis_polys]
    B_mat = sp.Matrix([[sp.Rational(B_fr[c][r].numerator, B_fr[c][r].denominator) for c in range(3)] for r in range(3)])
    B_inv = B_mat.inv()

    def to_basis_fracs(pol) -> List[Fraction]:
        cs = _poly_to_fracs(pol, 2)
        v = B_inv * sp.Matrix([sp.Rational(c.numerator, c.denominator) for c in cs])
        return [Fraction(int(v[i].p), int(v[i].q)) for i in range(3)]

    rts2 = pari.polrootspadic(f4, 2, 16)
    n_q2_roots = len(rts2)
    T_poly = pari.lift(ch_f4) / 4
    T_coords_basis = to_basis_fracs(T_poly)
    # 4 * (x - T) has coeffs -4*T_coords_basis[1], -4*T_coords_basis[2]
    r1_pt = int(-4 * T_coords_basis[1])
    r2_pt = int(-4 * T_coords_basis[2])
    assert (-4 * T_coords_basis[1]).denominator == 1 and (-4 * T_coords_basis[2]).denominator == 1

    q2_info: Dict = {"n_roots": n_q2_roots}
    cof16_coords = None
    if n_q2_roots == 1:
        r0_4 = int(pari.truncate(rts2[0])) % 16
        q2_info["r0_mod8"] = r0_4 % 8
        T4 = pari.lift(ch_f4)
        cof16 = pari.lift(pari.Mod(T4 * T4 + (r0_4 + b2 - 4) * T4 + (r0_4 * r0_4 + b2 * r0_4 + 8 * b4 + 4 * r0_4), f_red))
        cc = to_basis_fracs(cof16)
        assert cc[1].denominator == 1 and cc[2].denominator == 1
        cof16_coords = (int(cc[1]), int(cc[2]))
        q2_info["cof16_r1"] = cof16_coords[0]
        q2_info["cof16_r2"] = cof16_coords[1]
    elif n_q2_roots == 3:
        # Three Hensel roots of f4(X) in Z_[2] with >= 14 bits of precision (ample for U_int shifts!)
        f4p = pari.deriv(f4)
        hroots = []
        for rt in rts2:
            a_hi = int(pari.truncate(rt)) % 16384
            va = int(pari.valuation(pari.subst(f4, "x", a_hi), 2))
            vd = int(pari.valuation(pari.subst(f4p, "x", a_hi), 2))
            assert 2 * vd < va and va - vd >= 10
            hroots.append({"a": a_hi, "e": va, "v": vd, "prec": va - vd, "rt_full": pari.truncate(rt)})
        q2_info["hensel_roots"] = hroots

    # Helper to compute Q0, Q1, Q2 for u in basis [1, t, t^2 or omega]
    def quad_forms_for_u(u_pol):
        pairs = [(0, 0, 1), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 2, 2), (2, 2, 1)]
        Q = [[0] * 6 for _ in range(3)]
        for pi_i, (i, j, mult) in enumerate(pairs):
            p_ij = pari.lift(pari.Mod(u_pol * basis_polys[i] * basis_polys[j] * mult, f_red))
            cs = to_basis_fracs(p_ij)
            for k in range(3):
                assert cs[k].denominator == 1
                Q[k][pi_i] = cs[k].numerator
        return Q

    def check_quad_modM(Qi, M: int, e1: int, e2: int, check_one: bool) -> bool:
        odd_sqs = {d * d % M for d in range(M) if d % 2 == 1}
        even_sqs = {d * d % M for d in range(M) if d % 2 == 0}

        def ev(qs, a, b, c):
            return (qs[0]*a*a + qs[1]*a*b + qs[2]*a*c + qs[3]*b*b + qs[4]*b*c + qs[5]*c*c) % M

        for a in range(M):
            for b in range(M):
                for c in range(M):
                    v1 = ev(Qi[1], a, b, c)
                    v2 = ev(Qi[2], a, b, c)
                    if check_one:
                        if v1 != 0 or v2 != 0:
                            continue
                        v0 = ev(Qi[0], a, b, c)
                        if v0 in odd_sqs:
                            return False
                        if v0 in even_sqs and ((a % 2) or (b % 2) or (c % 2)):
                            return False
                    else:
                        for s in odd_sqs:
                            if v1 == (e1 * s) % M and v2 == (e2 * s) % M:
                                return False
                        for s in even_sqs:
                            if v1 == (e1 * s) % M and v2 == (e2 * s) % M and ((a % 2) or (b % 2) or (c % 2)):
                                return False
        return True

    def check_diag_modM(u0_m: int, u1_m: int, u2_m: int, d12_m: int, d13_m: int, M: int) -> bool:
        odd_sqs = {d * d % M for d in range(M) if d % 2 == 1}
        even_sqs = {d * d % M for d in range(M) if d % 2 == 0}
        all_sqs = odd_sqs | even_sqs
        for sa in all_sqs:
            for sb in all_sqs:
                for sc in all_sqs:
                    lhs1 = (u0_m * sa - u1_m * sb) % M
                    lhs2 = (u0_m * sa - u2_m * sc) % M
                    for sd in odd_sqs:
                        if lhs1 == (d12_m * sd) % M and lhs2 == (d13_m * sd) % M:
                            return False
                    for sd in even_sqs:
                        if lhs1 == (d12_m * sd) % M and lhs2 == (d13_m * sd) % M:
                            if not (sa in even_sqs and sb in even_sqs and sc in even_sqs):
                                return False
        return True

    # Classify every nontrivial class!
    classes = []
    for mask in range(1, 1 << len(all_gens)):
        prod_pol = pari(1)
        names = []
        for i in range(len(all_gens)):
            if mask & (1 << i):
                prod_pol = pari.lift(pari.Mod(prod_pol * all_gens[i][1], f_red))
                names.append(all_gens[i][0])
        cname = "".join(names)
        coords = _poly_to_basis_coords(prod_pol, w0, w1, idx)
        entry: Dict = {
            "mask": mask,
            "name": cname,
            "gen_names": names,
            "pol": prod_pol,
            "coords": coords,
        }
        if real_info is not None:
            vR = float(pari.subst(prod_pol, "x", real_info["t_real"]))
            if vR < 0:
                entry["kill"] = "real"
                # Refine [lo, hi] if needed so u(t(x)) < 0 for all x in [lo, hi]
                # Express u(t(r)) as a rational poly in r via ch_t(4*r)!
                u_of_4r = pari.lift(pari.Mod(pari.subst(prod_pol, "x", ch_t), f4))
                # u_of_r(x) = u_of_4r(4*x)
                u4_fr = _poly_to_fracs(u_of_4r, 2)
                ur_fr = [u4_fr[i] * (4 ** i) for i in range(3)]
                # Check strictly negative at lo, hi, and vertex of quadratic if inside [lo, hi]!
                while True:
                    lo, hi = real_info["lo"], real_info["hi"]
                    v_lo = ur_fr[0] + ur_fr[1] * lo + ur_fr[2] * lo * lo
                    v_hi = ur_fr[0] + ur_fr[1] * hi + ur_fr[2] * hi * hi
                    ok_iv = (v_lo < 0 and v_hi < 0)
                    if ok_iv and ur_fr[2] < 0:
                        xv = -ur_fr[1] / (2 * ur_fr[2])
                        if lo <= xv <= hi:
                            vv = ur_fr[0] + ur_fr[1] * xv + ur_fr[2] * xv * xv
                            if vv >= 0:
                                ok_iv = False
                    if ok_iv:
                        break
                    # Bisect [lo, hi] around e_min
                    mid = (lo + hi) / 2
                    fmid = mid**3 + Fraction(b2, 4)*mid**2 + Fraction(b4, 2)*mid + Fraction(b6, 4)
                    if fmid < 0:
                        real_info["lo"] = mid
                    else:
                        real_info["hi"] = mid
                entry["u_of_r_fr"] = ur_fr
                classes.append(entry)
                continue

        if n_q2_roots in (0, 1):
            Qi = quad_forms_for_u(prod_pol)
            chosen_M = None
            for M_try in (4, 8):
                ok_pt = check_quad_modM(Qi, M_try, r1_pt % M_try, r2_pt % M_try, False)
                ok_one = check_quad_modM(Qi, M_try, 0, 0, True)
                ok_t2 = True
                if cof16_coords is not None:
                    ok_t2 = check_quad_modM(Qi, M_try, cof16_coords[0] % M_try, cof16_coords[1] % M_try, False)
                if ok_pt and ok_one and ok_t2:
                    chosen_M = M_try
                    break
            assert chosen_M is not None, f"{spec.label} class {cname} not killed mod 4 or 8!"
            entry["kill"] = f"mod{chosen_M}"
            entry["Q"] = Qi
            entry["M"] = chosen_M
        else:
            # n_q2_roots == 3: diagonal Q_2 obstruction using denominator-free U_int(z) = (2^b * d_odd)^2 * u(z)!
            hroots = q2_info["hensel_roots"]
            u_of_4r = pari.lift(pari.Mod(pari.subst(prod_pol, "x", ch_t), f4))
            u4_fr = _poly_to_fracs(u_of_4r, 2)
            den_u4 = 1
            for q in u4_fr:
                den_u4 = math.lcm(den_u4, q.denominator)
            v2_den = _v2_int(den_u4)
            d_odd = den_u4 >> v2_den
            b_pow = (v2_den + 1) // 2
            s_u = 2 * b_pow - v2_den  # in {0, 1}
            # U_int(z) = (1 << s_u) * d_odd * (den_u4 * u_of_4r(z)) = (2^b_pow * d_odd)^2 * u_of_4r(z)
            u_int_cs = [int(q * den_u4) * d_odd * (1 << s_u) for q in u4_fr]
            u_int_vals = [u_int_cs[0] + u_int_cs[1] * int(hr["rt_full"]) + u_int_cs[2] * int(hr["rt_full"]) ** 2 for hr in hroots]
            prec_min = min(hr["prec"] for hr in hroots)

            # 1. O branch witness: U_int(z_{i0}) = 2^k * a (a odd, Odd k or a % 8 != 1)
            o_wit = None
            for i0, iv in enumerate(u_int_vals):
                assert iv != 0
                vk = _v2_int(iv)
                ao = (iv >> vk) % 8
                if (vk % 2 == 1) or (ao != 1):
                    assert vk + 3 <= prec_min
                    o_wit = {"root_idx": i0, "k": vk, "a": ao}
                    break
            assert o_wit is not None, f"{spec.label} {cname}: no O witness!"

            # 2. 2-torsion witnesses: for each j in {0,1,2}, find i != j with (z_j - z_i) * U_int(z_i) nonsquare in Q_2!
            t2_wits = []
            for j in range(3):
                wit_j = None
                for i in range(3):
                    if i == j:
                        continue
                    iv = (int(hroots[j]["rt_full"]) - int(hroots[i]["rt_full"])) * u_int_vals[i]
                    assert iv != 0
                    vk = _v2_int(iv)
                    ao = (iv >> vk) % 8
                    if (vk % 2 == 1) or (ao != 1):
                        assert vk + 3 <= prec_min
                        wit_j = {"eval_idx": i, "k": vk, "a": ao}
                        break
                assert wit_j is not None, f"{spec.label} {cname}: no 2-torsion witness for j={j}!"
                t2_wits.append(wit_j)

            # 3. Point (x, y) diagonal system: U_int(z_i) = 4^{m_i} * u_eff_i (m_i >= 0, v_2(u_eff_i) in {0, 1})
            m_i = [_v2_int(iv) // 2 for iv in u_int_vals]
            u_eff_ints = [iv >> (2 * mi) for iv, mi in zip(u_int_vals, m_i)]
            d12_full = int(hroots[1]["rt_full"]) - int(hroots[0]["rt_full"])
            d13_full = int(hroots[2]["rt_full"]) - int(hroots[0]["rt_full"])
            chosen_M = None
            chosen_res = None
            for M_try, k_try in ((8, 3), (16, 4), (32, 5)):
                if max(2 * mi + k_try for mi in m_i) > prec_min:
                    continue
                u_m = [iv % M_try for iv in u_eff_ints]
                d12_m = d12_full % M_try
                d13_m = d13_full % M_try
                if check_diag_modM(u_m[0], u_m[1], u_m[2], d12_m, d13_m, M_try):
                    chosen_M = M_try
                    chosen_res = (k_try, u_m, d12_m, d13_m)
                    break
            assert chosen_M is not None, f"{spec.label} {cname}: diag mod 8/16/32 failed!"
            entry["kill"] = f"diag_mod{chosen_M}"
            entry["u_of_4r_fr"] = u4_fr
            entry["u_int_scale"] = {"den_u4": den_u4, "d_odd": d_odd, "b_pow": b_pow, "s_u": s_u, "cs": u_int_cs}
            entry["o_wit"] = o_wit
            entry["t2_wits"] = t2_wits
            entry["diag"] = {
                "M": chosen_M,
                "k_M": chosen_res[0],
                "m_i": m_i,
                "u_m": chosen_res[1],
                "d12_m": chosen_res[2],
                "d13_m": chosen_res[3],
            }
        classes.append(entry)

    field_tag = "503" if N == 503 else spec.tag
    return {
        "spec": spec,
        "N": N,
        "tag": spec.tag,
        "field_tag": field_tag,
        "b2": b2, "b4": b4, "b6": b6, "disc_E": disc_E,
        "g0": g0, "g1": g1, "g2": g2,
        "f_red": f_red, "f4": f4,
        "disc_f": disc_f, "disc_L": disc_L, "idx": idx,
        "r1": r1, "r2": r2, "h": h, "mink": mink, "M_mink": M_mink,
        "p_irr": p_irr,
        "w0": w0, "w1": w1, "omega_poly": omega_poly, "g_omega_coeffs": g_omega_coeffs,
        "ch_f4": ch_f4, "ch_t": ch_t,
        "dr_mult": dr_mult, "r_of_t_ints": r_of_t_ints,
        "den_t": den_t, "t_of_r_ints": t_of_r_ints, "t_of_r_fr": t_of_r_fr,
        "two_info": two_info,
        "odd_primes_info": odd_primes_info,
        "fus": fus,
        "pi_elems": pi_elems,
        "real_info": real_info,
        "q2_info": q2_info,
        "r1_pt": r1_pt, "r2_pt": r2_pt,
        "classes": classes,
    }


# ---------------------------------------------------------------------------
# 2. Emitter for Cubic{field_tag}.lean
# ---------------------------------------------------------------------------

def _emit_ok_elem(coords: Tuple[int, int, int], idx: int, th: str = "θ", om: str = "ω") -> str:
    c0, c1, c2 = coords
    return _fmt_lin3(c0, c1, c2, th, f"{th} ^ 2" if idx == 1 else om)


def _emit_ok_mul_proof(
    lhs_pol, rhs_pol, f_red, idx: int, w0: int, w1: int,
    hmin_name: str = "hmin", hgen_name: str = "hgen",
    scale_pow2: int = 0,
) -> List[str]:
    """Emit proof lines closing `lhs = rhs` in `𝓞 K` using `two_mul_ω` (if idx=2) and `generator_eq`."""
    # Express (2^scale_pow2)*(lhs_pol - rhs_pol) as Q(x) * f_red(x) over Z[x]!
    diff_scaled = (lhs_pol - rhs_pol) * (1 << scale_pow2)
    q_ints = _poly_div_exact_int(diff_scaled, f_red)
    q_str = _fmt_int_poly(q_ints, "θ")
    if idx == 1:
        assert scale_pow2 == 0
        if q_ints == [0]:
            return ["  ring"]
        return [f"  linear_combination ({q_str}) * generator_eq {hmin_name}"]
    # idx == 2: pass to `K` (injective!) via `Subtype.ext`, push_cast, rewrite `coe_ω` (2*ω = w0 + w1*θ + θ^2)
    # Wait: multiplying in 𝓞 K by 2^scale_pow2 is even cleaner!
    # Wait: in K, `(ω : K) = (w0 + w1 * (θ : K) + (θ : K)^2) / 2`!
    # So `apply Subtype.ext; push_cast; simp only [coe_ω hmin]; linear_combination ((1 / 2^s : K) * Q(θ)) * hθK`!
    # Even better: avoid division completely by cancelling `(2^s : 𝓞 K) ≠ 0` and replacing `2 * ω` via `two_mul_ω`!
    # Wait: `have h : (2^s : 𝓞 K) * (lhs - rhs) = 0` -> actually `Subtype.ext` + `field_simp` or `mul_left_cancel₀` in `K`!
    lines = [
        f"  have hθK : (θ : K) ^ 3 + ({g_str_placeholder}) = 0 := by",
    ]
    return lines  # replaced by cleaner helper below


def emit_cubic_file(out_dir: Path, data: Dict) -> Path:
    N = data["N"]
    ft = data["field_tag"]
    g0, g1, g2 = data["g0"], data["g1"], data["g2"]
    g_poly_str = _fmt_int_poly([g0, g1, g2, 1], "X")
    g_th_str = _fmt_int_poly([g0, g1, g2, 1], "θ")
    disc_f = data["disc_f"]
    disc_L = data["disc_L"]
    idx = data["idx"]
    r1, r2 = data["r1"], data["r2"]
    h = data["h"]
    M_mink = data["M_mink"]
    w0, w1 = data["w0"], data["w1"]
    f_red = data["f_red"]

    # Helper to prove exact identity `A = B` in `𝓞 K` cleanly for BOTH idx=1 and idx=2!
    def prove_ok_eq(lhs_expr: str, rhs_expr: str, lhs_pol, rhs_pol, indent: str = "  ") -> List[str]:
        if idx == 1:
            q_ints = _poly_div_exact_int(lhs_pol - rhs_pol, f_red)
            if q_ints == [0]:
                return [f"{indent}ring"]
            return [f"{indent}linear_combination ({_fmt_int_poly(q_ints, 'θ')}) * generator_eq hmin"]
        # idx == 2: lift to K, clear denominator 2^s, use generator_eq_K!
        diff = lhs_pol - rhs_pol
        s = 0
        while True:
            sc = diff * (1 << s)
            if all(c.denominator == 1 for c in _poly_to_fracs(sc, _safe_deg(sc))):
                break
            s += 1
        # Wait: even simpler! In K, (ω : K) = (w0 + w1*(θ:K) + (θ:K)^2)/2, so 2^s * (lhs - rhs) = Q(θ) * g(θ)!
        # Let's make sure s is at least the total degree in ω (max 3 -> 8 is always enough!).
        s = max(s, 3)
        q_ints = _poly_div_exact_int(diff * (1 << s), f_red)
        q_str = _fmt_int_poly(q_ints, "(θ : K)")
        p2 = 1 << s
        return [
            f"{indent}apply Subtype.ext",
            f"{indent}have hmul : ({p2} : K) * (({lhs_expr} : 𝓞 K) : K) = ({p2} : K) * (({rhs_expr} : 𝓞 K) : K) := by",
            f"{indent}  push_cast",
            f"{indent}  rw [coe_ω hmin]",
            f"{indent}  linear_combination ({q_str}) * generator_eq_K hmin" if q_ints != [0] else f"{indent}  ring",
            f"{indent}exact mul_left_cancel₀ (by norm_num : ({p2} : K) ≠ 0) hmul",
        ]

    lines = [
        HEADER,
        "import TauTrack.PrimeLevel.CubicTwoDescent",
        "import TauTrack.PrimeLevel.OddClassCubic" if h == 3 else "",
        "import TauTrack.S51.ParityAtTwo",
        "import TauCeti.NumberTheory.NumberField.Index.Discriminant",
        "import TauCeti.NumberTheory.NumberField.Minpoly",
        "import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic",
        "import TauCeti.RingTheory.Norm.Basic",
        "import Mathlib.NumberTheory.NumberField.ClassNumber",
        "import Mathlib.NumberTheory.NumberField.Norm",
        "import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem",
        "import Mathlib.Tactic",
        "",
        "/-!",
        f"# Cubic 2-division field `Cubic{ft}` (`{g_poly_str}`, `disc_L = {disc_L}`, `idx = {idx}`, `h = {h}`)",
        "-/",
        "",
        "open Polynomial NumberField NumberField.InfinitePlace TauTrack.PrimeLevel",
        "open TauCeti.NumberField (IntegralPrimitiveElement)",
        "open scoped NumberField nonZeroDivisors",
        "",
        f"namespace TauTrack.Level{N}.Cubic{ft}",
        "",
        "@[simp]",
        f"theorem discr_polynomial : ({g_poly_str} : ℤ[X]).discr = {disc_f} := by",
        "  rw [Polynomial.discr_of_degree_eq_three (by compute_degree <;> norm_num)]",
        "  norm_num [coeff_add, coeff_sub, coeff_mul, coeff_X_pow, coeff_X]",
        "",
        "variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}",
        "",
        "omit [NumberField K] in",
        f"theorem generator_eq (hmin : minpoly ℤ θ = {g_poly_str}) : {g_th_str} = 0 := by",
        "  have h := minpoly.aeval ℤ θ",
        "  rw [hmin] at h",
    ]
    # Emit map_ofNat helpers for any integer coeff with abs >= 2
    big_cs = sorted({abs(v) for v in (g0, g1, g2) if abs(v) >= 2})
    for c in big_cs:
        lines.append(f"  have h{c} : aeval θ ({c} : ℤ[X]) = ({c} : 𝓞 K) := map_ofNat _ {c}")
    h_simp = ", ".join([f"h{c}" for c in big_cs])
    simp_tail = f", {h_simp}" if h_simp else ""
    lines.extend([
        f"  simpa only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X{simp_tail}] using h",
        "",
        "omit [NumberField K] in",
        f"theorem generator_eq_K (hmin : minpoly ℤ θ = {g_poly_str}) : {_fmt_int_poly([g0, g1, g2, 1], '(θ : K)')} = 0 := by",
        "  have h := congrArg (algebraMap (𝓞 K) K) (generator_eq hmin)",
        "  simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using h",
        "",
    ])

    if idx == 2:
        gw = data["g_omega_coeffs"]
        gw_X = _fmt_int_poly(gw, "X")
        # 8 * g_omega((w0 + w1*x + x^2)/2) = Q(x) * f_red(x)
        w_sym = data["omega_poly"]
        gw_at_w = sum(gw[i] * (w_sym ** i) for i in range(4))
        q_gw = _poly_div_exact_int(gw_at_w * 8, f_red)
        q_gw_str = _fmt_int_poly(q_gw, "(θ : K)")
        w_K_expr = f"(({w0} : K) + ({w1} : K) * (θ : K) + (θ : K) ^ 2) / 2"
        lines.extend([
            "omit [NumberField K] in",
            f"theorem isIntegral_omega (hmin : minpoly ℤ θ = {g_poly_str}) :",
            f"    _root_.IsIntegral ℤ ({w_K_expr}) := by",
            f"  refine ⟨{gw_X}, by monicity!, ?_⟩",
            "  rw [← aeval_def]",
            "  have h8 : (8 : K) * aeval (" + w_K_expr + ") (" + gw_X + " : ℤ[X]) = 0 := by",
            "    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, aeval_X]",
            f"    linear_combination ({q_gw_str}) * generator_eq_K hmin",
            "  exact (mul_eq_zero.mp h8).resolve_left (by norm_num)",
            "",
            f"/-- Second integral basis element `ω = ({_fmt_lin3(w0, w1, 1, 'θ', 'θ²')}) / 2 ∈ 𝓞 K`. -/",
            f"noncomputable def ω (hmin : minpoly ℤ θ = {g_poly_str}) : 𝓞 K :=",
            f"  ⟨{w_K_expr}, isIntegral_omega hmin⟩",
            "",
            "omit [NumberField K] in",
            f"theorem coe_ω (hmin : minpoly ℤ θ = {g_poly_str}) : ((ω hmin : 𝓞 K) : K) = {w_K_expr} := rfl",
            "",
            "omit [NumberField K] in",
            f"theorem two_mul_ω (hmin : minpoly ℤ θ = {g_poly_str}) :",
            f"    (2 : 𝓞 K) * ω hmin = (({w0} : ℤ) : 𝓞 K) + (({w1} : ℤ) : 𝓞 K) * θ + θ ^ 2 := by",
            "  apply Subtype.ext; push_cast; rw [coe_ω hmin]; ring",
            "",
        ])

    lines.extend([
        f"variable (hmin : minpoly ℤ θ = {g_poly_str})",
        "  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)",
        "",
        "include hmin hgen",
        "",
        "theorem finrank_eq_three : Module.finrank ℚ K = 3 := by",
        "  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩",
        "  rw [t.powerBasis.finrank, ← t.powerBasis.natDegree_minpoly, t.powerBasis_gen,",
        "    RingOfIntegers.minpoly_rat_coe,",
        "    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), hmin]",
        "  compute_degree!",
        "",
    ])

    if idx == 2:
        lines.extend([
            "theorem two_dvd_index : 2 ∣ IntegralPrimitiveElement.index (⟨θ, hgen⟩ : IntegralPrimitiveElement K) :=",
            "  two_dvd_index_of_two_mul_eq_quad hgen (finrank_eq_three hmin hgen) (two_mul_ω hmin)",
            "",
        ])

    # Discriminant bound & signature
    if disc_L < 0:
        lines.extend([
            f"theorem discr_neg_and_ge : discr K < 0 ∧ {disc_L} ≤ discr K := by",
            "  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩",
            "  have hd := t.discr_minpoly_eq_index_sq_mul_discr",
            "  rw [hmin, discr_polynomial] at hd",
            "  have hi : 1 ≤ (t.index : ℤ) := by exact_mod_cast t.index_pos",
        ])
        if idx == 2:
            lines.extend([
                "  obtain ⟨m, hm⟩ := two_dvd_index hmin hgen",
                "  have hm1 : 1 ≤ (m : ℤ) := by have := t.index_pos; omega",
                "  have hi2 : (4 : ℤ) ≤ (t.index : ℤ) ^ 2 := by",
                "    have : (t.index : ℤ) = 2 * m := by exact_mod_cast hm",
                "    nlinarith",
            ])
        else:
            lines.append("  have hi2 : (1 : ℤ) ≤ (t.index : ℤ) ^ 2 := by nlinarith")
        lines.extend([
            "  have hneg : discr K < 0 := by",
            "    by_contra h; rw [not_lt] at h",
            "    have := mul_nonneg (by positivity : (0 : ℤ) ≤ (t.index : ℤ) ^ 2) h",
            "    linarith",
            "  exact ⟨hneg, by nlinarith⟩",
            "",
            "theorem nrComplexPlaces_eq_one : nrComplexPlaces K = 1 :=",
            "  InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero (discr_neg_and_ge hmin hgen).1",
            "    (by rw [finrank_eq_three hmin hgen]; decide)",
            "",
            "theorem nrRealPlaces_eq_one : nrRealPlaces K = 1 := by",
            "  have h := card_add_two_mul_card_eq_rank K",
            "  rw [finrank_eq_three hmin hgen, nrComplexPlaces_eq_one hmin hgen] at h",
            "  omega",
            "",
        ])
    else:
        lines.extend([
            f"theorem discr_pos_and_le : 0 < discr K ∧ discr K ≤ {disc_L} := by",
            "  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩",
            "  have hd := t.discr_minpoly_eq_index_sq_mul_discr",
            "  rw [hmin, discr_polynomial] at hd",
            "  have hi : 1 ≤ (t.index : ℤ) := by exact_mod_cast t.index_pos",
        ])
        if idx == 2:
            lines.extend([
                "  obtain ⟨m, hm⟩ := two_dvd_index hmin hgen",
                "  have hm1 : 1 ≤ (m : ℤ) := by have := t.index_pos; omega",
                "  have hi2 : (4 : ℤ) ≤ (t.index : ℤ) ^ 2 := by",
                "    have : (t.index : ℤ) = 2 * m := by exact_mod_cast hm",
                "    nlinarith",
            ])
        else:
            lines.append("  have hi2 : (1 : ℤ) ≤ (t.index : ℤ) ^ 2 := by nlinarith")
        lines.extend([
            "  have hpos : 0 < discr K := by",
            "    by_contra h; rw [not_lt] at h",
            "    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℤ) ≤ (t.index : ℤ) ^ 2) h",
            "    linarith",
            "  exact ⟨hpos, by nlinarith⟩",
            "",
            "theorem nrComplexPlaces_eq_zero : nrComplexPlaces K = 0 :=",
            "  InfinitePlace.nrComplexPlaces_eq_zero_of_zero_lt_discr (discr_pos_and_le hmin hgen).1",
            "    (by rw [finrank_eq_three hmin hgen]; decide)",
            "",
            "theorem nrRealPlaces_eq_three : nrRealPlaces K = 3 := by",
            "  have h := card_add_two_mul_card_eq_rank K",
            "  rw [finrank_eq_three hmin hgen, nrComplexPlaces_eq_zero hmin hgen] at h",
            "  omega",
            "",
        ])

    # Exact norm_coords formula in {1, θ, θ²}
    norm_terms = _norm_poly_formula(g0, g1, g2)
    norm_rhs = _fmt_norm_formula(norm_terms)
    # Left-mul matrix columns:
    # col 1: (-g0*c2, c0 - g1*c2, c1 - g2*c2)
    # col 2: (-g0*c1 + g0*g2*c2, -g1*c1 + (g1*g2 - g0)*c2, c0 - g2*c1 + (g2^2 - g1)*c2)
    lines.extend([
        "theorem norm_coords (c0 c1 c2 : ℤ) :",
        "    Algebra.norm ℤ ((c0 : 𝓞 K) + (c1 : 𝓞 K) * θ + (c2 : 𝓞 K) * θ ^ 2) =",
        f"      {norm_rhs} := by",
        "  let t : IntegralPrimitiveElement K := ⟨θ, hgen⟩",
        "  have hdim : t.powerBasis.dim = 3 := by",
        "    rw [← t.powerBasis.finrank, finrank_eq_three hmin hgen]",
        "  let b : Module.Basis (Fin 3) ℚ K := t.powerBasis.basis.reindex (finCongr hdim)",
        "  have hb0 : b 0 = 1 := by simp [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]",
        "  have hb1 : b 1 = (θ : K) := by simp [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl",
        "  have hb2 : b 2 = (θ : K) ^ 2 := by simp [b, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl",
        f"  have hθ3 : (θ : K) ^ 3 = {_fmt_lin3(-g0, -g1, -g2, '(θ : K)', '(θ : K) ^ 2')} := by",
        "    linear_combination generator_eq_K hmin",
        "  set x : 𝓞 K := (c0 : 𝓞 K) + (c1 : 𝓞 K) * θ + (c2 : 𝓞 K) * θ ^ 2",
        "  have hxK : (x : K) = (c0 : ℚ) • b 0 + (c1 : ℚ) • b 1 + (c2 : ℚ) • b 2 := by",
        "    simp only [x, hb0, hb1, hb2, Algebra.smul_def, map_add, map_mul, map_pow, map_intCast, mul_one]",
        "  have hmul0 : (x : K) * b 0 = (c0 : ℚ) • b 0 + (c1 : ℚ) • b 1 + (c2 : ℚ) • b 2 := by",
        "    rw [hb0, mul_one]; exact hxK",
        f"  have hmul1 : (x : K) * b 1 = (({-g0}) * c2 : ℚ) • b 0 + (c0 + ({-g1}) * c2 : ℚ) • b 1 + (c1 + ({-g2}) * c2 : ℚ) • b 2 := by",
        "    rw [hxK, hb0, hb1, hb2]; simp only [Algebra.smul_def, map_add, map_mul, map_neg, map_one, map_ofNat, map_intCast]",
        "    linear_combination (c2 : K) * hθ3",
        f"  have hmul2 : (x : K) * b 2 = (({-g0}) * c1 + ({g0 * g2}) * c2 : ℚ) • b 0 + (({-g1}) * c1 + ({g1 * g2 - g0}) * c2 : ℚ) • b 1 + (c0 + ({-g2}) * c1 + ({g2 * g2 - g1}) * c2 : ℚ) • b 2 := by",
        "    rw [hxK, hb0, hb1, hb2]; simp only [Algebra.smul_def, map_add, map_mul, map_neg, map_one, map_ofNat, map_intCast]",
        f"    linear_combination ((c1 : K) + (c2 : K) * (θ : K) + ({-g2} : K) * (c2 : K)) * hθ3",
        "  have hcol : ∀ (j : Fin 3) (v0 v1 v2 : ℚ), (x : K) * b j = v0 • b 0 + v1 • b 1 + v2 • b 2 →",
        "      Algebra.leftMulMatrix b (x : K) 0 j = v0 ∧ Algebra.leftMulMatrix b (x : K) 1 j = v1 ∧ Algebra.leftMulMatrix b (x : K) 2 j = v2 := by",
        "    intro j v0 v1 v2 hv",
        "    have hr : b.repr ((x : K) * b j) = v0 • Finsupp.single (0 : Fin 3) (1 : ℚ) + v1 • Finsupp.single (1 : Fin 3) (1 : ℚ) + v2 • Finsupp.single (2 : Fin 3) (1 : ℚ) := by",
        "      rw [hv, map_add, map_add, map_smul, map_smul, map_smul, b.repr_self, b.repr_self, b.repr_self]",
        "    exact ⟨by rw [Algebra.leftMulMatrix_eq_repr_mul, hr]; simp,",
        "           by rw [Algebra.leftMulMatrix_eq_repr_mul, hr]; simp,",
        "           by rw [Algebra.leftMulMatrix_eq_repr_mul, hr]; simp⟩",
        "  obtain ⟨m00, m10, m20⟩ := hcol 0 c0 c1 c2 hmul0",
        f"  obtain ⟨m01, m11, m21⟩ := hcol 1 (({-g0}) * c2) (c0 + ({-g1}) * c2) (c1 + ({-g2}) * c2) hmul1",
        f"  obtain ⟨m02, m12, m22⟩ := hcol 2 (({-g0}) * c1 + ({g0 * g2}) * c2) (({-g1}) * c1 + ({g1 * g2 - g0}) * c2) (c0 + ({-g2}) * c1 + ({g2 * g2 - g1}) * c2) hmul2",
        "  have hnorm : ((Algebra.norm ℤ x : ℤ) : ℚ) = (Algebra.leftMulMatrix b (x : K)).det := by",
        "    rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det b]",
        "  rw [Matrix.det_fin_three, m00, m01, m02, m10, m11, m12, m20, m21, m22] at hnorm",
        "  apply Int.cast_injective (α := ℚ); push_cast; linear_combination hnorm",
        "",
    ])

    if idx == 2:
        lines.extend([
            "theorem eight_mul_norm_omega (c0 c1 c2 : ℤ) :",
            "    8 * Algebra.norm ℤ ((c0 : 𝓞 K) + (c1 : 𝓞 K) * θ + (c2 : 𝓞 K) * ω hmin) =",
            f"      Algebra.norm ℤ (((2 * c0 + ({w0}) * c2 : ℤ) : 𝓞 K) + ((2 * c1 + ({w1}) * c2 : ℤ) : 𝓞 K) * θ + (c2 : 𝓞 K) * θ ^ 2) := by",
            "  have h2n : Algebra.norm ℤ (2 : 𝓞 K) = 8 := by",
            "    have h : (2 : 𝓞 K) = ((2 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * θ + ((0 : ℤ) : 𝓞 K) * θ ^ 2 := by push_cast; ring",
            "    rw [h, norm_coords hmin hgen]; norm_num",
            "  rw [← h2n, ← map_mul]",
            "  congr 1",
            "  have h2w := two_mul_ω hmin",
            "  push_cast; linear_combination (c2 : 𝓞 K) * h2w",
            "",
        ])

    def emit_norm_thm(name: str, coords: Tuple[int, int, int], expected: int) -> None:
        c0, c1, c2 = coords
        expr = _emit_ok_elem(coords, idx, "θ", "(ω hmin)")
        lines.append(f"theorem {name} : Algebra.norm ℤ ({expr}) = {expected} := by")
        if idx == 1:
            lines.append(f"  have h : {expr} = (({c0} : ℤ) : 𝓞 K) + (({c1} : ℤ) : 𝓞 K) * θ + (({c2} : ℤ) : 𝓞 K) * θ ^ 2 := by push_cast; ring")
            lines.append("  rw [h, norm_coords hmin hgen]; norm_num")
        else:
            lines.append(f"  have h : {expr} = (({c0} : ℤ) : 𝓞 K) + (({c1} : ℤ) : 𝓞 K) * θ + (({c2} : ℤ) : 𝓞 K) * ω hmin := by push_cast; ring")
            lines.append("  have h8 := eight_mul_norm_omega hmin hgen " + f"({c0}) ({c1}) ({c2})")
            lines.append("  rw [← h, norm_coords hmin hgen] at h8")
            lines.append("  linarith")
        lines.append("")

    # Primes above 2
    two_info = data["two_info"]
    split2 = two_info["split2"]
    if h == 3:
        b_c = tuple(two_info["beta"])
        g_c = tuple(two_info["gamma"])
        b_expr = _emit_ok_elem(b_c, 1)
        g_expr = _emit_ok_elem(g_c, 1)
        b_pol = sum(b_c[i] * pari("x") ** i for i in range(3))
        g_pol = sum(g_c[i] * pari("x") ** i for i in range(3))
        emit_norm_thm("norm_gamma2", g_c, two_info["norm_gamma"])
        lines.extend([
            f"theorem beta2_cube_eq : ({b_expr}) ^ 3 = 2 * ({g_expr}) := by",
            *prove_ok_eq(f"({b_expr}) ^ 3", f"2 * ({g_expr})", b_pol ** 3, 2 * g_pol),
            "",
            "theorem prime_above_two_spec :",
            "    (∀ P : Ideal (𝓞 K), P.IsPrime → (2 : 𝓞 K) ∈ P → P ^ 3 = Ideal.span {(2 : 𝓞 K)} ∧ P.absNorm = 2) ∧",
            "    (∀ P Q : Ideal (𝓞 K), P.IsPrime → Q.IsPrime → (2 : 𝓞 K) ∈ P → (2 : 𝓞 K) ∈ Q → P = Q) :=",
            f"  unique_prime_above_two_pow_three_eq_span_two (finrank_eq_three hmin hgen) (beta2_cube_eq hmin)",
            "    (by rw [norm_gamma2 hmin hgen]; decide)",
            "",
        ])
    else:
        p2_gens = two_info["gens"]
        for i, pg in enumerate(p2_gens):
            emit_norm_thm(f"norm_p2_{i}", pg["coords"], pg["norm"])
            p_expr = _emit_ok_elem(pg["coords"], idx, "θ", "(ω hmin)")
            lines.extend([
                f"theorem absNorm_span_p2_{i} : (Ideal.span {{{p_expr}}} : Ideal (𝓞 K)).absNorm = {abs(pg['norm'])} := by",
                f"  rw [Ideal.absNorm_span_singleton, norm_p2_{i} hmin hgen]; norm_num",
                "",
            ])
            if pg["f"] == 1:
                lines.extend([
                    f"theorem isMaximal_span_p2_{i} : (Ideal.span {{{p_expr}}} : Ideal (𝓞 K)).IsMaximal :=",
                    f"  isMaximal_of_absNorm_prime Nat.prime_two (absNorm_span_p2_{i} hmin hgen)",
                    "",
                ])
            else:
                # f == 2, N == 4 (307b1, idx == 1): quotient is F_4 (same 30-line proof as Cubic139!)
                assert idx == 1 and len(p2_gens) == 2
                # Find 3 nonzero elements {1, θ, θ + 1} with norms not divisible by 4!
                # Check norms of θ and θ + 1:
                nm_th = _norm_of_pol(pari("x"), f_red)
                nm_th1 = _norm_of_pol(pari("x + 1"), f_red)
                assert nm_th % 4 != 0 and nm_th1 % 4 != 0
                # Check quotient relation in F_4: p2_expr = θ^2 + a*θ + b -> θ*(θ + 1) = 1 mod (2, p2_expr)
                p1_expr = _emit_ok_elem(p2_gens[1 - i]["coords"], 1)
                u_c = two_info["u_two_coords"]
                ui_c = two_info["u_two_inv_coords"]
                u_expr = _emit_ok_elem(u_c, 1)
                ui_expr = _emit_ok_elem(ui_c, 1)
                prod_pol = p2_gens[0]["pol"] ** p2_gens[0]["e"] * p2_gens[1]["pol"] ** p2_gens[1]["e"]
                u_pol = prod_pol / 2
                ui_pol = _inv_pol_mod(u_pol, f_red)
                emit_norm_thm("norm_theta", (0, 1, 0), nm_th)
                emit_norm_thm("norm_theta_add_one", (1, 1, 0), nm_th1)
                # Write q θ * (q θ + 1) - 1 = p2_expr + (c1*θ + c0) * 2
                c0_p, c1_p, c2_p = pg["coords"]
                assert c2_p == 1 and c1_p % 2 == 1 and c0_p % 2 == 1
                k1 = (1 - c1_p) // 2
                k0 = (-1 - c0_p) // 2
                lines.extend([
                    f"theorem isMaximal_span_p2_{i} : (Ideal.span {{{p_expr}}} : Ideal (𝓞 K)).IsMaximal := by",
                    "  classical",
                    f"  set P : Ideal (𝓞 K) := Ideal.span {{{p_expr}}}",
                    f"  have hN : P.absNorm = 4 := absNorm_span_p2_{i} hmin hgen",
                    "  have h2P : (2 : 𝓞 K) ∈ P := by",
                    f"    have hfac : ({ui_expr}) * (({p1_expr}) * ({p_expr})) = (2 : 𝓞 K) := by",
                    *prove_ok_eq(f"({ui_expr}) * (({p1_expr}) * ({p_expr}))", "2", ui_pol * p2_gens[1 - i]["pol"] * pg["pol"], pari(2), "      "),
                    "    rw [← hfac]; exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))",
                    "  have hnot_dvd4 : ∀ x : 𝓞 K, x ∈ P → (4 : ℤ) ∣ Algebra.norm ℤ x := fun x hx ↦ by",
                    f"    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx; rw [hc, map_mul, norm_p2_{i} hmin hgen]; exact dvd_mul_right 4 _",
                    "  have h1_not : (1 : 𝓞 K) ∉ P := fun h ↦ by have := hnot_dvd4 1 h; rw [map_one] at this; norm_num at this",
                    "  have hθ_not : θ ∉ P := fun h ↦ by have := hnot_dvd4 θ h; rw [norm_theta hmin hgen] at this; norm_num at this",
                    "  have hθ1_not : θ + 1 ∉ P := fun h ↦ by have := hnot_dvd4 (θ + 1) h; rw [norm_theta_add_one hmin hgen] at this; norm_num at this",
                    "  let q := Ideal.Quotient.mk P",
                    "  have hq2 : (2 : 𝓞 K ⧸ P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2P",
                    "  have h10 : (1 : 𝓞 K ⧸ P) ≠ 0 := fun h ↦ h1_not (Ideal.Quotient.eq_zero_iff_mem.mp h)",
                    "  have ht0 : q θ ≠ 0 := fun h ↦ hθ_not (Ideal.Quotient.eq_zero_iff_mem.mp h)",
                    "  have ht1 : q θ ≠ 1 := fun h ↦ hθ1_not (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_add, map_one, h]; linear_combination hq2))",
                    "  have htp0 : q θ + 1 ≠ 0 := fun h ↦ hθ1_not (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [map_add, map_one] using h))",
                    "  have htp1 : q θ + 1 ≠ 1 := fun h ↦ ht0 (by linear_combination h)",
                    "  have htpt : q θ + 1 ≠ q θ := fun h ↦ h10 (by linear_combination h)",
                    "  have hcard : Nat.card (𝓞 K ⧸ P) = 4 := by have ha := Ideal.absNorm_apply P; rw [hN] at ha; exact ha.symm",
                    "  have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)",
                    "  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _",
                    "  have hfc : Fintype.card (𝓞 K ⧸ P) = 4 := by rwa [← Nat.card_eq_fintype_card]",
                    "  let s : Finset (𝓞 K ⧸ P) := {0, 1, q θ, q θ + 1}",
                    "  have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by",
                    "    rw [Finset.card_insert_of_notMem (by simp [h10.symm, ht0.symm, htp0.symm]),",
                    "      Finset.card_insert_of_notMem (by simp [ht1.symm, htp1.symm]), Finset.card_pair htpt.symm, hfc])",
                    f"  have hrel : {_fmt_lin3(c0_p, c1_p, 1, 'q θ', 'q θ ^ 2')} = 0 := by",
                    f"    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl : {p_expr} ∈ P)",
                    "    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] using h",
                    f"  have hinv : q θ * (q θ + 1) = 1 := by linear_combination hrel + (({k1}) * q θ + ({k0})) * hq2",
                    "  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]",
                    "  refine ⟨⟨0, 1, h10.symm⟩, mul_comm, fun {x} hx ↦ ?_⟩",
                    "  have hmem : x ∈ s := by rw [hs_univ]; exact Finset.mem_univ x",
                    "  simp only [s, Finset.mem_insert, Finset.mem_singleton] at hmem",
                    "  rcases hmem with rfl | rfl | rfl | rfl",
                    "  · exact absurd rfl hx",
                    "  · exact ⟨1, mul_one 1⟩",
                    "  · exact ⟨q θ + 1, hinv⟩",
                    "  · exact ⟨q θ, by rw [mul_comm]; exact hinv⟩",
                    "",
                ])

        # Pairwise distinctness of primes above 2
        for (i, j), wit in two_info["diff_wits"].items():
            pi_e = _emit_ok_elem(p2_gens[i]["coords"], idx, "θ", "(ω hmin)")
            pj_e = _emit_ok_elem(p2_gens[j]["coords"], idx, "θ", "(ω hmin)")
            lines.append(f"theorem span_p2_{i}_ne_span_p2_{j} : (Ideal.span {{{pi_e}}} : Ideal (𝓞 K)) ≠ Ideal.span {{{pj_e}}} := by")
            if wit[0] == "norm":
                lines.append(f"  intro h; have h1 := absNorm_span_p2_{i} hmin hgen; have h2 := absNorm_span_p2_{j} hmin hgen; rw [h] at h1; omega")
            else:
                _, cc, c_pol, d_pol, d_coords, nm_d = wit
                c_e = _emit_ok_elem(cc, idx, "θ", "(ω hmin)")
                d_e = _emit_ok_elem(d_coords, idx, "θ", "(ω hmin)")
                comb_e = f"({pi_e}) + ({c_e}) * ({pj_e})"
                lines.append("  intro heq")
                lines.append(f"  have hmem : {comb_e} ∈ (Ideal.span {{{pi_e}}} : Ideal (𝓞 K)) := by")
                lines.append(f"    have hj : ({pj_e}) ∈ (Ideal.span {{{pi_e}}} : Ideal (𝓞 K)) := by rw [heq]; exact Ideal.subset_span rfl")
                lines.append(f"    exact Ideal.add_mem _ (Ideal.subset_span rfl) (Ideal.mul_mem_left _ ({c_e}) hj)")
                lines.append("  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem")
                lines.append(f"  have hd_eq : {comb_e} = {d_e} := by")
                for ln in prove_ok_eq(comb_e, d_e, p2_gens[i]["pol"] + c_pol * p2_gens[j]["pol"], d_pol):
                    lines.append("  " + ln)
                lines.append(f"  have hN : Algebra.norm ℤ ({comb_e}) = {nm_d} := by")
                lines.append("    rw [hd_eq]")
                if idx == 1:
                    lines.append(f"    have h : {d_e} = (({d_coords[0]} : ℤ) : 𝓞 K) + (({d_coords[1]} : ℤ) : 𝓞 K) * θ + (({d_coords[2]} : ℤ) : 𝓞 K) * θ ^ 2 := by push_cast; ring")
                    lines.append("    rw [h, norm_coords hmin hgen]; norm_num")
                else:
                    lines.append(f"    have h : {d_e} = (({d_coords[0]} : ℤ) : 𝓞 K) + (({d_coords[1]} : ℤ) : 𝓞 K) * θ + (({d_coords[2]} : ℤ) : 𝓞 K) * ω hmin := by push_cast; ring")
                    lines.append(f"    have h8 := eight_mul_norm_omega hmin hgen ({d_coords[0]}) ({d_coords[1]}) ({d_coords[2]})")
                    lines.append("    rw [← h] at h8; linarith")
                lines.append(f"  rw [hc, map_mul, norm_p2_{i} hmin hgen] at hN; omega")
            lines.append("")

        # Factorization of 2: prod p2_i^{e_i} = 2 * u_two
        u_expr = _emit_ok_elem(two_info["u_two_coords"], idx, "θ", "(ω hmin)")
        prod_expr_parts = []
        prod_pol = pari(1)
        for pg in p2_gens:
            pe = _emit_ok_elem(pg["coords"], idx, "θ", "(ω hmin)")
            prod_expr_parts.append(f"({pe}) ^ {pg['e']}" if pg["e"] > 1 else f"({pe})")
            prod_pol = pari.lift(pari.Mod(prod_pol * (pg["pol"] ** pg["e"]), f_red))
        prod_expr = " * ".join(prod_expr_parts)
        u_pol = prod_pol / 2
        ui_expr = _emit_ok_elem(two_info["u_two_inv_coords"], idx, "θ", "(ω hmin)")
        ui_pol = _inv_pol_mod(u_pol, f_red)
        lines.extend([
            f"theorem prod_p2_eq_two_mul : {prod_expr} = (2 : 𝓞 K) * ({u_expr}) := by",
            *prove_ok_eq(prod_expr, f"2 * ({u_expr})", prod_pol, 2 * u_pol),
            "",
            f"theorem two_eq_mul_prod_p2 : (2 : 𝓞 K) = ({ui_expr}) * ({prod_expr}) := by",
            *prove_ok_eq("2", f"({ui_expr}) * ({prod_expr})", pari(2), ui_pol * prod_pol),
            "",
        ])
        # eq_span_p2_of_two_mem
        disj_str = " ∨ ".join(
            f"P = Ideal.span {{{_emit_ok_elem(pg['coords'], idx, 'θ', '(ω hmin)')}}}"
            for pg in p2_gens
        )
        lines.extend([
            f"theorem eq_primesAboveTwo_of_two_mem {{P : Ideal (𝓞 K)}} (hP : P.IsPrime) (h2 : (2 : 𝓞 K) ∈ P) :",
            f"    {disj_str} := by",
            f"  have hprod : {prod_expr} ∈ P := by rw [prod_p2_eq_two_mul hmin]; exact Ideal.mul_mem_right _ _ h2",
        ])
        if len(p2_gens) == 1:
            e0 = p2_gens[0]["e"]
            lines.append(f"  have h0 := hP.mem_of_pow_mem {e0} hprod" if e0 > 1 else "  have h0 := hprod")
            lines.append("  exact ((isMaximal_span_p2_0 hmin hgen).eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr h0)).symm")
        elif len(p2_gens) == 2:
            e0, e1 = p2_gens[0]["e"], p2_gens[1]["e"]
            lines.append("  rcases hP.mem_or_mem hprod with h0 | h1")
            lines.append(f"  · left; exact ((isMaximal_span_p2_0 hmin hgen).eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr ({f'hP.mem_of_pow_mem {e0} h0' if e0 > 1 else 'h0'}))).symm")
            lines.append(f"  · right; exact ((isMaximal_span_p2_1 hmin hgen).eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr ({f'hP.mem_of_pow_mem {e1} h1' if e1 > 1 else 'h1'}))).symm")
        else:
            # 3 primes, all e = 1
            lines.extend([
                "  rcases hP.mem_or_mem hprod with h01 | h2'",
                "  · rcases hP.mem_or_mem h01 with h0 | h1",
                "    · left; exact ((isMaximal_span_p2_0 hmin hgen).eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr h0)).symm",
                "    · right; left; exact ((isMaximal_span_p2_1 hmin hgen).eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr h1)).symm",
                "  · right; right; exact ((isMaximal_span_p2_2 hmin hgen).eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr h2')).symm",
            ])
        lines.append("")

        # odd_norm_of_notMem_primesAboveTwo
        hyps = " ".join(
            f"(h{i} : x ∉ (Ideal.span {{{_emit_ok_elem(pg['coords'], idx, 'θ', '(ω hmin)')}}} : Ideal (𝓞 K)))"
            for i, pg in enumerate(p2_gens)
        )
        set_els = ", ".join(
            f"(Ideal.span {{{_emit_ok_elem(pg['coords'], idx, 'θ', '(ω hmin)')}}} : Ideal (𝓞 K))"
            for pg in p2_gens
        )
        lines.extend([
            f"theorem odd_norm_of_notMem_primesAboveTwo {{x : 𝓞 K}} {hyps} : Odd (Algebra.norm ℤ x) := by",
            f"  refine odd_norm_of_notMem_primesAboveTwo_set (S := {{{set_els}}}) (fun P hP h2 ↦ ?_) (fun P hmem ↦ ?_)",
            "  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using eq_primesAboveTwo_of_two_mem hmin hgen hP.isPrime h2",
            "  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem",
        ])
        if len(p2_gens) == 1:
            lines.append("    subst hmem; exact h0")
        elif len(p2_gens) == 2:
            lines.append("    rcases hmem with rfl | rfl; exacts [h0, h1]")
        else:
            lines.append("    rcases hmem with rfl | rfl | rfl; exacts [h0, h1, h2]")
        lines.append("")

    # Odd prime helper lemmas (norms for generators / cubes)
    for op in data["odd_primes_info"]:
        p = op["p"]
        if op["kind"] == "split_h1":
            for j, rg in enumerate(op["root_gens"]):
                emit_norm_thm(f"norm_q{p}_{j}", rg["coords"], rg["norm"])
                q_e = _emit_ok_elem(rg["coords"], idx, "θ", "(ω hmin)")
                lines.extend([
                    f"private theorem isMaximal_span_q{p}_{j} : (Ideal.span {{{q_e}}} : Ideal (𝓞 K)).IsMaximal :=",
                    f"  isMaximal_of_absNorm_prime (by norm_num : Nat.Prime {p})",
                    f"    (by rw [Ideal.absNorm_span_singleton, norm_q{p}_{j} hmin hgen]; norm_num)",
                    "",
                ])
            if op["deg2"] is not None:
                d2 = op["deg2"]
                emit_norm_thm(f"norm_q{p}_deg2", d2["coords"], d2["norm"])
        elif op["kind"] == "split_h3":
            for j, rc in enumerate(op["root_cubes"]):
                emit_norm_thm(f"norm_a{p}_{j}", tuple(rc["alpha_coords"]), rc["norm"])
            if op["deg2_cube"] is not None:
                d2 = op["deg2_cube"]
                emit_norm_thm(f"norm_a{p}_deg2", tuple(d2["alpha_coords"]), d2["norm"])

    # Class group theorem!
    # Tight upper bound on sqrt(|disc_L|) and (4/pi)^r2 * (2/9) * sqrt(|disc_L|) < M_mink + 1
    sq_num = math.floor(math.sqrt(abs(disc_L)) * 100) + 1
    assert (sq_num / 100) ** 2 > abs(disc_L)
    if r2 == 1:
        assert (1274 / 1000) * (2 / 9) * (sq_num / 100) < M_mink + 1, "Tighten pi/sqrt bound!"
    else:
        assert (2 / 9) * (sq_num / 100) < M_mink + 1

    if h == 1:
        lines.extend([
            "theorem isPrincipalIdealRing : IsPrincipalIdealRing (𝓞 K) := by",
            "  apply _root_.NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime",
        ])
    else:
        lines.extend([
            "theorem classGroup_pow_three_eq_one (C : ClassGroup (𝓞 K)) : C ^ 3 = 1 := by",
            "  refine classGroup_pow_eq_one_of_isPrincipal_pow_of_norm_le_of_isPrime 3 ?_ C",
        ])

    lines.append("  intro I hP hI")
    if disc_L < 0:
        lines.extend([
            "  have hd := discr_neg_and_ge hmin hgen",
            f"  have hs : Real.sqrt |(discr K : ℝ)| < {sq_num} / 100 := by",
            "    apply (Real.sqrt_lt (by positivity) (by norm_num)).mpr",
            "    rw [abs_of_neg (by exact_mod_cast hd.1)]",
            f"    have hd' : ({disc_L} : ℝ) ≤ (discr K : ℝ) := by exact_mod_cast hd.2",
            "    norm_num; linarith",
            "  have hπ : 4 / Real.pi < 1274 / 1000 := by rw [div_lt_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d2]",
            "  rw [nrComplexPlaces_eq_one hmin hgen, finrank_eq_three hmin hgen] at hI",
            "  norm_num at hI",
            f"  have hlt : ((I : Ideal (𝓞 K)).absNorm : ℝ) < {M_mink + 1} := by",
            f"    have h1 : 4 / Real.pi * (2 / 9 * Real.sqrt |(discr K : ℝ)|) < 1274 / 1000 * (2 / 9 * ({sq_num} / 100)) :=",
            "      mul_lt_mul' hπ.le (by linarith) (by positivity) (by norm_num)",
            "    linarith",
        ])
    else:
        lines.extend([
            "  have hd := discr_pos_and_le hmin hgen",
            f"  have hs : Real.sqrt |(discr K : ℝ)| < {sq_num} / 100 := by",
            "    apply (Real.sqrt_lt (by positivity) (by norm_num)).mpr",
            "    rw [abs_of_pos (by exact_mod_cast hd.1)]",
            f"    have hd' : (discr K : ℝ) ≤ {disc_L} := by exact_mod_cast hd.2",
            "    norm_num; linarith",
            "  rw [nrComplexPlaces_eq_zero hmin hgen, finrank_eq_three hmin hgen] at hI",
            "  norm_num at hI",
            f"  have hlt : ((I : Ideal (𝓞 K)).absNorm : ℝ) < {M_mink + 1} := by nlinarith",
        ])

    lines.extend([
        f"  have hN : (I : Ideal (𝓞 K)).absNorm ≤ {M_mink} := by",
        f"    have : (I : Ideal (𝓞 K)).absNorm < {M_mink + 1} := by exact_mod_cast hlt",
        "    omega",
        "  have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I",
        "  have hmax : (I : Ideal (𝓞 K)).IsMaximal := hP.isMaximal hne",
        "  have hpp := TauTrack.S51.isPrimePow_absNorm hne",
        "  have hmem := Ideal.absNorm_mem (I : Ideal (𝓞 K))",
        "  have htwo : (2 : 𝓞 K) ∈ (I : Ideal (𝓞 K)) → " + (
            "Submodule.IsPrincipal (I : Ideal (𝓞 K))" if h == 1 else "Submodule.IsPrincipal ((I : Ideal (𝓞 K)) ^ 3)"
        ) + " := fun h2 ↦ by",
    ])
    if h == 3:
        lines.extend([
            "    rw [(prime_above_two_spec hmin hgen).1 _ hP h2 |>.1]",
            "    exact ⟨⟨2, rfl⟩⟩",
        ])
    else:
        p2_gens = two_info["gens"]
        if len(p2_gens) == 1:
            e0 = _emit_ok_elem(p2_gens[0]["coords"], idx, "θ", "(ω hmin)")
            lines.append(f"    rw [eq_primesAboveTwo_of_two_mem hmin hgen hP h2]; exact ⟨⟨{e0}, rfl⟩⟩")
        elif len(p2_gens) == 2:
            e0 = _emit_ok_elem(p2_gens[0]["coords"], idx, "θ", "(ω hmin)")
            e1 = _emit_ok_elem(p2_gens[1]["coords"], idx, "θ", "(ω hmin)")
            lines.append("    rcases eq_primesAboveTwo_of_two_mem hmin hgen hP h2 with heq | heq")
            lines.append(f"    · rw [heq]; exact ⟨⟨{e0}, rfl⟩⟩")
            lines.append(f"    · rw [heq]; exact ⟨⟨{e1}, rfl⟩⟩")
        else:
            e0 = _emit_ok_elem(p2_gens[0]["coords"], idx, "θ", "(ω hmin)")
            e1 = _emit_ok_elem(p2_gens[1]["coords"], idx, "θ", "(ω hmin)")
            e2 = _emit_ok_elem(p2_gens[2]["coords"], idx, "θ", "(ω hmin)")
            lines.append("    rcases eq_primesAboveTwo_of_two_mem hmin hgen hP h2 with heq | heq | heq")
            lines.append(f"    · rw [heq]; exact ⟨⟨{e0}, rfl⟩⟩")
            lines.append(f"    · rw [heq]; exact ⟨⟨{e1}, rfl⟩⟩")
            lines.append(f"    · rw [heq]; exact ⟨⟨{e2}, rfl⟩⟩")

    op_by_p = {op["p"]: op for op in data["odd_primes_info"]}
    lines.extend([
        "  generalize hn : (I : Ideal (𝓞 K)).absNorm = n at hN hpp hmem",
        "  have hn2 : 2 ≤ n := hpp.two_le",
        "  interval_cases n",
    ])
    for n_val in range(2, M_mink + 1):
        # Classify n_val:
        if n_val in (2, 4, 8):
            k_pow = {2: 1, 4: 2, 8: 3}[n_val]
            if k_pow == 1:
                lines.append("  · exact htwo (by exact_mod_cast hmem)")
            else:
                lines.append(f"  · exact htwo (hP.mem_of_pow_mem {k_pow} (by simpa [show ({n_val} : 𝓞 K) = 2 ^ {k_pow} by norm_num] using hmem))")
        elif n_val in op_by_p:
            op = op_by_p[n_val]
            p = n_val
            if op["kind"] == "inert":
                lines.extend([
                    f"  · have hp : Nat.Prime {p} := by norm_num",
                    f"    obtain ⟨e, z, hze, -⟩ := exists_zmod_sub_mem_of_absNorm_prime θ hp hn",
                    f"    have hzr : {_fmt_int_poly([g0, g1, g2, 1], 'z')} = 0 := by",
                    "      have h0 := congrArg (fun x ↦ e (Ideal.Quotient.mk _ x)) (generator_eq hmin)",
                    "      simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, hze] using h0",
                    "    exfalso; revert z hzr; decide",
                ])
            elif op["kind"] == "split_h1":
                roots = op["roots"]
                rgs = op["root_gens"]
                disj_z = " ∨ ".join(f"z = {r}" for r in roots)
                lines.extend([
                    f"  · have hp : Nat.Prime {p} := by norm_num",
                    f"    obtain ⟨e, z, hze, hzm⟩ := exists_zmod_sub_mem_of_absNorm_prime θ hp hn",
                    f"    have hzr : {_fmt_int_poly([g0, g1, g2, 1], 'z')} = 0 := by",
                    "      have h0 := congrArg (fun x ↦ e (Ideal.Quotient.mk _ x)) (generator_eq hmin)",
                    "      simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, hze] using h0",
                    f"    have hzc : {disj_z} := (by decide : ∀ w : ZMod {p}, {_fmt_int_poly([g0, g1, g2, 1], 'w')} = 0 → {' ∨ '.join(f'w = {r}' for r in roots)}) z hzr",
                    f"    have hpmem : ({p} : 𝓞 K) ∈ (I : Ideal (𝓞 K)) := by exact_mod_cast hmem",
                ])
                if len(rgs) > 1:
                    r_vars = " | ".join("rfl" for _ in rgs)
                    lines.append(f"    rcases hzc with {r_vars}")
                else:
                    lines.append("    subst hzc")
                for j, rg in enumerate(rgs):
                    ind = "      " if len(rgs) > 1 else "    "
                    if len(rgs) > 1:
                        lines.append("    ·")
                    r = rg["r"]
                    q_e = _emit_ok_elem(rg["coords"], idx, "θ", "(ω hmin)")
                    neg_q_str = _fmt_int_poly(rg["neg_q"], "θ")
                    rem_p = rg["rem_div_p"]
                    lines.append(f"{ind}have hz_mem : (({r} : ℤ) : 𝓞 K) - θ ∈ (I : Ideal (𝓞 K)) := by")
                    lines.append(f"{ind}  have hval : (({r} : ZMod {p}).val : ℤ) = {r} := by decide")
                    lines.append(f"{ind}  rw [hval] at hzm; exact_mod_cast hzm")
                    if idx == 1:
                        lines.append(f"{ind}have hqmem : {q_e} ∈ (I : Ideal (𝓞 K)) := by")
                        lines.append(f"{ind}  have hlin : {q_e} = ((({r} : ℤ) : 𝓞 K) - θ) * ({neg_q_str}) + (({rem_p} : ℤ) : 𝓞 K) * ({p} : 𝓞 K) := by push_cast; ring")
                        lines.append(f"{ind}  rw [hlin]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hz_mem) (Ideal.mul_mem_left _ _ hpmem)")
                    else:
                        lines.append(f"{ind}have h2qmem : (2 : 𝓞 K) * ({q_e}) ∈ (I : Ideal (𝓞 K)) := by")
                        lines.append(f"{ind}  have hlin : (2 : 𝓞 K) * ({q_e}) = ((({r} : ℤ) : 𝓞 K) - θ) * ({neg_q_str}) + (({rem_p} : ℤ) : 𝓞 K) * ({p} : 𝓞 K) := by")
                        lines.append(f"{ind}    have h2w := two_mul_ω hmin; push_cast; linear_combination ({rg['coords'][2]} : 𝓞 K) * h2w")
                        lines.append(f"{ind}  rw [hlin]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hz_mem) (Ideal.mul_mem_left _ _ hpmem)")
                        lines.append(f"{ind}have h2not : (2 : 𝓞 K) ∉ (I : Ideal (𝓞 K)) := fun h2i ↦ by")
                        lines.append(f"{ind}  have h1 : (1 : 𝓞 K) ∈ (I : Ideal (𝓞 K)) := by")
                        lines.append(f"{ind}    have hbez : (1 : 𝓞 K) = ({p} : 𝓞 K) - ({(p - 1) // 2} : 𝓞 K) * (2 : 𝓞 K) := by norm_num")
                        lines.append(f"{ind}    rw [hbez]; exact Ideal.sub_mem _ hpmem (Ideal.mul_mem_left _ _ h2i)")
                        lines.append(f"{ind}  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)")
                        lines.append(f"{ind}have hqmem : {q_e} ∈ (I : Ideal (𝓞 K)) := (hP.mem_or_mem h2qmem).resolve_left h2not")
                    lines.append(f"{ind}have heq : (I : Ideal (𝓞 K)) = Ideal.span {{{q_e}}} := ((isMaximal_span_q{p}_{j} hmin hgen).eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hqmem)).symm")
                    lines.append(f"{ind}rw [heq]; exact ⟨⟨{q_e}, rfl⟩⟩")
            elif op["kind"] == "split_h3":
                roots = op["roots"]
                rcs = op["root_cubes"]
                disj_z = " ∨ ".join(f"z = {r}" for r in roots)
                lines.extend([
                    f"  · have hp : Nat.Prime {p} := by norm_num",
                    f"    obtain ⟨e, z, hze, hzm⟩ := exists_zmod_sub_mem_of_absNorm_prime θ hp hn",
                    f"    have hzr : {_fmt_int_poly([g0, g1, g2, 1], 'z')} = 0 := by",
                    "      have h0 := congrArg (fun x ↦ e (Ideal.Quotient.mk _ x)) (generator_eq hmin)",
                    "      simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, hze] using h0",
                    f"    have hzc : {disj_z} := (by decide : ∀ w : ZMod {p}, {_fmt_int_poly([g0, g1, g2, 1], 'w')} = 0 → {' ∨ '.join(f'w = {r}' for r in roots)}) z hzr",
                    f"    have hpmem : ({p} : 𝓞 K) ∈ (I : Ideal (𝓞 K)) := by exact_mod_cast hmem",
                ])
                if len(rcs) > 1:
                    lines.append("    rcases hzc with " + " | ".join("rfl" for _ in rcs))
                else:
                    lines.append("    subst hzc")
                for j, rc in enumerate(rcs):
                    ind = "      " if len(rcs) > 1 else "    "
                    if len(rcs) > 1:
                        lines.append("    ·")
                    r = rc["r"]
                    a_e = _emit_ok_elem(tuple(rc["alpha_coords"]), 1)
                    a_pol = sum(rc["alpha_coords"][t] * pari("x") ** t for t in range(3))
                    comb_parts = []
                    comb_pol = pari(0)
                    for k_c, j_c, coeff in rc["comb"]:
                        pf = f"({p} : 𝓞 K) ^ {3 - k_c}" if (3 - k_c) > 0 else "1"
                        ff = f"((({r} : ℤ) : 𝓞 K) - θ) ^ {k_c}" if k_c > 0 else "1"
                        xf = f"θ ^ {j_c}" if j_c > 0 else "1"
                        comb_parts.append(f"(({coeff} : ℤ) : 𝓞 K) * ({xf}) * ({pf}) * ({ff})")
                        comb_pol += coeff * (pari("x") ** j_c) * (p ** (3 - k_c)) * (pari(f"{r} - x") ** k_c)
                    comb_expr = " + ".join(comb_parts)
                    lines.append(f"{ind}have hz_mem : (({r} : ℤ) : 𝓞 K) - θ ∈ (I : Ideal (𝓞 K)) := by")
                    lines.append(f"{ind}  have hval : (({r} : ZMod {p}).val : ℤ) = {r} := by decide")
                    lines.append(f"{ind}  rw [hval] at hzm; exact_mod_cast hzm")
                    lines.append(f"{ind}have hamem : {a_e} ∈ (I : Ideal (𝓞 K)) ^ 3 := by")
                    lines.append(f"{ind}  have hcomb : {a_e} = {comb_expr} := by")
                    lines.append(f"{ind}    push_cast")
                    q_ints = _poly_div_exact_int(a_pol - comb_pol, f_red)
                    lines.append(f"{ind}    linear_combination ({_fmt_int_poly(q_ints, 'θ')}) * generator_eq hmin" if q_ints != [0] else f"{ind}    ring")
                    lines.append(f"{ind}  rw [hcomb]")
                    lines.append(f"{ind}  have hpow : ∀ (a b : ℕ), a + b = 3 → ({p} : 𝓞 K) ^ a * ((({r} : ℤ) : 𝓞 K) - θ) ^ b ∈ (I : Ideal (𝓞 K)) ^ 3 := fun a b hab ↦ by")
                    lines.append(f"{ind}    rw [← hab, pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hpmem a) (Ideal.pow_mem_pow hz_mem b)")
                    # Sum of terms in I^3
                    lines.append(f"{ind}  repeat' refine Ideal.add_mem _ ?_ ?_")
                    for k_c, j_c, coeff in rc["comb"]:
                        lines.append(f"{ind}  · convert Ideal.mul_mem_left _ ((({coeff} : ℤ) : 𝓞 K) * ({f'θ ^ {j_c}' if j_c > 0 else '1'})) (hpow {3 - k_c} {k_c} rfl) using 1; ring")
                    lines.append(f"{ind}have hspan_ne : (Ideal.span {{{a_e}}} : Ideal (𝓞 K)) ≠ ⊥ := by")
                    lines.append(f"{ind}  intro h0; have hN0 := norm_a{p}_{j} hmin hgen; rw [Ideal.span_singleton_eq_bot.mp h0, map_zero] at hN0; norm_num at hN0")
                    lines.append(f"{ind}have heq : Ideal.span {{{a_e}}} = (I : Ideal (𝓞 K)) ^ 3 :=")
                    lines.append(f"{ind}  eq_of_le_of_absNorm_eq ((Ideal.span_singleton_le_iff_mem _).mpr hamem) hspan_ne")
                    lines.append(f"{ind}    (by rw [Ideal.absNorm_span_singleton, norm_a{p}_{j} hmin hgen, map_pow, hn]; norm_num)")
                    lines.append(f"{ind}rw [← heq]; exact ⟨⟨{a_e}, rfl⟩⟩")
        elif n_val == 9:
            # 9 = 3^2
            op3 = op_by_p[3]
            if op3["kind"] == "inert":
                lines.extend([
                    "  · exfalso",
                    "    refine absNorm_ne_sq_of_no_prime_absNorm Nat.prime_three (finrank_eq_three hmin hgen) (fun Q _ hQ3 ↦ ?_) hP hn",
                    "    obtain ⟨e, z, hze, -⟩ := exists_zmod_sub_mem_of_absNorm_prime θ Nat.prime_three hQ3",
                    f"    have hzr : {_fmt_int_poly([g0, g1, g2, 1], 'z')} = 0 := by",
                    "      have h0 := congrArg (fun x ↦ e (Ideal.Quotient.mk _ x)) (generator_eq hmin)",
                    "      simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, hze] using h0",
                    "    revert z hzr; decide",
                ])
            elif op3["kind"] == "split_h1":
                d2 = op3["deg2"]
                assert d2 is not None
                q1_e = _emit_ok_elem(op3["root_gens"][0]["coords"], idx, "θ", "(ω hmin)")
                q2_e = _emit_ok_elem(d2["coords"], idx, "θ", "(ω hmin)")
                up_e = _emit_ok_elem(d2["u_p_coords"], idx, "θ", "(ω hmin)")
                q1_pol, q2_pol = op3["root_gens"][0]["pol"], d2["pol"]
                up_pol = pari.lift(pari.Mod(q1_pol * q2_pol, f_red)) / 3
                lines.extend([
                    "  · have h3mem : (3 : 𝓞 K) ∈ (I : Ideal (𝓞 K)) :=",
                    "      hP.mem_of_pow_mem 2 (by simpa [show (9 : 𝓞 K) = 3 ^ 2 by norm_num] using hmem)",
                    f"    have hfac : ({q1_e}) * ({q2_e}) = (3 : 𝓞 K) * ({up_e}) := by",
                    *prove_ok_eq(f"({q1_e}) * ({q2_e})", f"3 * ({up_e})", q1_pol * q2_pol, 3 * up_pol, "      "),
                    f"    have hprod : ({q1_e}) * ({q2_e}) ∈ (I : Ideal (𝓞 K)) := by rw [hfac]; exact Ideal.mul_mem_right _ _ h3mem",
                    "    rcases hP.mem_or_mem hprod with h1 | h2'",
                    f"    · have heq := ((isMaximal_span_q3_0 hmin hgen).eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h1)).symm",
                    f"      have h3 : (I : Ideal (𝓞 K)).absNorm = 3 := by rw [heq, Ideal.absNorm_span_singleton, norm_q3_0 hmin hgen]; norm_num",
                    "      omega",
                    f"    · have hne2 : (Ideal.span {{{q2_e}}} : Ideal (𝓞 K)) ≠ ⊥ := by",
                    f"        intro h0; have hN0 := norm_q3_deg2 hmin hgen; rw [Ideal.span_singleton_eq_bot.mp h0, map_zero] at hN0; norm_num at hN0",
                    f"      have heq : Ideal.span {{{q2_e}}} = (I : Ideal (𝓞 K)) :=",
                    f"        eq_of_le_of_absNorm_eq ((Ideal.span_singleton_le_iff_mem _).mpr h2') hne2",
                    f"          (by rw [Ideal.absNorm_span_singleton, norm_q3_deg2 hmin hgen, hn]; norm_num)",
                    f"      rw [← heq]; exact ⟨⟨{q2_e}, rfl⟩⟩",
                ])
            elif op3["kind"] == "split_h3":
                d2 = op3["deg2_cube"]
                assert d2 is not None
                r0 = d2["r0"]
                fp_e = _fmt_int_poly(d2["fp_ints"], "θ")
                dp_e = _fmt_int_poly(d2["diff_p_ints"], "θ")
                rc0 = op3["root_cubes"][0]
                a1_e = _emit_ok_elem(tuple(rc0["alpha_coords"]), 1)
                a1_pol = sum(rc0["alpha_coords"][t] * pari("x") ** t for t in range(3))
                a2_e = _emit_ok_elem(tuple(d2["alpha_coords"]), 1)
                a2_pol = sum(d2["alpha_coords"][t] * pari("x") ** t for t in range(3))
                fp_pol = sum(d2["fp_ints"][t] * pari("x") ** t for t in range(3))
                dp_pol = sum(d2["diff_p_ints"][t] * pari("x") ** t for t in range(3))
                # First: show (θ - r0) * fp_e = -3 * dp_e (since f_red = (x - r0)*fp + 3*dp!)
                comb1_parts = []
                comb1_pol = pari(0)
                for k_c, j_c, coeff in rc0["comb"]:
                    pf = f"(3 : 𝓞 K) ^ {3 - k_c}" if (3 - k_c) > 0 else "1"
                    ff = f"((({r0} : ℤ) : 𝓞 K) - θ) ^ {k_c}" if k_c > 0 else "1"
                    xf = f"θ ^ {j_c}" if j_c > 0 else "1"
                    comb1_parts.append(f"(({coeff} : ℤ) : 𝓞 K) * ({xf}) * ({pf}) * ({ff})")
                    comb1_pol += coeff * (pari("x") ** j_c) * (3 ** (3 - k_c)) * (pari(f"{r0} - x") ** k_c)
                comb2_parts = []
                comb2_pol = pari(0)
                for k_c, j_c, coeff in d2["comb"]:
                    pf = f"(3 : 𝓞 K) ^ {3 - k_c}" if (3 - k_c) > 0 else "1"
                    ff = f"({fp_e}) ^ {k_c}" if k_c > 0 else "1"
                    xf = f"θ ^ {j_c}" if j_c > 0 else "1"
                    comb2_parts.append(f"(({coeff} : ℤ) : 𝓞 K) * ({xf}) * ({pf}) * ({ff})")
                    comb2_pol += coeff * (pari("x") ** j_c) * (3 ** (3 - k_c)) * (fp_pol ** k_c)
                q1_diff = _poly_div_exact_int(a1_pol - comb1_pol, f_red)
                q2_diff = _poly_div_exact_int(a2_pol - comb2_pol, f_red)
                lines.extend([
                    "  · have h3mem : (3 : 𝓞 K) ∈ (I : Ideal (𝓞 K)) :=",
                    "      hP.mem_of_pow_mem 2 (by simpa [show (9 : 𝓞 K) = 3 ^ 2 by norm_num] using hmem)",
                    f"    have hfac : ((({r0} : ℤ) : 𝓞 K) - θ) * ({fp_e}) = (3 : 𝓞 K) * ({dp_e}) := by",
                    "      push_cast",
                    "      linear_combination -(generator_eq hmin)",
                    f"    have hprod : ((({r0} : ℤ) : 𝓞 K) - θ) * ({fp_e}) ∈ (I : Ideal (𝓞 K)) := by rw [hfac]; exact Ideal.mul_mem_right _ _ h3mem",
                    "    rcases hP.mem_or_mem hprod with hlin | hquad",
                    f"    · exfalso",
                    f"      have ha1mem : {a1_e} ∈ (I : Ideal (𝓞 K)) ^ 3 := by",
                    f"        have hcomb : {a1_e} = {' + '.join(comb1_parts)} := by",
                    "          push_cast",
                    f"          linear_combination ({_fmt_int_poly(q1_diff, 'θ')}) * generator_eq hmin" if q1_diff != [0] else "          ring",
                    "        rw [hcomb]",
                    f"        have hpow : ∀ (a b : ℕ), a + b = 3 → (3 : 𝓞 K) ^ a * ((({r0} : ℤ) : 𝓞 K) - θ) ^ b ∈ (I : Ideal (𝓞 K)) ^ 3 := fun a b hab ↦ by",
                    "          rw [← hab, pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h3mem a) (Ideal.pow_mem_pow hlin b)",
                    "        repeat' refine Ideal.add_mem _ ?_ ?_",
                    *[
                        f"        · convert Ideal.mul_mem_left _ ((({coeff} : ℤ) : 𝓞 K) * ({f'θ ^ {j_c}' if j_c > 0 else '1'})) (hpow {3 - k_c} {k_c} rfl) using 1; ring"
                        for k_c, j_c, coeff in rc0["comb"]
                    ],
                    f"      have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr ha1mem)",
                    f"      rw [Ideal.absNorm_span_singleton, norm_a3_0 hmin hgen, map_pow, hn] at hdvd; norm_num at hdvd",
                    f"    · have ha2mem : {a2_e} ∈ (I : Ideal (𝓞 K)) ^ 3 := by",
                    f"        have hcomb : {a2_e} = {' + '.join(comb2_parts)} := by",
                    "          push_cast",
                    f"          linear_combination ({_fmt_int_poly(q2_diff, 'θ')}) * generator_eq hmin" if q2_diff != [0] else "          ring",
                    "        rw [hcomb]",
                    f"        have hpow : ∀ (a b : ℕ), a + b = 3 → (3 : 𝓞 K) ^ a * ({fp_e}) ^ b ∈ (I : Ideal (𝓞 K)) ^ 3 := fun a b hab ↦ by",
                    "          rw [← hab, pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow h3mem a) (Ideal.pow_mem_pow hquad b)",
                    "        repeat' refine Ideal.add_mem _ ?_ ?_",
                    *[
                        f"        · convert Ideal.mul_mem_left _ ((({coeff} : ℤ) : 𝓞 K) * ({f'θ ^ {j_c}' if j_c > 0 else '1'})) (hpow {3 - k_c} {k_c} rfl) using 1; ring"
                        for k_c, j_c, coeff in d2["comb"]
                    ],
                    f"      have hspan_ne : (Ideal.span {{{a2_e}}} : Ideal (𝓞 K)) ≠ ⊥ := by",
                    f"        intro h0; have hN0 := norm_a3_deg2 hmin hgen; rw [Ideal.span_singleton_eq_bot.mp h0, map_zero] at hN0; norm_num at hN0",
                    f"      have heq : Ideal.span {{{a2_e}}} = (I : Ideal (𝓞 K)) ^ 3 :=",
                    f"        eq_of_le_of_absNorm_eq ((Ideal.span_singleton_le_iff_mem _).mpr ha2mem) hspan_ne",
                    f"          (by rw [Ideal.absNorm_span_singleton, norm_a3_deg2 hmin hgen, map_pow, hn]; norm_num)",
                    f"      rw [← heq]; exact ⟨⟨{a2_e}, rfl⟩⟩",
                ])
        else:
            # Composite non-prime-power (6, 10, 12, 14)
            lines.append("  · exact absurd hpp (by decide)")

    lines.append("")
    if h == 1:
        lines.extend([
            "theorem classNumber_eq_one : classNumber K = 1 :=",
            "  classNumber_eq_one_iff.mpr (isPrincipalIdealRing hmin hgen)",
            "",
        ])

    if r2 == 1:
        lines.extend([
            "theorem units_rank_eq_one : NumberField.Units.rank K = 1 := by",
            "  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,",
            "    nrRealPlaces_eq_one hmin hgen, nrComplexPlaces_eq_one hmin hgen]",
            "",
        ])
    else:
        lines.extend([
            "theorem units_rank_eq_two : NumberField.Units.rank K = 2 := by",
            "  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,",
            "    nrRealPlaces_eq_three hmin hgen, nrComplexPlaces_eq_zero hmin hgen]",
            "",
        ])

    lines.extend([
        f"end TauTrack.Level{N}.Cubic{ft}",
        "",
    ])
    out_text = "\n".join(ln for ln in lines if ln is not None)
    p_out = out_dir / f"Cubic{ft}.lean"
    _write(p_out, out_text)
    return p_out


# ---------------------------------------------------------------------------
# 3. Emitter for ShaTwo{tag}.lean
# ---------------------------------------------------------------------------

def emit_shatwo_file(out_dir: Path, data: Dict) -> Path:
    spec: reg.T018Spec = data["spec"]
    N = data["N"]
    tag = data["tag"]
    ft = data["field_tag"]
    a1, a2, a3, a4, a6 = spec.work_ainvs
    b2, b4, b6 = data["b2"], data["b4"], data["b6"]
    disc_E = data["disc_E"]
    g0, g1, g2 = data["g0"], data["g1"], data["g2"]
    g_poly_str = _fmt_int_poly([g0, g1, g2, 1], "X")
    idx = data["idx"]
    r1, r2, h = data["r1"], data["r2"], data["h"]
    w0, w1 = data["w0"], data["w1"]
    f_red = data["f_red"]
    f4 = data["f4"]
    ch_f4 = data["ch_f4"]
    ch_t = data["ch_t"]
    p_irr = data["p_irr"]
    two_info = data["two_info"]
    split2 = two_info["split2"]
    q2_info = data["q2_info"]
    n_q2_roots = q2_info["n_roots"]
    real_info = data["real_info"]
    fus = data["fus"]
    pi_elems = data["pi_elems"]
    classes = data["classes"]

    # Short model Weierstrass invariants: ⟨0, b2/4, 0, b4/2, b6/4⟩
    a2_s = Fraction(b2, 4)
    a4_s = Fraction(b4, 2)
    a6_s = Fraction(b6, 4)
    vc_s = Fraction(-a1, 2)
    vc_t = Fraction(-a3, 2)

    # Helper to format polynomial in T (root of f_short) or tA/tL
    t_of_r_fr = data["t_of_r_fr"]  # t = t_of_r_fr[2]*r^2 + t_of_r_fr[1]*r + t_of_r_fr[0]
    den_t = data["den_t"]
    t_of_r_ints = data["t_of_r_ints"]  # den_t * t = sum t_of_r_ints[i] * r^i
    dr_mult = data["dr_mult"]
    r_of_t_ints = data["r_of_t_ints"]  # dr_mult * r = sum r_of_t_ints[i] * t^i

    def fmt_alg_poly_r(fr_cs: Sequence[Fraction], alg_map: str, r_var: str) -> str:
        """Format fr_cs[2]*r^2 + fr_cs[1]*r + fr_cs[0] in a Q-algebra."""
        terms = []
        for deg in (2, 1, 0):
            q = fr_cs[deg]
            if q == 0:
                continue
            rpow = "" if deg == 0 else (r_var if deg == 1 else f"{r_var} ^ {deg}")
            if q.denominator == 1:
                av = abs(q.numerator)
                if not rpow:
                    body = str(av)
                else:
                    body = rpow if av == 1 else f"{av} * {rpow}"
                terms.append((1 if q.numerator > 0 else -1, body))
            else:
                # Use positive fraction in algebraMap and carry sign outside
                aq = abs(q)
                am = f"{alg_map} ({aq.numerator} / {aq.denominator})"
                body = am if not rpow else f"{am} * {rpow}"
                terms.append((1 if q > 0 else -1, body))
        if not terms:
            return "0"
        out = terms[0][1] if terms[0][0] > 0 else f"-{terms[0][1]}"
        for sgn, body in terms[1:]:
            out += f" + {body}" if sgn > 0 else f" - {body}"
        return out

    # Exact polynomial quotients for t^3 + g2*t^2 + g1*t + g0 = 0 from 4*r^3 + b2*r^2 + 2*b4*r + b6 = 0
    # Wait: (den_t * t) = T_int(r), so den_t^3 * g(t) = T_int(r)^3 + g2*den_t*T_int(r)^2 + g1*den_t^2*T_int(r) + g0*den_t^3
    T_int_pol = sum(t_of_r_ints[i] * pari("x") ** i for i in range(3))
    f_4r_pol = pari(f"4*x^3 + ({b2})*x^2 + ({2 * b4})*x + ({b6})")
    lhs_g_r = T_int_pol ** 3 + g2 * den_t * (T_int_pol ** 2) + g1 * (den_t ** 2) * T_int_pol + g0 * (den_t ** 3)
    # Find power of 2 multiplier so f_4r_pol divides 2^s * lhs_g_r over Z[x]!
    s_gt = 0
    while True:
        rem = pari.divrem(lhs_g_r * (1 << s_gt), f_4r_pol)
        assert rem[1] == 0
        if all(q.denominator == 1 for q in _poly_to_fracs(rem[0], _safe_deg(rem[0]))):
            q_gt_ints = _poly_to_ints(rem[0], _safe_deg(rem[0]))
            break
        s_gt += 1
    mult_gt = (1 << s_gt) * (den_t ** 3)

    # Similarly for inverse relation dr_mult * r = sum r_of_t_ints[i] * t^i:
    # den_t^2 * (sum r_of_t_ints[i] * t^i - dr_mult * r) = r2*(den_t*t)^2 + r1*den_t*(den_t*t) + r0*den_t^2 - dr_mult*den_t^2*r
    lhs_inv_r = (
        r_of_t_ints[2] * (T_int_pol ** 2)
        + r_of_t_ints[1] * den_t * T_int_pol
        + r_of_t_ints[0] * (den_t ** 2)
        - dr_mult * (den_t ** 2) * pari("x")
    )
    s_inv = 0
    while True:
        rem = pari.divrem(lhs_inv_r * (1 << s_inv), f_4r_pol)
        assert rem[1] == 0
        if all(q.denominator == 1 for q in _poly_to_fracs(rem[0], _safe_deg(rem[0]))):
            q_inv_ints = _poly_to_ints(rem[0], _safe_deg(rem[0]))
            break
        s_inv += 1
    mult_inv = (1 << s_inv) * (den_t ** 2)

    lines = [
        HEADER,
        f"import TauTrack.Level{N}.Cubic{ft}",
        f"import TauTrack.Level{N}.Modularity{tag}",
        "import TauTrack.PrimeLevel.CubicTwoDescent",
        "import TauTrack.PrimeLevel.OddClassCubic" if h == 3 else "",
        "import TauTrack.S51.Rank389Exact",
        "import TauTrack.S51.ShaTwo",
        "import TauTrack.S52.ParityObstruction",
        "import TauTrack.S56.ShaTransfer",
        "import Mathlib.NumberTheory.Padics.HeightOneSpectrum",
        "import Mathlib.NumberTheory.Padics.RingHoms",
        "",
        "/-!",
        f"# Trivial 2-Selmer group, rank 0, and `Ш({spec.label})[2] = 0`",
        "-/",
        "",
        "open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module",
        "open TauTrack.S51 (placesAboveTwo valuation_two_of_notMem NormClass)",
        "open TauTrack.PrimeLevel",
        "open scoped NumberField",
        "",
        f"namespace TauTrack.Level{N}",
        "",
        f"abbrev curve{tag}Model : WeierstrassCurve ℚ := ⟨0, {_fmt_rat_expr(a2_s)}, 0, {_fmt_rat_expr(a4_s)}, {_fmt_rat_expr(a6_s)}⟩",
        "",
        f"instance : curve{tag}Model.IsCharNeTwoNF := ⟨rfl, rfl⟩",
        "",
        f"theorem Δ_curve{tag}Model : curve{tag}Model.Δ = {disc_E} := by",
        "  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]",
        "  norm_num",
        "",
        f"instance : curve{tag}Model.IsElliptic := by",
        f"  rw [isElliptic_iff, Δ_curve{tag}Model]; exact isUnit_iff_ne_zero.mpr (by norm_num)",
        "",
        f"def variableChange{tag} : VariableChange ℚ := ⟨1, 0, {_fmt_rat_expr(vc_s)}, {_fmt_rat_expr(vc_t)}⟩",
        "",
        f"theorem variableChange{tag}_smul : variableChange{tag} • E{tag}Q = curve{tag}Model := by",
        f"  ext <;> simp [variableChange{tag}, variableChange_a₁, variableChange_a₂, variableChange_a₃,",
        f"    variableChange_a₄, variableChange_a₆, E{tag}Q, curve{tag}] <;> norm_num",
        "",
        f"theorem f_curve{tag}Model :",
        f"    curve{tag}Model.toAffine.f = X ^ 3 + C {_fmt_rat_expr(a2_s)} * X ^ 2 + C {_fmt_rat_expr(a4_s)} * X + C {_fmt_rat_expr(a6_s)} := by",
        "  simp only [Affine.f, map_neg, map_ofNat, map_one, map_zero, map_div₀]",
        "  ring",
        "",
        f"theorem discr_f_curve{tag}Model : curve{tag}Model.toAffine.f.discr = ({disc_E} / 16) := by",
        f"  rw [f_curve{tag}Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]",
        "  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]",
        "",
        f"private theorem irreducible_map_cubic{tag} :",
        f"    Irreducible (({g_poly_str} : ℤ[X]).map (algebraMap ℤ ℚ)) :=",
        f"  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by",
        f"    have hq := congrArg (Int.cast : ℤ → ZMod {p_irr}) hm",
        "    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at hq",
        f"    generalize (m : ZMod {p_irr}) = y at hq; revert y; decide",
        "",
        f"theorem irreducible_cubic{tag}_int : Irreducible ({g_poly_str} : ℤ[X]) :=",
        f"  ((by monicity! : ({g_poly_str} : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr irreducible_map_cubic{tag}",
        "",
        f"theorem irreducible_cubic{tag}_rat : Irreducible ({g_poly_str} : ℚ[X]) := by",
        f"  simpa using irreducible_map_cubic{tag}",
        "",
        f"theorem eval_f_curve{tag}Model_ne_zero (x : ℚ) : curve{tag}Model.toAffine.f.eval x ≠ 0 := by",
        f"  rw [f_curve{tag}Model]; intro hx",
        f"  have hx' : 4 * x ^ 3 + ({b2}) * x ^ 2 + ({2 * b4}) * x + ({b6}) = 0 := by",
        "    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx; linarith",
        f"  have hroot : IsRoot ({g_poly_str} : ℚ[X]) ({fmt_alg_poly_r(t_of_r_fr, '', 'x').replace('  ', ' ')}) := by",
        "    simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]",
        f"    linear_combination (({_fmt_int_poly(q_gt_ints, 'x')}) / {mult_gt}) * hx'",
        "  have h1 := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root " + f"irreducible_cubic{tag}_rat hroot)",
        f"  have h3 : ({g_poly_str} : ℚ[X]).natDegree = 3 := by compute_degree!",
        "  rw [h3] at h1; exact absurd h1 (by norm_num)",
        "",
        f"theorem irreducible_f_curve{tag}Model : Irreducible curve{tag}Model.toAffine.f := by",
        f"  have hd : curve{tag}Model.toAffine.f.natDegree = 3 := natDegree_f _",
        f"  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => eval_f_curve{tag}Model_ne_zero x hx",
        "",
        f"noncomputable instance : Unique curve{tag}Model.toAffine.f.Factors where",
        f"  default := ⟨_, irreducible_f_curve{tag}Model, monic_f _, dvd_rfl⟩",
        f"  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|",
        f"    p.irreducible.associated_of_dvd irreducible_f_curve{tag}Model p.dvd",
        "",
        f"theorem coe_factor_curve{tag}Model (p : curve{tag}Model.toAffine.f.Factors) :",
        f"    (p : ℚ[X]) = X ^ 3 + C {_fmt_rat_expr(a2_s)} * X ^ 2 + C {_fmt_rat_expr(a4_s)} * X + C {_fmt_rat_expr(a6_s)} := by",
        f"  rw [Subsingleton.elim p default]; exact f_curve{tag}Model",
        "",
        f"instance (p : curve{tag}Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) := .of_module_finite ℚ _",
        "",
    ]

    # Helper to emit algebraMap ℚ R (num/den) cancellation lemmas
    def emit_rat_cancel(q: Fraction, alg_map: str, ty: str, hname: str, indent: str = "  ") -> List[str]:
        if q.denominator == 1:
            return []
        aq = abs(q)
        return [
            f"{indent}have {hname} : ({aq.denominator} : {ty}) * {alg_map} ({aq.numerator} / {aq.denominator}) = {aq.numerator} := by",
            f"{indent}  rw [← map_ofNat ({alg_map}) {aq.denominator}, ← map_mul]; norm_num",
        ]

    # root_factor_eq
    lines.extend([
        f"theorem root_factor_curve{tag}Model_eq (p : curve{tag}Model.toAffine.f.Factors) :",
        f"    4 * AdjoinRoot.root (p : ℚ[X]) ^ 3 + ({b2}) * AdjoinRoot.root (p : ℚ[X]) ^ 2 + ({2 * b4}) * AdjoinRoot.root (p : ℚ[X]) + ({b6}) = 0 := by",
        f"  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 + C {_fmt_rat_expr(a2_s)} * X ^ 2 + C {_fmt_rat_expr(a4_s)} * X + C {_fmt_rat_expr(a6_s)} : ℚ[X]) = 0 := by",
        f"    rw [← coe_factor_curve{tag}Model p]; exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self",
        "  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h",
        "  have h4a : (4 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) " + _fmt_rat_expr(a2_s) + f" = {b2} := by",
        "    rw [← map_ofNat (algebraMap ℚ _) 4, ← map_mul]; norm_num",
        "  have h4b : (4 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) " + _fmt_rat_expr(a4_s) + f" = {2 * b4} := by",
        "    rw [← map_ofNat (algebraMap ℚ _) 4, ← map_mul]; norm_num",
        "  have h4c : (4 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) " + _fmt_rat_expr(a6_s) + f" = {b6} := by",
        "    rw [← map_ofNat (algebraMap ℚ _) 4, ← map_mul]; norm_num",
        "  linear_combination 4 * h - AdjoinRoot.root (p : ℚ[X]) ^ 2 * h4a - AdjoinRoot.root (p : ℚ[X]) * h4b - h4c",
        "",
    ])

    # exists_generator_curve{tag}Model
    t_alg_expr = fmt_alg_poly_r(t_of_r_fr, "algebraMap ℚ (AdjoinRoot (p : ℚ[X]))", "AdjoinRoot.root (p : ℚ[X])")
    t_alg_r = fmt_alg_poly_r(t_of_r_fr, "algebraMap ℚ (AdjoinRoot (p : ℚ[X]))", "r")
    lines.extend([
        f"theorem exists_generator_curve{tag}Model (p : curve{tag}Model.toAffine.f.Factors) :",
        f"    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = {g_poly_str} ∧",
        "      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧",
        f"      (θ : AdjoinRoot (p : ℚ[X])) = {t_alg_expr} := by",
        "  set r := AdjoinRoot.root (p : ℚ[X])",
        f"  have hr := root_factor_curve{tag}Model_eq p",
        f"  set tVal : AdjoinRoot (p : ℚ[X]) := {t_alg_r}",
    ])
    # Prove den_t * tVal = sum t_of_r_ints[i] * r^i
    lines.append(f"  have hdt : ({den_t} : AdjoinRoot (p : ℚ[X])) * tVal = {_fmt_int_poly(t_of_r_ints, 'r')} := by")
    lines.append("    dsimp only [tVal]")
    h_dt_terms = []
    for deg in (2, 1, 0):
        q = t_of_r_fr[deg]
        if q.denominator > 1:
            aq = abs(q)
            hnm = f"hc{deg}"
            lines.append(f"    have {hnm} : ({den_t} : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) ({aq.numerator} / {aq.denominator}) = {aq.numerator * (den_t // aq.denominator)} := by")
            lines.append(f"      rw [← map_ofNat (algebraMap ℚ _) {den_t}, ← map_mul]; norm_num")
            sgn_str = "-" if q < 0 else ""
            rpow = "" if deg == 0 else (" * r" if deg == 1 else f" * r ^ {deg}")
            h_dt_terms.append(f"{sgn_str}{hnm}{rpow}")
    lines.append("    linear_combination " + (" + ".join(h_dt_terms) if h_dt_terms else "0") if h_dt_terms else "    ring")

    # Prove tVal^3 + g2*tVal^2 + g1*tVal + g0 = 0
    g_tval = _fmt_int_poly([g0, g1, g2, 1], "tVal")
    lines.extend([
        f"  have htEq : {g_tval} = 0 := by",
        f"    have hmul : ({mult_gt} : AdjoinRoot (p : ℚ[X])) * ({g_tval}) = 0 := by",
        f"      have hcube : ({mult_gt} : AdjoinRoot (p : ℚ[X])) * ({g_tval}) = {1 << s_gt} * (({den_t} * tVal) ^ 3 + ({g2 * den_t}) * ({den_t} * tVal) ^ 2 + ({g1 * den_t * den_t}) * ({den_t} * tVal) + ({g0 * (den_t ** 3)})) := by ring",
        "      rw [hcube, hdt]",
        f"      linear_combination ({_fmt_int_poly(q_gt_ints, 'r')}) * hr",
        f"    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)",
        f"  have hri : _root_.IsIntegral ℤ tVal := ⟨{g_poly_str}, by monicity!, by",
        "    rw [← aeval_def]; simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, aeval_X]; exact htEq⟩",
        "  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨tVal, hri⟩",
        "  refine ⟨θ, ?_, ?_, rfl⟩",
        "  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (" + g_poly_str + " : ℤ[X]) = 0 := by",
        "      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, aeval_X]; exact htEq",
        "    rw [← RingOfIntegers.minpoly_coe]",
        "    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ)) (by monicity!)",
        f"      ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd irreducible_cubic{tag}_int",
        "        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))",
        f"  · have hrθ : ({dr_mult} : AdjoinRoot (p : ℚ[X])) * r = {_fmt_int_poly(r_of_t_ints, 'tVal')} := by",
        f"      have hmeq : ({mult_inv} : AdjoinRoot (p : ℚ[X])) * ({_fmt_int_poly(r_of_t_ints, 'tVal')} - {dr_mult} * r) = 0 := by",
        f"        have hsq : ({mult_inv} : AdjoinRoot (p : ℚ[X])) * ({_fmt_int_poly(r_of_t_ints, 'tVal')} - {dr_mult} * r) = {1 << s_inv} * (({r_of_t_ints[2]}) * ({den_t} * tVal) ^ 2 + ({r_of_t_ints[1] * den_t}) * ({den_t} * tVal) + ({r_of_t_ints[0] * den_t * den_t}) - ({dr_mult * den_t * den_t}) * r) := by ring",
        "        rw [hsq, hdt]",
        f"        linear_combination ({_fmt_int_poly(q_inv_ints, 'r')}) * hr" if q_inv_ints != [0] else "        ring",
        "      have := (mul_eq_zero.mp hmeq).resolve_left (by norm_num)",
        "      linear_combination -this",
        f"    have hr_in : r = (1 / {dr_mult} : ℚ) • ({_fmt_lin3(r_of_t_ints[0], r_of_t_ints[1], r_of_t_ints[2], 'tVal', 'tVal ^ 2')}) := by",
        f"      have hd : ({dr_mult} : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (1 / {dr_mult}) = 1 := by",
        f"        rw [← map_ofNat (algebraMap ℚ _) {dr_mult}, ← map_mul]; norm_num",
        f"      apply mul_left_cancel₀ (by norm_num : ({dr_mult} : AdjoinRoot (p : ℚ[X])) ≠ 0)",
        "      rw [hrθ, Algebra.smul_def]; linear_combination -(" + _fmt_lin3(r_of_t_ints[0], r_of_t_ints[1], r_of_t_ints[2], "tVal", "tVal ^ 2") + ") * hd",
        "    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top",
        "    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, hr_in]",
        "    have hmem : tVal ∈ Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} := Algebra.self_mem_adjoin_singleton ℚ _",
        "    exact Subalgebra.smul_mem _ (by",
        "      have h0 : (1 : AdjoinRoot (p : ℚ[X])) ∈ Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} := Subalgebra.one_mem _",
        "      have h2 : tVal ^ 2 ∈ Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} := Subalgebra.pow_mem _ hmem 2",
        "      have hz : ∀ n : ℤ, (n : AdjoinRoot (p : ℚ[X])) ∈ Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} := fun n ↦ by",
        "        rw [← map_intCast (algebraMap ℚ _)]; exact Subalgebra.algebraMap_mem _ _",
        f"      have hlin : {_fmt_lin3(r_of_t_ints[0], r_of_t_ints[1], r_of_t_ints[2], 'tVal', 'tVal ^ 2')} = ({r_of_t_ints[0]} : ℤ) + ({r_of_t_ints[1]} : ℤ) * tVal + ({r_of_t_ints[2]} : ℤ) * tVal ^ 2 := by push_cast; ring",
        "      rw [hlin]; exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (hz _) (Subalgebra.mul_mem _ (hz _) hmem)) (Subalgebra.mul_mem _ (hz _) h2)) _",
        "",
    ])

    # Valuations outside 2 + factorEquiv
    def emit_val_coeff(name: str, q: Fraction, a_field: str) -> None:
        if q.denominator == 1:
            lines.extend([
                f"theorem valuation_{a_field}_curve{tag}Model (v : HeightOneSpectrum (𝓞 ℚ)) :",
                f"    v.valuation ℚ curve{tag}Model.toAffine.{a_field} ≤ 1 := by",
                f"  change v.valuation ℚ ({q.numerator}) ≤ 1",
                f"  have h : (({q.numerator} : ℤ) : ℚ) = algebraMap (𝓞 ℚ) ℚ ({q.numerator} : 𝓞 ℚ) := (map_intCast _ {q.numerator}).symm",
                "  push_cast at h; rw [h]; exact v.valuation_le_one _",
                "",
            ])
        else:
            k2 = _v2_int(q.denominator)
            assert q.denominator == (1 << k2)
            lines.extend([
                f"theorem valuation_{a_field}_curve{tag}Model_of_notMem {{v : HeightOneSpectrum (𝓞 ℚ)}}",
                f"    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve{tag}Model.toAffine.{a_field} ≤ 1 := by",
                f"  change v.valuation ℚ {_fmt_rat_expr(q)} ≤ 1",
                f"  rw [div_eq_mul_inv, map_mul, map_inv₀, show ({q.denominator} : ℚ) = 2 ^ {k2} by norm_num,",
                "    map_pow, valuation_two_of_notMem hv, one_pow, inv_one, mul_one]",
                f"  have h : (({q.numerator} : ℤ) : ℚ) = algebraMap (𝓞 ℚ) ℚ ({q.numerator} : 𝓞 ℚ) := (map_intCast _ {q.numerator}).symm",
                "  push_cast at h; rw [h]; exact v.valuation_le_one _",
                "",
            ])

    emit_val_coeff("a₂", a2_s, "a₂")
    emit_val_coeff("a₄", a4_s, "a₄")
    emit_val_coeff("a₆", a6_s, "a₆")

    lines.extend([
        f"theorem exp_neg_one_le_valuation_discr_curve{tag}Model_of_notMem {{v : HeightOneSpectrum (𝓞 ℚ)}}",
        f"    (hv : v ∉ placesAboveTwo) : WithZero.exp (-1) ≤ v.valuation ℚ curve{tag}Model.toAffine.f.discr := by",
        f"  have hsq : Squarefree ({N} : ℤ) := Int.squarefree_natAbs.mp prime_{N}.squarefree",
        "  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq",
        f"  rw [discr_f_curve{tag}Model, " + ("Valuation.map_neg, " if disc_E < 0 else "") + "div_eq_mul_inv, map_mul, map_inv₀,",
        "    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem hv, one_pow, inv_one, mul_one]",
        "  exact_mod_cast h",
        "",
        f"instance isIntegralClosure_factor_curve{tag}Model (p : curve{tag}Model.toAffine.f.Factors) :",
        f"    IsIntegralClosure (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ (AdjoinRoot (p : ℚ[X])) := by",
        f"  have : IsIntegralClosure (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ) (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _",
        "  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)",
        "",
        f"noncomputable def factorEquivCurve{tag}Model (p : curve{tag}Model.toAffine.f.Factors) :",
        f"    curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=",
        f"  (IsIntegralClosure.equiv ℤ (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv",
        "",
        f"theorem algebraMap_factorEquivCurve{tag}Model (p : curve{tag}Model.toAffine.f.Factors)",
        f"    (b : curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :",
        f"    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (factorEquivCurve{tag}Model p b) =",
        f"      algebraMap (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=",
        "  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b",
        "",
    ])

    # Section UnitsInA: tA, ωA (if idx=2), units, pi_elems, norms, and projFactor
    lines.extend([
        f"section UnitsInA{tag}",
        "",
        f'local notation "𝐀" => curve{tag}Model.toAffine.A',
        f'local notation "𝐓" => AdjoinRoot.root curve{tag}Model.toAffine.f',
        "",
        f"theorem root_A_curve{tag}Model_eq : 4 * 𝐓 ^ 3 + ({b2}) * 𝐓 ^ 2 + ({2 * b4}) * 𝐓 + ({b6}) = 0 := by",
        f"  have h : aeval 𝐓 (X ^ 3 + C {_fmt_rat_expr(a2_s)} * X ^ 2 + C {_fmt_rat_expr(a4_s)} * X + C {_fmt_rat_expr(a6_s)} : ℚ[X]) = 0 := by",
        f"    rw [← f_curve{tag}Model]; exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self",
        "  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h",
        f"  have h4a : (4 : 𝐀) * algebraMap ℚ 𝐀 {_fmt_rat_expr(a2_s)} = {b2} := by rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul]; norm_num",
        f"  have h4b : (4 : 𝐀) * algebraMap ℚ 𝐀 {_fmt_rat_expr(a4_s)} = {2 * b4} := by rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul]; norm_num",
        f"  have h4c : (4 : 𝐀) * algebraMap ℚ 𝐀 {_fmt_rat_expr(a6_s)} = {b6} := by rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul]; norm_num",
        "  linear_combination 4 * h - 𝐓 ^ 2 * h4a - 𝐓 * h4b - h4c",
        "",
        f"noncomputable def tA{tag} : 𝐀 := {fmt_alg_poly_r(t_of_r_fr, 'algebraMap ℚ 𝐀', '𝐓')}",
        "",
        f"theorem tA{tag}_cube : {_fmt_int_poly([g0, g1, g2, 1], f'tA{tag}')} = 0 := by",
        f"  have hdt : ({den_t} : 𝐀) * tA{tag} = {_fmt_int_poly(t_of_r_ints, '𝐓')} := by",
        f"    dsimp only [tA{tag}]",
    ])
    h_dt_A = []
    for deg in (2, 1, 0):
        q = t_of_r_fr[deg]
        if q.denominator > 1:
            aq = abs(q)
            hnm = f"hc{deg}"
            lines.append(f"    have {hnm} : ({den_t} : 𝐀) * algebraMap ℚ 𝐀 ({aq.numerator} / {aq.denominator}) = {aq.numerator * (den_t // aq.denominator)} := by rw [← map_ofNat (algebraMap ℚ 𝐀) {den_t}, ← map_mul]; norm_num")
            sgn_str = "-" if q < 0 else ""
            rpow = "" if deg == 0 else (" * 𝐓" if deg == 1 else f" * 𝐓 ^ {deg}")
            h_dt_A.append(f"{sgn_str}{hnm}{rpow}")
    lines.append("    linear_combination " + (" + ".join(h_dt_A)) if h_dt_A else "    ring")
    g_tA = _fmt_int_poly([g0, g1, g2, 1], f"tA{tag}")
    lines.extend([
        f"  have hmul : ({mult_gt} : 𝐀) * ({g_tA}) = 0 := by",
        f"    have hcube : ({mult_gt} : 𝐀) * ({g_tA}) = {1 << s_gt} * (({den_t} * tA{tag}) ^ 3 + ({g2 * den_t}) * ({den_t} * tA{tag}) ^ 2 + ({g1 * den_t * den_t}) * ({den_t} * tA{tag}) + ({g0 * (den_t ** 3)})) := by ring",
        f"    rw [hcube, hdt]; linear_combination ({_fmt_int_poly(q_gt_ints, '𝐓')}) * root_A_curve{tag}Model_eq",
        f"  have hinv : algebraMap ℚ 𝐀 (1 / {mult_gt}) * {mult_gt} = 1 := by rw [← map_ofNat (algebraMap ℚ 𝐀) {mult_gt}, ← map_mul]; norm_num",
        f"  calc {g_tA} = algebraMap ℚ 𝐀 (1 / {mult_gt}) * (({mult_gt} : 𝐀) * ({g_tA})) := by rw [← mul_assoc, hinv, one_mul]",
        "    _ = 0 := by rw [hmul, mul_zero]",
        "",
    ])
    if idx == 2:
        lines.extend([
            f"noncomputable def ωA{tag} : 𝐀 := algebraMap ℚ 𝐀 (1 / 2) * ({w0} + {w1} * tA{tag} + tA{tag} ^ 2)",
            f"theorem two_mul_ωA{tag} : (2 : 𝐀) * ωA{tag} = {w0} + {w1} * tA{tag} + tA{tag} ^ 2 := by",
            f"  dsimp only [ωA{tag}]",
            "  have h2 : (2 : 𝐀) * algebraMap ℚ 𝐀 (1 / 2) = 1 := by rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul]; norm_num",
            f"  linear_combination ({w0} + {w1} * tA{tag} + tA{tag} ^ 2) * h2",
            "",
        ])

    b2A_str = f"tA{tag} ^ 2" if idx == 1 else f"ωA{tag}"

    def emit_unit_in_A_basis(uname: str, coords: Tuple[int, int, int], inv_coords: Tuple[int, int, int],
                             val_pol, inv_pol, inv_scale: int) -> None:
        """Emit `uname : Aˣ` in integral basis `[1, tA, b2A]` (`inv_scale = 1` for units, `4` for pi_elems)."""
        c0, c1, c2 = coords
        ic0, ic1, ic2 = inv_coords
        v_expr = _fmt_lin3(c0, c1, c2, f"tA{tag}", b2A_str)
        inv_int_expr = _fmt_lin3(ic0, ic1, ic2, f"tA{tag}", b2A_str)
        i_expr = inv_int_expr if inv_scale == 1 else f"algebraMap ℚ 𝐀 (1 / {inv_scale}) * ({inv_int_expr})"
        # Clear scale: let M = inv_scale * (4 if idx == 2 else 1)
        # Then M * (val * inv - 1) = (2*val)*(2*inv_int) - M (if idx == 2) or val * inv_int - M (if idx == 1)
        M_vi = inv_scale * (4 if idx == 2 else 1)
        q_vi = _poly_div_exact_int((val_pol * inv_pol - 1) * M_vi, f_red)
        lines.extend([
            f"noncomputable def {uname} : curve{tag}Model.toAffine.Aˣ where",
            f"  val := {v_expr}",
            f"  inv := {i_expr}",
        ])
        for fld in ("val_inv", "inv_val"):
            if M_vi == 1:
                lines.append(f"  {fld} := by linear_combination ({_fmt_int_poly(q_vi, f'tA{tag}')}) * tA{tag}_cube")
            else:
                lines.append(f"  {fld} := by")
                lines.append(f"    have hM : algebraMap ℚ 𝐀 (1 / {M_vi}) * {M_vi} = 1 := by rw [← map_ofNat (algebraMap ℚ 𝐀) {M_vi}, ← map_mul]; norm_num")
                if inv_scale > 1:
                    lines.append(f"    have hsc : ({inv_scale} : 𝐀) * algebraMap ℚ 𝐀 (1 / {inv_scale}) = 1 := by rw [← map_ofNat (algebraMap ℚ 𝐀) {inv_scale}, ← map_mul]; norm_num")
                if idx == 1:
                    lines.append(f"    have h0 : ({M_vi} : 𝐀) * (({v_expr}) * ({i_expr}) - 1) = 0 := by")
                    lines.append(f"      have hs : ({M_vi} : 𝐀) * (({v_expr}) * ({i_expr}) - 1) = ({v_expr}) * ({inv_int_expr}) - {M_vi} := by linear_combination (({v_expr}) * ({inv_int_expr})) * hsc")
                    lines.append(f"      rw [hs]; linear_combination ({_fmt_int_poly(q_vi, f'tA{tag}')}) * tA{tag}_cube")
                else:
                    lines.append(f"    have h2w := two_mul_ωA{tag}")
                    lines.append(f"    have hv2 : (2 : 𝐀) * ({v_expr}) = {_fmt_lin3(2*c0 + c2*w0, 2*c1 + c2*w1, c2, f'tA{tag}', f'tA{tag} ^ 2')} := by linear_combination ({c2}) * h2w")
                    lines.append(f"    have hi2 : (2 : 𝐀) * ({inv_int_expr}) = {_fmt_lin3(2*ic0 + ic2*w0, 2*ic1 + ic2*w1, ic2, f'tA{tag}', f'tA{tag} ^ 2')} := by linear_combination ({ic2}) * h2w")
                    lines.append(f"    have h0 : ({M_vi} : 𝐀) * (({v_expr}) * ({i_expr}) - 1) = 0 := by")
                    if inv_scale == 1:
                        lines.append(f"      have hs : ({M_vi} : 𝐀) * (({v_expr}) * ({i_expr}) - 1) = ((2 : 𝐀) * ({v_expr})) * ((2 : 𝐀) * ({inv_int_expr})) - {M_vi} := by ring")
                    else:
                        lines.append(f"      have hs : ({M_vi} : 𝐀) * (({v_expr}) * ({i_expr}) - 1) = ((2 : 𝐀) * ({v_expr})) * ((2 : 𝐀) * ({inv_int_expr})) - {M_vi} := by linear_combination (4 * ({v_expr}) * ({inv_int_expr})) * hsc")
                    lines.append(f"      rw [hs, hv2, hi2]; linear_combination ({_fmt_int_poly(q_vi, f'tA{tag}')}) * tA{tag}_cube")
                lines.append(f"    have h1 : ({v_expr}) * ({i_expr}) - 1 = 0 := by")
                lines.append(f"      calc _ = algebraMap ℚ 𝐀 (1 / {M_vi}) * (({M_vi} : 𝐀) * _) := by rw [← mul_assoc, hM, one_mul]")
                lines.append("        _ = 0 := by rw [h0, mul_zero]")
                lines.append("    linear_combination h1")
        lines.extend([
            "",
            f"theorem val_{uname} : ({uname} : 𝐀) = {v_expr} := rfl",
            "",
        ])

    for i, fu in enumerate(fus):
        emit_unit_in_A_basis(f"unitEta{i}_{tag}", fu["coords"], fu["inv_coords"], fu["pol"], fu["inv_pol"], 1)
    for pe in pi_elems:
        inv4_coords = _poly_to_basis_coords(4 * pe["inv_pol"], w0, w1, idx)
        emit_unit_in_A_basis(f"unit{pe['name']}_{tag}", pe["coords"], inv4_coords, pe["pol"], pe["inv_pol"], 4)

    lines.extend([
        f"theorem projFactor_tA{tag} (p : curve{tag}Model.toAffine.f.Factors) :",
        f"    AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p tA{tag} =",
        f"      {t_alg_expr} := by",
        f"  have hroot := AdjoinRoot.projFactor_mk curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f X p",
        "  simp only [AdjoinRoot.mk_X] at hroot",
        f"  simp only [tA{tag}, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, AlgHom.commutes, hroot]",
        "",
    ])
    if idx == 2:
        lines.extend([
            f"theorem projFactor_ωA{tag} (p : curve{tag}Model.toAffine.f.Factors) {{θ : 𝓞 (AdjoinRoot (p : ℚ[X]))}}",
            f"    (hmin : minpoly ℤ θ = {g_poly_str}) (hθ : (θ : AdjoinRoot (p : ℚ[X])) = {t_alg_expr}) :",
            f"    AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p ωA{tag} =",
            f"      ((Cubic{ft}.ω hmin : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) := by",
            f"  rw [Cubic{ft}.coe_ω hmin, ωA{tag}]",
            f"  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, AlgHom.commutes, projFactor_tA{tag}, ← hθ]",
            "  have hhalf : algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (1 / 2) = (1 / 2 : AdjoinRoot (p : ℚ[X])) := by simp",
            "  rw [hhalf]; ring",
            "",
        ])
    lines.extend([
        f"end UnitsInA{tag}",
        "",
    ])

    # Norms of unitEta_i and unitPi_* + membership in selmerGroupA (∅)
    def emit_unit_norm_and_mem(uname: str, coords: Tuple[int, int, int], inv_coords: Optional[Tuple[int, int, int]],
                               norm_val: int, is_unit_ok: bool) -> None:
        # Expresses projFactor(uname) = ((c0 + c1*θ + c2*θ^2_or_ω : 𝓞 L) : L)
        c0, c1, c2 = coords
        ok_expr = _emit_ok_elem(coords, idx, "θ", "(Cubic" + ft + ".ω hmin)")
        sq_root = math.isqrt(norm_val)
        assert sq_root * sq_root == norm_val
        proj_rw = f"projFactor_tA{tag}, projFactor_ωA{tag} p hmin hθ, ← hθ" if idx == 2 else f"projFactor_tA{tag}, ← hθ"
        lines.extend([
            f"theorem projFactor_{uname} (p : curve{tag}Model.toAffine.f.Factors) {{θ : 𝓞 (AdjoinRoot (p : ℚ[X]))}}",
            f"    (hmin : minpoly ℤ θ = {g_poly_str}) (hθ : (θ : AdjoinRoot (p : ℚ[X])) = {t_alg_expr}) :",
            f"    AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p ({uname} : curve{tag}Model.toAffine.A) =",
            f"      (({ok_expr} : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) := by",
            f"  rw [val_{uname}]",
            f"  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, {proj_rw}]",
            "  push_cast; ring",
            "",
            f"theorem normM_{uname} : curve{tag}Model.toAffine.normM ({uname} : curve{tag}Model.toAffine.M) = 1 := by",
            f"  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_curve{tag}Model (default : curve{tag}Model.toAffine.f.Factors)",
            "  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]",
            f"  have hN := AdjoinRoot.norm_eq_prod_norm_projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f ({uname} : curve{tag}Model.toAffine.A)",
            f"  rw [Fintype.prod_unique, projFactor_{uname} default hmin hθ, ← Algebra.coe_norm_int] at hN",
            f"  have hnorm : Algebra.norm ℤ ({ok_expr}) = {norm_val} := by",
        ])
        if idx == 1:
            lines.append(f"    have h : {ok_expr} = (({c0} : ℤ) : 𝓞 _) + (({c1} : ℤ) : 𝓞 _) * θ + (({c2} : ℤ) : 𝓞 _) * θ ^ 2 := by push_cast; ring")
            lines.append(f"    rw [h, Cubic{ft}.norm_coords hmin hgen]; norm_num")
        else:
            lines.append(f"    have h : {ok_expr} = (({c0} : ℤ) : 𝓞 _) + (({c1} : ℤ) : 𝓞 _) * θ + (({c2} : ℤ) : 𝓞 _) * Cubic{ft}.ω hmin := by push_cast; ring")
            lines.append(f"    have h8 := Cubic{ft}.eight_mul_norm_omega hmin hgen ({c0}) ({c1}) ({c2})")
            lines.append(f"    rw [← h, Cubic{ft}.norm_coords hmin hgen] at h8; linarith")
        lines.extend([
            f"  refine ⟨({sq_root} : ℚˣ), ?_⟩",
            "  ext; simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, Units.val_ofNat]",
            "  rw [hN, hnorm]; norm_num",
            "",
        ])
        if is_unit_ok:
            assert inv_coords is not None
            inv_ok_expr = _emit_ok_elem(inv_coords, idx, "θ", "(Cubic" + ft + ".ω hmin)")
            lines.extend([
                f"theorem {uname}_mem_selmerGroupA :",
                f"    (({uname} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) ∈ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by",
                "  rw [mem_selmerGroupA_iff]; intro p",
                "  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]; intro w _",
                f"  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve{tag}Model p",
                f"  have hmul : ({ok_expr}) * ({inv_ok_expr}) = 1 := by",
                "    apply Subtype.ext",
                "    have hproj : (((" + ok_expr + " : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X]))) * (((" + inv_ok_expr + " : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X]))) = 1 := by",
                f"      rw [← projFactor_{uname} p hmin hθ]",
                f"      have hinv := congrArg (AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p) {uname}.val_inv",
                "      rw [map_mul, map_one] at hinv",
                "      convert hinv using 2",
                f"      change ((({inv_ok_expr} : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X]))) = AdjoinRoot.projFactor _ _ p ({uname}⁻¹ : curve{tag}Model.toAffine.Aˣ)",
                f"      simp only [Units.val_inv_eq_inv_val, {uname}, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, {proj_rw}]",
                "      push_cast; ring",
                "    simpa using hproj",
                f"  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ := ⟨{ok_expr}, {inv_ok_expr}, hmul, by rw [mul_comm]; exact hmul⟩",
                f"  have hb : Units.map (algebraMap (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))",
                f"      (Units.map ((factorEquivCurve{tag}Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →* _) uO) =",
                f"      Units.map (AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p).toRingHom.toMonoidHom {uname} := by",
                "    ext; simp only [Units.coe_map, MonoidHom.coe_ofClass]",
                f"    rw [← algebraMap_factorEquivCurve{tag}Model, RingEquiv.apply_symm_apply, projFactor_{uname} p hmin hθ]; rfl",
                "  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]; exact dvd_zero 2",
                "",
            ])

    for i, fu in enumerate(fus):
        emit_unit_norm_and_mem(f"unitEta{i}_{tag}", fu["coords"], fu["inv_coords"], 1, True)
    for pe in pi_elems:
        emit_unit_norm_and_mem(f"unit{pe['name']}_{tag}", pe["coords"], None, 4, False)

    # isSquare_norm_projFactor + selmerGroup₂_le_selmerGroupA (placesAboveTwo) + parity at 2!
    lines.extend([
        f"theorem isSquare_norm_projFactor_curve{tag}Model (u : curve{tag}Model.toAffine.Aˣ)",
        f"    (hN : curve{tag}Model.toAffine.normM (u : curve{tag}Model.toAffine.M) = 1)",
        f"    (p : curve{tag}Model.toAffine.f.Factors) :",
        f"    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p (u : curve{tag}Model.toAffine.A))) := by",
        "  obtain rfl : p = default := Subsingleton.elim _ _",
        "  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN",
        "  obtain ⟨z, hz⟩ := hN",
        f"  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f (u : curve{tag}Model.toAffine.A)",
        "  rw [Fintype.prod_unique] at h; refine ⟨z, h.symm.trans ?_⟩; rw [← sq]; simpa using hz.symm",
        "",
    ])

    # Helper to emit `selmerGroup₂` parity reduction at 2!
    v_a2 = f"fun _ hv ↦ valuation_a₂_curve{tag}Model_of_notMem hv" if a2_s.denominator > 1 else f"fun v _ ↦ valuation_a₂_curve{tag}Model v"
    v_a4 = f"fun _ hv ↦ valuation_a₄_curve{tag}Model_of_notMem hv" if a4_s.denominator > 1 else f"fun v _ ↦ valuation_a₄_curve{tag}Model v"
    v_a6 = f"fun _ hv ↦ valuation_a₆_curve{tag}Model_of_notMem hv" if a6_s.denominator > 1 else f"fun v _ ↦ valuation_a₆_curve{tag}Model v"

    if len(split2) == 1:
        # Unique prime above 2 of norm 2 -> Sel2 <= A(∅, 2)!
        lines.extend([
            "open scoped Classical in",
            f"theorem selmerGroup₂_curve{tag}Model_le_selmerGroupA_empty {{ι : Type*}} (Loc : ι → Type*)",
            "    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :",
            f"    curve{tag}Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by",
            "  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩",
            "  intro m hm",
            f"  have hS := curve{tag}Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)",
            f"    ({v_a2}) ({v_a4}) ({v_a6}) (fun _ hv ↦ exp_neg_one_le_valuation_discr_curve{tag}Model_of_notMem hv) hm",
            f"  have hN := ((curve{tag}Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1",
            "  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m",
            "  rw [mem_selmerGroupA_iff] at hS ⊢; intro p",
            "  have hSp := hS p; rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢",
            "  intro w _",
            f"  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwo",
            f"  · obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve{tag}Model p",
            f"    let e := factorEquivCurve{tag}Model p",
            f"    have he := algebraMap_factorEquivCurve{tag}Model p",
            "    have h2w : (2 : curve" + tag + "Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by",
            "      have h' : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw",
            "      rwa [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h'",
            "    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e",
            "    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by simpa [map_ofNat] using Ideal.mem_map_of_mem e h2w",
        ])
        if h == 3:
            lines.extend([
                f"    have hpowO : (w.asIdeal.map e) ^ 3 = Ideal.span {{(2 : 𝓞 (AdjoinRoot (p : ℚ[X])))}} := (Cubic{ft}.prime_above_two_spec hmin hgen).1 _ hP h2 |>.1",
                "    have hpowB : w.asIdeal ^ 3 = Ideal.span {(2 : curve" + tag + "Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)} := by",
                "      have hm := congrArg (Ideal.map e.symm) hpowO",
                "      rw [Ideal.map_pow, Ideal.map_of_equiv e, Ideal.map_span, Set.image_singleton, map_ofNat] at hm; exact hm",
                "    refine two_dvd_valuation_of_unique_prime_above_two w hpowB ?_ (fun a ha ↦ ?_) _",
                f"      (by simpa using isSquare_norm_projFactor_curve{tag}Model u hN p)",
                "    · rw [map_ofNat, show (2 : AdjoinRoot (p : ℚ[X])) = algebraMap ℚ _ 2 by simp, Algebra.norm_algebraMap,",
                f"        Cubic{ft}.finrank_eq_three hmin hgen, padicValRat.pow, padicValRat.self (by norm_num)]; norm_num",
                "    · have ha' : e a ∉ w.asIdeal.map e := fun hm ↦ ha (by rw [← Ideal.map_of_equiv e w.asIdeal]; exact (Ideal.mem_map_of_mem e.symm hm).rec (by simpa using hm))",
                # Wait: cleaner ha' proof:
            ])
            # Replace the `ha'` line cleanly:
            lines.pop()
            lines.extend([
                "    · have ha' : e a ∉ w.asIdeal.map e := fun hm ↦ ha (by",
                "        have h' := Ideal.mem_map_of_mem e.symm hm",
                "        rw [Ideal.map_of_equiv e, RingEquiv.symm_apply_apply] at h'; exact h')",
                "      rw [← he]; change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 _) : _)) = 0",
                "      rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]",
                "      refine padicValInt.eq_zero_of_not_dvd fun hd ↦ ?_",
                "      have hodd : Odd (Algebra.norm ℤ (e a)) := odd_norm_of_notMem_primesAboveTwo_set (S := {w.asIdeal.map e})",
                f"        (fun Q hQ h2Q ↦ (Cubic{ft}.prime_above_two_spec hmin hgen).2 Q _ hQ.isPrime hP h2Q h2)",
                "        (fun Q hQ ↦ by simp only [Set.mem_singleton_iff] at hQ; subst hQ; exact ha')",
                "      exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by exact_mod_cast hd))",
            ])
        else:
            p0_e = _emit_ok_elem(two_info["gens"][0]["coords"], idx, "θ", f"(Cubic{ft}.ω hmin)")
            lines.extend([
                f"    have hspan := Cubic{ft}.eq_primesAboveTwo_of_two_mem hmin hgen hP h2",
                f"    have hθw : w.asIdeal = Ideal.span {{e.symm ({p0_e})}} := by",
                "      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm",
                "        _ = _ := by rw [hspan, Ideal.map_span, Set.image_singleton]",
                "    refine TauTrack.S51.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) _",
                f"      (by simpa using isSquare_norm_projFactor_curve{tag}Model u hN p)",
                f"    · rw [← he, RingEquiv.apply_symm_apply]; change padicValRat 2 (Algebra.norm ℚ (({p0_e} : 𝓞 _) : _)) = 1",
                f"      rw [← Algebra.coe_norm_int, Cubic{ft}.norm_p2_0 hmin hgen]",
                "      " + ("rw [show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]; exact padicValRat.self (by norm_num)" if two_info["gens"][0]["norm"] == -2 else "simpa using padicValRat.self (p := 2) (by norm_num)"),
                f"    · have ha' : e a ∉ Ideal.span {{{p0_e}}} := fun hm ↦ ha (by",
                "        rw [hθw, Ideal.mem_span_singleton]; obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm",
                "        exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩)",
                "      rw [← he]; change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 _) : _)) = 0",
                "      rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]",
                "      refine padicValInt.eq_zero_of_not_dvd fun hd ↦ ?_",
                f"      exact (Int.not_even_iff_odd.mpr (Cubic{ft}.odd_norm_of_notMem_primesAboveTwo hmin hgen ha')) (even_iff_two_dvd.mpr (by exact_mod_cast hd))",
            ])
        lines.extend([
            "  · exact hSp w hw",
            "",
        ])
    elif len(split2) == 2:
        # Two primes above 2: either (1,1)+(1,2) [307b1] or (2,1)+(1,1) [443a1]
        p0_g, p1_g = two_info["gens"]
        p0_e = _emit_ok_elem(p0_g["coords"], idx, "θ", f"(Cubic{ft}.ω hmin)")
        p1_e = _emit_ok_elem(p1_g["coords"], idx, "θ", f"(Cubic{ft}.ω hmin)")
        pi_nm = f"unit{pi_elems[0]['name']}_{tag}"
        pi_ok_e = _emit_ok_elem(pi_elems[0]["coords"], idx, "θ", f"(Cubic{ft}.ω hmin)")
        f0, f1 = p0_g["f"], p1_g["f"]
        lines.extend([
            "open scoped Classical in",
            f"theorem mem_selmerGroupA_empty_or_mul_pi_{tag} {{ι : Type*}} (Loc : ι → Type*)",
            "    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)]",
            f"    {{m : curve{tag}Model.toAffine.M}} (hm : m ∈ curve{tag}Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) :",
            f"    m ∈ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ ∨",
            f"      m * ({pi_nm} : curve{tag}Model.toAffine.M) ∈ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by",
            "  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩",
            f"  have hS := curve{tag}Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)",
            f"    ({v_a2}) ({v_a4}) ({v_a6}) (fun _ hv ↦ exp_neg_one_le_valuation_discr_curve{tag}Model_of_notMem hv) hm",
            f"  have hN := ((curve{tag}Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1",
            "  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m",
            f"  let p0 : curve{tag}Model.toAffine.f.Factors := default",
            f"  let L := AdjoinRoot (p0 : ℚ[X])",
            f"  let B := curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p0",
            f"  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_curve{tag}Model p0",
            f"  let e := factorEquivCurve{tag}Model p0",
            f"  have he := algebraMap_factorEquivCurve{tag}Model p0",
            f"  let θ₁ : B := e.symm ({p0_e})",
            f"  let θ₂ : B := e.symm ({p1_e})",
            f"  have hmax₁ : (Ideal.span {{θ₁}} : Ideal B).IsMaximal := by",
            f"    have h := Ideal.map_isMaximal_of_equiv e.symm (I := Ideal.span {{{p0_e}}}) (Cubic{ft}.isMaximal_span_p2_0 hmin hgen)",
            "    rwa [Ideal.map_span, Set.image_singleton] at h",
            f"  have hmax₂ : (Ideal.span {{θ₂}} : Ideal B).IsMaximal := by",
            f"    have h := Ideal.map_isMaximal_of_equiv e.symm (I := Ideal.span {{{p1_e}}}) (Cubic{ft}.isMaximal_span_p2_1 hmin hgen)",
            "    rwa [Ideal.map_span, Set.image_singleton] at h",
            f"  have hne₁ : (Ideal.span {{θ₁}} : Ideal B) ≠ ⊥ := fun hb ↦ by",
            f"    have h0 := e.symm.injective (by simpa [θ₁] using Ideal.span_singleton_eq_bot.mp hb)",
            f"    have hN := Cubic{ft}.norm_p2_0 hmin hgen; rw [h0, map_zero] at hN; norm_num at hN",
            f"  have hne₂ : (Ideal.span {{θ₂}} : Ideal B) ≠ ⊥ := fun hb ↦ by",
            f"    have h0 := e.symm.injective (by simpa [θ₂] using Ideal.span_singleton_eq_bot.mp hb)",
            f"    have hN := Cubic{ft}.norm_p2_1 hmin hgen; rw [h0, map_zero] at hN; norm_num at hN",
            "  let w₁ : HeightOneSpectrum B := ⟨Ideal.span {θ₁}, hmax₁.isPrime, hne₁⟩",
            "  let w₂ : HeightOneSpectrum B := ⟨Ideal.span {θ₂}, hmax₂.isPrime, hne₂⟩",
            "  have h12 : θ₁ ∉ w₂.asIdeal := fun hm ↦ by",
            "    have heq := hmax₁.eq_of_le hmax₂.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hm)",
            "    have hmap := congrArg (Ideal.map e) heq",
            "    simp only [w₁, w₂, Ideal.map_span, Set.image_singleton, θ₁, θ₂, RingEquiv.apply_symm_apply] at hmap",
            f"    exact Cubic{ft}.span_p2_0_ne_span_p2_1 hmin hgen hmap",
            "  have h21 : θ₂ ∉ w₁.asIdeal := fun hm ↦ by",
            "    have heq := hmax₂.eq_of_le hmax₁.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hm)",
            "    have hmap := congrArg (Ideal.map e) heq",
            "    simp only [w₁, w₂, Ideal.map_span, Set.image_singleton, θ₁, θ₂, RingEquiv.apply_symm_apply] at hmap",
            f"    exact Cubic{ft}.span_p2_0_ne_span_p2_1 hmin hgen hmap.symm",
            f"  have hN₁ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₁)) = {f0} := by",
            f"    have he1 : algebraMap B L θ₁ = (({p0_e} : 𝓞 L) : L) := by rw [← he]; simp [θ₁]",
            f"    rw [he1, ← Algebra.coe_norm_int, Cubic{ft}.norm_p2_0 hmin hgen]",
            "    " + ("rw [show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]; exact padicValRat.self (by norm_num)" if p0_g["norm"] == -2 else "simpa using padicValRat.self (p := 2) (by norm_num)"),
            f"  have hN₂ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₂)) = {f1} := by",
            f"    have he2 : algebraMap B L θ₂ = (({p1_e} : 𝓞 L) : L) := by rw [← he]; simp [θ₂]",
            f"    rw [he2, ← Algebra.coe_norm_int, Cubic{ft}.norm_p2_1 hmin hgen]",
            "    " + (
                "rw [show ((4 : ℤ) : ℚ) = ((2 : ℕ) : ℚ) ^ 2 by norm_num, padicValRat.pow, padicValRat.self (by norm_num)]; norm_num"
                if abs(p1_g["norm"]) == 4 else
                ("rw [show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]; exact padicValRat.self (by norm_num)" if p1_g["norm"] == -2 else "simpa using padicValRat.self (p := 2) (by norm_num)")
            ),
            "  have hunit : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal → padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0 := fun a ha1 ha2 ↦ by",
            f"    have ha1' : e a ∉ Ideal.span {{{p0_e}}} := fun hm ↦ ha1 (by obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm; exact Ideal.mem_span_singleton.mpr ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩)",
            f"    have ha2' : e a ∉ Ideal.span {{{p1_e}}} := fun hm ↦ ha2 (by obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm; exact Ideal.mem_span_singleton.mpr ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩)",
            "    rw [← he]; change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 L) : L)) = 0",
            "    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]",
            "    refine padicValInt.eq_zero_of_not_dvd fun hd ↦ ?_",
            f"    exact (Int.not_even_iff_odd.mpr (Cubic{ft}.odd_norm_of_notMem_primesAboveTwo hmin hgen ha1' ha2')) (even_iff_two_dvd.mpr (by exact_mod_cast hd))",
            "  have hw_above2 : ∀ w : HeightOneSpectrum B, w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo → w = w₁ ∨ w = w₂ := fun w hw ↦ by",
            "    have h2w : (2 : B) ∈ w.asIdeal := by have h' : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw; rwa [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h'",
            "    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e",
            "    have h2 : (2 : 𝓞 L) ∈ w.asIdeal.map e := by simpa [map_ofNat] using Ideal.mem_map_of_mem e h2w",
            f"    rcases Cubic{ft}.eq_primesAboveTwo_of_two_mem hmin hgen hP h2 with hs | hs",
            "    · left; ext1; calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm",
            "        _ = Ideal.span {θ₁} := by rw [hs, Ideal.map_span, Set.image_singleton]",
            "    · right; ext1; calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm",
            "        _ = Ideal.span {θ₂} := by rw [hs, Ideal.map_span, Set.image_singleton]",
            f"  let uL : Lˣ := Units.map (AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom u",
            f"  have hpar := two_prime_parity_of_isSquare (L := L) w₁ w₂ rfl rfl h12 h21 hN₁ hN₂ hunit uL (by simpa [uL] using isSquare_norm_projFactor_curve{tag}Model u hN p0)",
            "  rw [mem_selmerGroupA_iff] at hS; have hSp0 := hS p0",
            "  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp0",
            "  by_cases hpar2 : (2 : ℤ) ∣ Multiplicative.toAdd (w₂.valuationOfNeZero uL)",
            "  · left; rw [mem_selmerGroupA_iff]; intro p; obtain rfl : p = p0 := Subsingleton.elim _ _",
            "    rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]; intro w _",
            "    by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo",
            "    · rcases hw_above2 w hw with rfl | rfl",
            "      · obtain ⟨k1, hk1⟩ := hpar; obtain ⟨k2, hk2⟩ := hpar2; exact ⟨k1 - " + str(f1) + " * k2, by omega⟩",
            "      · exact hpar2",
            "    · exact hSp0 w hw",
            "  · right",
            f"    have hprod_mk : ((u : curve{tag}Model.toAffine.M) * ({pi_nm} : curve{tag}Model.toAffine.M)) = ((u * {pi_nm} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) := rfl",
            "    rw [hprod_mk, mem_selmerGroupA_iff]; intro p; obtain rfl : p = p0 := Subsingleton.elim _ _",
            "    rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]; intro w _",
            f"    let piL : Lˣ := Units.map (AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom {pi_nm}",
        ])
        # Compute valuation of piL at w1, w2, and outside 2!
        # pi = +- θ₂ (when f1=2) or +- θ₁*θ₂ (when f0=f1=1)!
        idx_pair = pi_elems[0]["idx_pair"]
        if idx_pair == (None, 1):
            sgn_pi = 1 if p1_g["norm"] > 0 else -1
            pi_b_expr = "θ₂" if sgn_pi > 0 else "-θ₂"
            val_w1, val_w2 = 0, -1
        else:
            p01_pol = pari.lift(pari.Mod(p0_g["pol"] * p1_g["pol"], f_red))
            sgn_pi = 1 if _norm_of_pol(p01_pol, f_red) > 0 else -1
            pi_b_expr = "θ₁ * θ₂" if sgn_pi > 0 else "-(θ₁ * θ₂)"
            val_w1, val_w2 = -1, -1
        lines.extend([
            f"    have hpi_val : (piL : L) = algebraMap B L ({pi_b_expr}) := by",
            f"      change AdjoinRoot.projFactor _ _ p0 ({pi_nm} : curve{tag}Model.toAffine.A) = _",
            f"      rw [projFactor_{pi_nm} p0 hmin hθ, ← he]",
            "      simp only [map_neg, map_mul, θ₁, θ₂, RingEquiv.apply_symm_apply]",
            "      congr 1",
        ])
        if idx_pair == (None, 1):
            lines.append("      ring")
        else:
            # Show pi_ok_e = +- p0_e * p1_e in O_L
            p01_rhs = p0_g["pol"] * p1_g["pol"] * sgn_pi
            diff_p = pi_elems[0]["pol"] - p01_rhs
            q_d = _poly_div_exact_int(diff_p * (8 if idx == 2 else 1), f_red)
            if idx == 1:
                lines.append(f"      linear_combination ({_fmt_int_poly(q_d, 'θ')}) * Cubic{ft}.generator_eq hmin" if q_d != [0] else "      ring")
            else:
                lines.extend([
                    "      apply Subtype.ext",
                    f"      have h8 : (8 : L) * (({pi_ok_e} : 𝓞 L) : L) = (8 : L) * ((({'' if sgn_pi > 0 else '-'}({p0_e}) * ({p1_e})) : 𝓞 L) : L) := by",
                    f"        push_cast; rw [Cubic{ft}.coe_ω hmin]",
                    f"        linear_combination ({_fmt_int_poly(q_d, '(θ : L)')}) * Cubic{ft}.generator_eq_K hmin" if q_d != [0] else "        ring",
                    "      exact mul_left_cancel₀ (by norm_num : (8 : L) ≠ 0) h8",
                ])
        lines.extend([
            "    have hmap_mul : Units.map (AdjoinRoot.projFactor _ _ p0).toRingHom.toMonoidHom (u * " + pi_nm + ") = uL * piL := by simp [uL, piL]",
            "    rw [hmap_mul, map_mul, toAdd_mul]",
            "    have hθ₁0 : θ₁ ≠ 0 := fun h0 ↦ hne₁ (by rw [h0, Ideal.span_singleton_eq_bot])",
            "    have hθ₂0 : θ₂ ≠ 0 := fun h0 ↦ hne₂ (by rw [h0, Ideal.span_singleton_eq_bot])",
            f"    have hval_pi_w1 : Multiplicative.toAdd (w₁.valuationOfNeZero piL) = {val_w1} := by",
            f"      have hv : w₁.valuation L (piL : L) = WithZero.exp ({val_w1} : ℤ) := by",
            "        rw [hpi_val" + (", map_neg, Valuation.map_neg" if sgn_pi < 0 else "") + (
                ", (w₁.valuation_eq_one_iff_notMem (K := L)).mpr h21]; rfl"
                if idx_pair == (None, 1) else
                ", map_mul, map_mul, w₁.valuation_of_algebraMap, w₁.intValuation_singleton hθ₁0 rfl, (w₁.valuation_eq_one_iff_notMem (K := L)).mpr h21, mul_one]"
            ),
            "      have hm : ((w₁.valuationOfNeZero piL : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd (w₁.valuationOfNeZero piL)) := rfl",
            "      rw [← w₁.valuationOfNeZero_eq piL, hm, WithZero.exp_inj] at hv; exact hv",
            f"    have hval_pi_w2 : Multiplicative.toAdd (w₂.valuationOfNeZero piL) = {val_w2} := by",
            f"      have hv : w₂.valuation L (piL : L) = WithZero.exp ({val_w2} : ℤ) := by",
            "        rw [hpi_val" + (", map_neg, Valuation.map_neg" if sgn_pi < 0 else "") + (
                ", w₂.valuation_of_algebraMap, w₂.intValuation_singleton hθ₂0 rfl]"
                if idx_pair == (None, 1) else
                ", map_mul, map_mul, (w₂.valuation_eq_one_iff_notMem (K := L)).mpr h12, one_mul, w₂.valuation_of_algebraMap, w₂.intValuation_singleton hθ₂0 rfl]"
            ),
            "      have hm : ((w₂.valuationOfNeZero piL : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd (w₂.valuationOfNeZero piL)) := rfl",
            "      rw [← w₂.valuationOfNeZero_eq piL, hm, WithZero.exp_inj] at hv; exact hv",
            "    by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo",
            "    · rcases hw_above2 w hw with rfl | rfl",
            "      · rw [hval_pi_w1]; obtain ⟨k1, hk1⟩ := hpar; omega",
            "      · rw [hval_pi_w2]; omega",
            "    · have hnotw : (" + pi_b_expr + ") ∉ w.asIdeal := fun hmem ↦ hw (by",
            "        have h2mem : (2 : B) ∈ w.asIdeal := by",
            f"          have h2eq : (2 : B) = e.symm ({_emit_ok_elem(two_info['u_two_inv_coords'], idx, 'θ', f'(Cubic{ft}.ω hmin)')}) * ({'θ₁ ^ 2 * θ₂' if p0_g['e'] == 2 else 'θ₁ * θ₂'}) := by",
            f"            apply e.injective; simp only [map_ofNat, map_mul, map_pow, θ₁, θ₂, RingEquiv.apply_symm_apply]; exact Cubic{ft}.two_eq_mul_prod_p2 hmin",
            "          rw [h2eq]",
            "          " + (
                "exact w.asIdeal.mul_mem_left _ (w.asIdeal.mul_mem_left _ (by simpa using hmem))"
                if idx_pair == (None, 1) else
                "have hmul' : θ₁ ^ 2 * θ₂ = θ₁ * (θ₁ * θ₂) := by ring\n          rw [hmul']; exact w.asIdeal.mul_mem_left _ (w.asIdeal.mul_mem_left _ (by simpa using hmem))"
            ),
            "        change (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal",
            "        rwa [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat])",
            "      have hval_pi_w : Multiplicative.toAdd (w.valuationOfNeZero piL) = 0 := by",
            "        have hv : w.valuation L (piL : L) = WithZero.exp (0 : ℤ) := by rw [hpi_val, (w.valuation_eq_one_iff_notMem (K := L)).mpr hnotw]; rfl",
            "        have hm : ((w.valuationOfNeZero piL : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero piL)) := rfl",
            "        rw [← w.valuationOfNeZero_eq piL, hm, WithZero.exp_inj] at hv; exact hv",
            "      rw [hval_pi_w, add_zero]; exact hSp0 w hw",
            "",
        ])
    else:
        # Three primes above 2: (1, 1)^3 [431a1, 503a1, 503b1]
        p0_g, p1_g, p2_g = two_info["gens"]
        p0_e = _emit_ok_elem(p0_g["coords"], idx, "θ", f"(Cubic{ft}.ω hmin)")
        p1_e = _emit_ok_elem(p1_g["coords"], idx, "θ", f"(Cubic{ft}.ω hmin)")
        p2_e = _emit_ok_elem(p2_g["coords"], idx, "θ", f"(Cubic{ft}.ω hmin)")
        pi12_nm = f"unitPi12_{tag}"
        pi13_nm = f"unitPi13_{tag}"
        lines.extend([
            "open scoped Classical in",
            f"theorem mem_selmerGroupA_empty_or_mul_pi_{tag} {{ι : Type*}} (Loc : ι → Type*)",
            "    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)]",
            f"    {{m : curve{tag}Model.toAffine.M}} (hm : m ∈ curve{tag}Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) :",
            f"    m ∈ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ ∨",
            f"      m * ({pi12_nm} : curve{tag}Model.toAffine.M) ∈ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ ∨",
            f"      m * ({pi13_nm} : curve{tag}Model.toAffine.M) ∈ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ ∨",
            f"      m * (({pi12_nm} * {pi13_nm} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) ∈ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by",
            "  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩",
            f"  have hS := curve{tag}Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)",
            f"    ({v_a2}) ({v_a4}) ({v_a6}) (fun _ hv ↦ exp_neg_one_le_valuation_discr_curve{tag}Model_of_notMem hv) hm",
            f"  have hN := ((curve{tag}Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1",
            "  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m",
            f"  let p0 : curve{tag}Model.toAffine.f.Factors := default",
            f"  let L := AdjoinRoot (p0 : ℚ[X])",
            f"  let B := curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p0",
            f"  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_curve{tag}Model p0",
            f"  let e := factorEquivCurve{tag}Model p0",
            f"  have he := algebraMap_factorEquivCurve{tag}Model p0",
            f"  let θ₁ : B := e.symm ({p0_e})",
            f"  let θ₂ : B := e.symm ({p1_e})",
            f"  let θ₃ : B := e.symm ({p2_e})",
        ])
        for k_i, (th_s, pe_s) in enumerate([("θ₁", p0_e), ("θ₂", p1_e), ("θ₃", p2_e)]):
            lines.extend([
                f"  have hmax{k_i} : (Ideal.span {{{th_s}}} : Ideal B).IsMaximal := by",
                f"    have h := Ideal.map_isMaximal_of_equiv e.symm (I := Ideal.span {{{pe_s}}}) (Cubic{ft}.isMaximal_span_p2_{k_i} hmin hgen)",
                "    rwa [Ideal.map_span, Set.image_singleton] at h",
                f"  have hne{k_i} : (Ideal.span {{{th_s}}} : Ideal B) ≠ ⊥ := fun hb ↦ by",
                f"    have h0 := e.symm.injective (by simpa [{th_s}] using Ideal.span_singleton_eq_bot.mp hb)",
                f"    have hN := Cubic{ft}.norm_p2_{k_i} hmin hgen; rw [h0, map_zero] at hN; norm_num at hN",
                f"  let w{k_i} : HeightOneSpectrum B := ⟨Ideal.span {{{th_s}}}, hmax{k_i}.isPrime, hne{k_i}⟩",
            ])
        for (i, j, ti, tj) in [(0, 1, "θ₁", "θ₂"), (0, 2, "θ₁", "θ₃"), (1, 2, "θ₂", "θ₃")]:
            lines.extend([
                f"  have h{i}{j} : {ti} ∉ w{j}.asIdeal := fun hm ↦ by",
                f"    have heq := hmax{i}.eq_of_le hmax{j}.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hm)",
                f"    have hmap := congrArg (Ideal.map e) heq",
                f"    simp only [w{i}, w{j}, Ideal.map_span, Set.image_singleton, {ti}, {tj}, RingEquiv.apply_symm_apply] at hmap",
                f"    exact Cubic{ft}.span_p2_{i}_ne_span_p2_{j} hmin hgen hmap",
                f"  have h{j}{i} : {tj} ∉ w{i}.asIdeal := fun hm ↦ by",
                f"    have heq := hmax{j}.eq_of_le hmax{i}.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hm)",
                f"    have hmap := congrArg (Ideal.map e) heq",
                f"    simp only [w{i}, w{j}, Ideal.map_span, Set.image_singleton, {ti}, {tj}, RingEquiv.apply_symm_apply] at hmap",
                f"    exact Cubic{ft}.span_p2_{i}_ne_span_p2_{j} hmin hgen hmap.symm",
            ])
        for k_i, (th_s, pe_s, pg) in enumerate([("θ₁", p0_e, p0_g), ("θ₂", p1_e, p1_g), ("θ₃", p2_e, p2_g)]):
            lines.extend([
                f"  have hN{k_i} : padicValRat 2 (Algebra.norm ℚ (algebraMap B L {th_s})) = 1 := by",
                f"    have he' : algebraMap B L {th_s} = (({pe_s} : 𝓞 L) : L) := by rw [← he]; simp [{th_s}]",
                f"    rw [he', ← Algebra.coe_norm_int, Cubic{ft}.norm_p2_{k_i} hmin hgen]",
                "    " + ("rw [show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]; exact padicValRat.self (by norm_num)" if pg["norm"] == -2 else "simpa using padicValRat.self (p := 2) (by norm_num)"),
            ])
        lines.extend([
            "  have hunit : ∀ a : B, a ∉ w0.asIdeal → a ∉ w1.asIdeal → a ∉ w2.asIdeal → padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0 := fun a ha0 ha1 ha2 ↦ by",
            f"    have ha0' : e a ∉ Ideal.span {{{p0_e}}} := fun hm ↦ ha0 (by obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm; exact Ideal.mem_span_singleton.mpr ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩)",
            f"    have ha1' : e a ∉ Ideal.span {{{p1_e}}} := fun hm ↦ ha1 (by obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm; exact Ideal.mem_span_singleton.mpr ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩)",
            f"    have ha2' : e a ∉ Ideal.span {{{p2_e}}} := fun hm ↦ ha2 (by obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm; exact Ideal.mem_span_singleton.mpr ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩)",
            "    rw [← he]; change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 L) : L)) = 0",
            "    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]",
            "    refine padicValInt.eq_zero_of_not_dvd fun hd ↦ ?_",
            f"    exact (Int.not_even_iff_odd.mpr (Cubic{ft}.odd_norm_of_notMem_primesAboveTwo hmin hgen ha0' ha1' ha2')) (even_iff_two_dvd.mpr (by exact_mod_cast hd))",
            "  have hw_above2 : ∀ w : HeightOneSpectrum B, w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo → w = w0 ∨ w = w1 ∨ w = w2 := fun w hw ↦ by",
            "    have h2w : (2 : B) ∈ w.asIdeal := by have h' : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw; rwa [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h'",
            "    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e",
            "    have h2 : (2 : 𝓞 L) ∈ w.asIdeal.map e := by simpa [map_ofNat] using Ideal.mem_map_of_mem e h2w",
            f"    rcases Cubic{ft}.eq_primesAboveTwo_of_two_mem hmin hgen hP h2 with hs | hs | hs",
            "    · left; ext1; calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm",
            "        _ = Ideal.span {θ₁} := by rw [hs, Ideal.map_span, Set.image_singleton]",
            "    · right; left; ext1; calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm",
            "        _ = Ideal.span {θ₂} := by rw [hs, Ideal.map_span, Set.image_singleton]",
            "    · right; right; ext1; calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm",
            "        _ = Ideal.span {θ₃} := by rw [hs, Ideal.map_span, Set.image_singleton]",
            f"  let uL : Lˣ := Units.map (AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom u",
            f"  have hpar := three_prime_parity_of_isSquare (L := L) w0 w1 w2 rfl rfl rfl h01 h02 h12 hN0 hN1 hN2 hunit uL (by simpa [uL] using isSquare_norm_projFactor_curve{tag}Model u hN p0)",
            "  rw [mem_selmerGroupA_iff] at hS; have hSp0 := hS p0",
            "  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp0",
            "  have hθ0_ne : θ₁ ≠ 0 := fun h0 ↦ hne0 (by rw [h0, Ideal.span_singleton_eq_bot])",
            "  have hθ1_ne : θ₂ ≠ 0 := fun h0 ↦ hne1 (by rw [h0, Ideal.span_singleton_eq_bot])",
            "  have hθ2_ne : θ₃ ≠ 0 := fun h0 ↦ hne2 (by rw [h0, Ideal.span_singleton_eq_bot])",
            "  have hval_b : ∀ (w : HeightOneSpectrum B) (x : B) (xL : Lˣ), (xL : L) = algebraMap B L x →",
            "      w.valuation L (algebraMap B L x) = WithZero.exp (0 : ℤ) → Multiplicative.toAdd (w.valuationOfNeZero xL) = 0 := by",
            "    intro w x xL hx hv",
            "    have h1 : w.valuation L (xL : L) = WithZero.exp (0 : ℤ) := by rw [hx, hv]",
            "    have hm : ((w.valuationOfNeZero xL : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero xL)) := rfl",
            "    rw [← w.valuationOfNeZero_eq xL, hm, WithZero.exp_inj] at h1; exact h1",
            f"  have h2eq_B : (2 : B) = e.symm ({_emit_ok_elem(two_info['u_two_inv_coords'], idx, 'θ', f'(Cubic{ft}.ω hmin)')}) * (θ₁ * θ₂ * θ₃) := by",
            f"    apply e.injective; simp only [map_ofNat, map_mul, θ₁, θ₂, θ₃, RingEquiv.apply_symm_apply]; exact Cubic{ft}.two_eq_mul_prod_p2 hmin",
            "  have hnot_out : ∀ (w : HeightOneSpectrum B), w ∉ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo →",
            "      θ₁ ∉ w.asIdeal ∧ θ₂ ∉ w.asIdeal ∧ θ₃ ∉ w.asIdeal := fun w hw ↦ by",
            "    have hnot2 : (2 : B) ∉ w.asIdeal := fun h2m ↦ hw (by",
            "      change (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal",
            "      rwa [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat])",
            "    refine ⟨fun h0 ↦ hnot2 ?_, fun h1 ↦ hnot2 ?_, fun h2 ↦ hnot2 ?_⟩",
            "    · rw [h2eq_B]; exact w.asIdeal.mul_mem_left _ (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _ h0))",
            "    · rw [h2eq_B]; exact w.asIdeal.mul_mem_left _ (w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_left _ h1))",
            "    · rw [h2eq_B]; exact w.asIdeal.mul_mem_left _ (w.asIdeal.mul_mem_left _ h2)",
        ])
        # Compute pi12 and pi13 as +- θ₁*θ₂ and +- θ₁*θ₃
        for pe_idx, (pe, var_L, th_a, th_b, ia, ib) in enumerate([
            (pi_elems[0], "pi12L", "θ₁", "θ₂", 0, 1),
            (pi_elems[1], "pi13L", "θ₁", "θ₃", 0, 2),
        ]):
            p_nm = f"unit{pe['name']}_{tag}"
            p_ok_e = _emit_ok_elem(pe["coords"], idx, "θ", f"(Cubic{ft}.ω hmin)")
            pa_e = [p0_e, p1_e, p2_e][ia]
            pb_e = [p0_e, p1_e, p2_e][ib]
            pab_pol = pari.lift(pari.Mod(two_info["gens"][ia]["pol"] * two_info["gens"][ib]["pol"], f_red))
            sgn_p = 1 if _norm_of_pol(pab_pol, f_red) > 0 else -1
            rhs_b = f"{th_a} * {th_b}" if sgn_p > 0 else f"-({th_a} * {th_b})"
            diff_p = pe["pol"] - two_info["gens"][ia]["pol"] * two_info["gens"][ib]["pol"] * sgn_p
            q_d = _poly_div_exact_int(diff_p * 8, f_red)
            lines.extend([
                f"  let {var_L} : Lˣ := Units.map (AdjoinRoot.projFactor curve{tag}Model.toAffine.f_ne_zero curve{tag}Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom {p_nm}",
                f"  have h{var_L}_val : ({var_L} : L) = algebraMap B L ({rhs_b}) := by",
                f"    change AdjoinRoot.projFactor _ _ p0 ({p_nm} : curve{tag}Model.toAffine.A) = _",
                f"    rw [projFactor_{p_nm} p0 hmin hθ, ← he]",
                f"    simp only [map_neg, map_mul, {th_a}, {th_b}, RingEquiv.apply_symm_apply]; congr 1",
                "    apply Subtype.ext",
                f"    have h8 : (8 : L) * (({p_ok_e} : 𝓞 L) : L) = (8 : L) * ((({'' if sgn_p > 0 else '-'}({pa_e}) * ({pb_e})) : 𝓞 L) : L) := by",
                f"      push_cast; rw [Cubic{ft}.coe_ω hmin]",
                f"      linear_combination ({_fmt_int_poly(q_d, '(θ : L)')}) * Cubic{ft}.generator_eq_K hmin" if q_d != [0] else "      ring",
                "    exact mul_left_cancel₀ (by norm_num : (8 : L) ≠ 0) h8",
            ])
            # Valuations of var_L at w0, w1, w2 and outside 2
            for wk_i, (wk, exp_v) in enumerate([("w0", -1 if 0 in (ia, ib) else 0), ("w1", -1 if 1 in (ia, ib) else 0), ("w2", -1 if 2 in (ia, ib) else 0)]):
                lines.append(f"  have hval_{var_L}_{wk} : Multiplicative.toAdd ({wk}.valuationOfNeZero {var_L}) = {exp_v} := by")
                lines.append(f"    have hv : {wk}.valuation L ({var_L} : L) = WithZero.exp ({exp_v} : ℤ) := by")
                neg_rw = ", map_neg, Valuation.map_neg" if sgn_p < 0 else ""
                if wk_i == ia:
                    not_h = f"h{ib}{ia}"
                    th_ne = f"hθ{ia}_ne"
                    lines.append(f"      rw [h{var_L}_val{neg_rw}, map_mul, map_mul, {wk}.valuation_of_algebraMap, {wk}.intValuation_singleton {th_ne} rfl, ({wk}.valuation_eq_one_iff_notMem (K := L)).mpr {not_h}, mul_one]")
                elif wk_i == ib:
                    not_h = f"h{ia}{ib}"
                    th_ne = f"hθ{ib}_ne"
                    lines.append(f"      rw [h{var_L}_val{neg_rw}, map_mul, map_mul, ({wk}.valuation_eq_one_iff_notMem (K := L)).mpr {not_h}, one_mul, {wk}.valuation_of_algebraMap, {wk}.intValuation_singleton {th_ne} rfl]")
                else:
                    lines.append(f"      rw [h{var_L}_val{neg_rw}, map_mul, map_mul, ({wk}.valuation_eq_one_iff_notMem (K := L)).mpr h{ia}{wk_i}, ({wk}.valuation_eq_one_iff_notMem (K := L)).mpr h{ib}{wk_i}, mul_one]; rfl")
                lines.append(f"    have hm : (({wk}.valuationOfNeZero {var_L} : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ({wk}.valuationOfNeZero {var_L})) := rfl")
                lines.append(f"    rw [← {wk}.valuationOfNeZero_eq {var_L}, hm, WithZero.exp_inj] at hv; exact hv")
            lines.extend([
                f"  have hval_{var_L}_out : ∀ w : HeightOneSpectrum B, w ∉ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo → Multiplicative.toAdd (w.valuationOfNeZero {var_L}) = 0 := fun w hw ↦ by",
                "    obtain ⟨h0, h1, h2⟩ := hnot_out w hw",
                f"    have hv : w.valuation L ({var_L} : L) = WithZero.exp (0 : ℤ) := by",
                f"      rw [h{var_L}_val{', map_neg, Valuation.map_neg' if sgn_p < 0 else ''}, map_mul, map_mul, (w.valuation_eq_one_iff_notMem (K := L)).mpr h{ia}, (w.valuation_eq_one_iff_notMem (K := L)).mpr h{ib}, mul_one]; rfl",
                f"    have hm : ((w.valuationOfNeZero {var_L} : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero {var_L})) := rfl",
                f"    rw [← w.valuationOfNeZero_eq {var_L}, hm, WithZero.exp_inj] at hv; exact hv",
            ])

        # 4-way case split on parity of (v_w1, v_w2)!
        lines.extend([
            "  by_cases hp1 : (2 : ℤ) ∣ Multiplicative.toAdd (w1.valuationOfNeZero uL)",
            "  · by_cases hp2 : (2 : ℤ) ∣ Multiplicative.toAdd (w2.valuationOfNeZero uL)",
            "    · left; rw [mem_selmerGroupA_iff]; intro p; obtain rfl : p = p0 := Subsingleton.elim _ _",
            "      rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]; intro w _",
            "      by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo",
            "      · rcases hw_above2 w hw with rfl | rfl | rfl",
            "        · obtain ⟨k0, hk0⟩ := hpar; obtain ⟨k1, hk1⟩ := hp1; obtain ⟨k2, hk2⟩ := hp2; exact ⟨k0 - k1 - k2, by omega⟩",
            "        · exact hp1",
            "        · exact hp2",
            "      · exact hSp0 w hw",
            "    · right; right; left",
            f"      change ((u * {pi13_nm} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) ∈ _",
            "      rw [mem_selmerGroupA_iff]; intro p; obtain rfl : p = p0 := Subsingleton.elim _ _",
            "      rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]; intro w _",
            f"      have hm : Units.map (AdjoinRoot.projFactor _ _ p0).toRingHom.toMonoidHom (u * {pi13_nm}) = uL * pi13L := by simp [uL, pi13L]",
            "      rw [hm, map_mul, toAdd_mul]",
            "      by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo",
            "      · rcases hw_above2 w hw with rfl | rfl | rfl",
            "        · rw [hval_pi13L_w0]; obtain ⟨k0, hk0⟩ := hpar; obtain ⟨k1, hk1⟩ := hp1; omega",
            "        · rw [hval_pi13L_w1, add_zero]; exact hp1",
            "        · rw [hval_pi13L_w2]; omega",
            "      · rw [hval_pi13L_out w hw, add_zero]; exact hSp0 w hw",
            "  · by_cases hp2 : (2 : ℤ) ∣ Multiplicative.toAdd (w2.valuationOfNeZero uL)",
            "    · right; left",
            f"      change ((u * {pi12_nm} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) ∈ _",
            "      rw [mem_selmerGroupA_iff]; intro p; obtain rfl : p = p0 := Subsingleton.elim _ _",
            "      rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]; intro w _",
            f"      have hm : Units.map (AdjoinRoot.projFactor _ _ p0).toRingHom.toMonoidHom (u * {pi12_nm}) = uL * pi12L := by simp [uL, pi12L]",
            "      rw [hm, map_mul, toAdd_mul]",
            "      by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo",
            "      · rcases hw_above2 w hw with rfl | rfl | rfl",
            "        · rw [hval_pi12L_w0]; obtain ⟨k0, hk0⟩ := hpar; obtain ⟨k2, hk2⟩ := hp2; omega",
            "        · rw [hval_pi12L_w1]; omega",
            "        · rw [hval_pi12L_w2, add_zero]; exact hp2",
            "      · rw [hval_pi12L_out w hw, add_zero]; exact hSp0 w hw",
            "    · right; right; right",
            f"      change ((u * ({pi12_nm} * {pi13_nm}) : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) ∈ _",
            "      rw [mem_selmerGroupA_iff]; intro p; obtain rfl : p = p0 := Subsingleton.elim _ _",
            "      rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]; intro w _",
            f"      have hm : Units.map (AdjoinRoot.projFactor _ _ p0).toRingHom.toMonoidHom (u * ({pi12_nm} * {pi13_nm})) = uL * (pi12L * pi13L) := by simp [uL, pi12L, pi13L]",
            "      rw [hm, map_mul, map_mul, toAdd_mul, toAdd_mul]",
            "      by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo",
            "      · rcases hw_above2 w hw with rfl | rfl | rfl",
            "        · rw [hval_pi12L_w0, hval_pi13L_w0]; obtain ⟨k0, hk0⟩ := hpar; omega",
            "        · rw [hval_pi12L_w1, hval_pi13L_w1]; omega",
            "        · rw [hval_pi12L_w2, hval_pi13L_w2]; omega",
            "      · rw [hval_pi12L_out w hw, hval_pi13L_out w hw, add_zero, add_zero]; exact hSp0 w hw",
            "",
        ])

    # `#A(∅, 2) = 4` (if r2=1) or `8` (if r2=0)
    card_A = 4 if r2 == 1 else 8
    urank = 1 if r2 == 1 else 2
    urank_name = "units_rank_eq_one" if r2 == 1 else "units_rank_eq_two"
    lines.extend([
        f"theorem card_selmerGroupA_empty_curve{tag}Model : Nat.card (curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = {card_A} := by",
        f"  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve{tag}Model (default : curve{tag}Model.toAffine.f.Factors)",
        f"  have hu : finrank ℤ (Additive (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = {urank} :=",
        f"    (finrank_units_integralClosure ℚ _).trans (Cubic{ft}.{urank_name} hmin hgen)",
    ])
    if h == 1:
        lines.extend([
            f"  have hpid : IsPrincipalIdealRing (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=",
            f"    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic{ft}.classNumber_eq_one hmin hgen)",
            f"  have hc : Nat.card (ClassGroup (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by",
            "    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]",
            f"  have hk : Nat.card (powMonoidHom 2 : ClassGroup (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →* _).ker = 1 := by",
            f"    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 : ClassGroup (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →* _).ker).trans hc.le",
            f"    have h2 : 0 < Nat.card (powMonoidHom 2 : ClassGroup (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →* _).ker := Nat.card_pos",
            "    omega",
        ])
    else:
        lines.extend([
            f"  have hk : Nat.card (powMonoidHom 2 : ClassGroup (curve{tag}Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →* _).ker = 1 :=",
            f"    card_ker_powMonoidHom_two_integralClosure_eq_one ℚ (AdjoinRoot ((default : curve{tag}Model.toAffine.f.Factors) : ℚ[X])) (by decide : Odd 3) (Cubic{ft}.classGroup_pow_three_eq_one hmin hgen)",
        ])
    lines.extend([
        "  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]; norm_num",
        "",
    ])

    # Local obstructions!
    # A. Real obstruction (if r1 == 3: 443a1 and 557a1)
    if real_info is not None:
        lo, hi = real_info["lo"], real_info["hi"]
        lines.extend([
            f"theorem f_baseChange_real_{tag} :",
            f"    (curve{tag}Model.baseChange ℝ).toAffine.f = X ^ 3 + C {_fmt_rat_expr(a2_s)} * X ^ 2 + C {_fmt_rat_expr(a4_s)} * X + C {_fmt_rat_expr(a6_s)} := by",
            f"  rw [baseChange_f, f_curve{tag}Model]",
            "  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]",
            "  norm_num",
            "",
            f"theorem exists_smallest_root_curve{tag}Model : ∃ e : ℝ, (curve{tag}Model.baseChange ℝ).toAffine.f.eval e = 0 ∧",
            f"    (∀ x, (curve{tag}Model.baseChange ℝ).toAffine.f.eval x = 0 → e ≤ x) ∧ {_fmt_rat_expr(lo)} ≤ e ∧ e ≤ {_fmt_rat_expr(hi)} := by",
            f"  have hP0 := (curve{tag}Model.baseChange ℝ).toAffine.monic_f.ne_zero",
            f"  have hP := f_baseChange_real_{tag}",
            f"  obtain ⟨x₀, hx₀, hx₀P⟩ : ∃ x₀ ∈ Set.Icc ({_fmt_rat_expr(lo)} : ℝ) {_fmt_rat_expr(hi)}, (curve{tag}Model.baseChange ℝ).toAffine.f.eval x₀ = 0 := by",
            f"    have h := intermediate_value_Icc (by norm_num : ({_fmt_rat_expr(lo)} : ℝ) ≤ {_fmt_rat_expr(hi)}) ((curve{tag}Model.baseChange ℝ).toAffine.f.continuous.continuousOn)",
            "    refine h ⟨?_, ?_⟩ <;> simp only [hP, eval_add, eval_mul, eval_pow, eval_X, eval_C] <;> norm_num",
            f"  have hmem : x₀ ∈ (curve{tag}Model.baseChange ℝ).toAffine.f.roots.toFinset := by simpa [Multiset.mem_toFinset, mem_roots hP0] using hx₀P",
            f"  set e := (curve{tag}Model.baseChange ℝ).toAffine.f.roots.toFinset.min' ⟨x₀, hmem⟩",
            "  have he_rt : (curve" + tag + "Model.baseChange ℝ).toAffine.f.eval e = 0 := by",
            "    have := Finset.min'_mem _ ⟨x₀, hmem⟩; simpa [Multiset.mem_toFinset, mem_roots hP0] using this",
            "  have he_min : ∀ x, (curve" + tag + "Model.baseChange ℝ).toAffine.f.eval x = 0 → e ≤ x := fun x hx ↦",
            "    Finset.min'_le _ _ (by simpa [Multiset.mem_toFinset, mem_roots hP0] using hx)",
            f"  have he_hi : e ≤ {_fmt_rat_expr(hi)} := le_trans (he_min x₀ hx₀P) hx₀.2",
            f"  have he_lo : {_fmt_rat_expr(lo)} ≤ e := by",
            "    by_contra hlt; push Not at hlt",
            "    have hval : (curve" + tag + "Model.baseChange ℝ).toAffine.f.eval e < 0 := by",
            "      rw [hP]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]",
            # Since f(x) is strictly < 0 for all x < lo (cubic with leading coeff +1 and all roots >= lo!),
            # verify f(x) = (x - lo)*(x^2 + ...) + f(lo) < 0 for x < lo using quadratic completion of square!
        ])
        # Compute f(x) - f(lo) = (x - lo) * (x^2 + p1*x + p0), where x^2 + p1*x + p0 > 0 on (-∞, lo]!
        f_lo_val = lo**3 + a2_s * lo**2 + a4_s * lo + a6_s
        p1_q = a2_s + lo
        p0_q = a4_s + a2_s * lo + lo**2
        # Check discriminant of x^2 + p1*x + p0:
        # On 443a1: roots are -5.37, -5.35, +10.47; for x < lo <= -5.37:
        # (x - lo) < 0, and x^2 + p1*x + p0 = (x - r2)*(x - r3) + ... > 0 since BOTH other roots are > lo!
        # Verify: p1_q^2 - 4*p0_q might be > 0, so write x = lo - s (s > 0):
        # f(lo - s) = f(lo) - s * (3*lo^2 + 2*a2_s*lo + a4_s) + s^2 * (3*lo + a2_s) - s^3!
        # Wait: check signs of c1 = f'(lo) > 0, c2 = 3*lo + a2_s < 0, c3 = -1 < 0!
        c1_lo = 3 * lo**2 + 2 * a2_s * lo + a4_s
        c2_lo = 3 * lo + a2_s
        assert f_lo_val < 0 and c1_lo > 0 and c2_lo < 0, f"{spec.label}: Taylor at lo={lo} failed: {f_lo_val}, {c1_lo}, {c2_lo}"
        lines.extend([
            f"      set s : ℝ := {_fmt_rat_expr(lo)} - e",
            "      have hs : 0 < s := sub_pos.mpr hlt",
            f"      have hrel : e ^ 3 + {_fmt_rat_expr(a2_s)} * e ^ 2 + {_fmt_rat_expr(a4_s)} * e + {_fmt_rat_expr(a6_s)} =",
            f"          ({_fmt_rat_expr(f_lo_val)}) - ({_fmt_rat_expr(c1_lo)}) * s + ({_fmt_rat_expr(c2_lo)}) * s ^ 2 - s ^ 3 := by dsimp only [s]; ring",
            "      rw [hrel]; nlinarith [sq_nonneg s, pow_pos hs 3]",
            "    linarith",
            "  exact ⟨e, he_rt, he_min, he_lo, he_hi⟩",
            "",
        ])

        # Helper to prove real-killed classes are NOT in localCondition ℝ!
        for cl in classes:
            if cl["kill"] != "real":
                continue
            # Express unit element as product of unitEta/unitPi
            u_prod_expr = " * ".join(f"unit{gn}_{tag}" for gn in cl["gen_names"])
            ur = cl["u_of_r_fr"]
            # Prove u_of_r(e) < 0 on [lo, hi] via Bernstein/quadratic!
            # Substitute e = lo + t (0 <= t <= hi - lo): u(lo + t) = A0 + A1*t + A2*t^2
            # Wait: Bernstein in s = hi - e >= 0, t = e - lo >= 0, s + t = L = hi - lo:
            # L^2 * (ur[0] + ur[1]*e + ur[2]*e^2) = B0*s^2 + B1*s*t + B2*t^2!
            L_iv = hi - lo
            B0 = (L_iv ** 2) * (ur[0] + ur[1] * lo + ur[2] * lo * lo)
            B2 = (L_iv ** 2) * (ur[0] + ur[1] * hi + ur[2] * hi * hi)
            B1 = 2 * (L_iv ** 2) * (ur[0] + ur[1] * (lo + hi) / 2 + ur[2] * lo * hi)
            assert B0 < 0 and B2 < 0 and B1 <= 0, f"{spec.label} {cl['name']}: Bernstein not neg: {B0}, {B1}, {B2}"
            # Also relate proj of u_prod_expr at evalA_root to ur[0] + ur[1]*e + ur[2]*e^2!
            # In A_R, mapA ℝ u_prod_expr = poly(T_R) mod f(T_R), and evalA he (T_R) = e!
            # Check polynomial quotient of u_prod_expr(ch_t(4r)) - ur(r) by f_4r_pol!
            # Better: evaluate directly: evalA he (mapA ℝ (tA)) = t_of_r_fr(e), so evalA he (mapA ℝ u) = u_poly(t_of_r_fr(e))!
            # Since f(e) = 0, u_poly(t_of_r(e)) = ur(e) + Q(e) * (4*e^3 + b2*e^2 + 2*b4*e + b6)!
            u_at_tr = pari.subst(cl["pol"], "x", sum(pari(f"({q.numerator}/{q.denominator})*x^{i}") for i, q in enumerate(t_of_r_fr)))
            ur_pol = sum(pari(f"({q.numerator}/{q.denominator})*x^{i}") for i, q in enumerate(ur))
            diff_ur = u_at_tr - ur_pol
            rem_ur = pari.divrem(diff_ur, f_4r_pol)
            assert rem_ur[1] == 0
            q_ur_fr = _poly_to_fracs(rem_ur[0], _safe_deg(rem_ur[0]))
            q_ur_str = " + ".join(f"({_fmt_rat_expr(q)}) * e ^ {i}" for i, q in enumerate(q_ur_fr) if q != 0) or "0"

            lines.extend([
                f"theorem {cl['name']}_{tag}_notMem_real :",
                f"    ((({u_prod_expr} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M)) ∉ curve{tag}Model.toAffine.localCondition ℝ := by",
                f"  obtain ⟨e, he, hmin, hlo, hhi⟩ := exists_smallest_root_curve{tag}Model",
                f"  intro hloc",
                f"  have hR := ((mem_localCondition_real_iff curve{tag}Model.toAffine he hmin _).mp hloc).2",
                "  rw [localRes_mk, evalM_mk_eq_one_iff_real] at hR",
                f"  have hroot : curve{tag}Model.toAffine.mapA ℝ (AdjoinRoot.root curve{tag}Model.toAffine.f) = AdjoinRoot.root (curve{tag}Model.baseChange ℝ).toAffine.f := by",
                "    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]",
                f"  have hfe : 4 * e ^ 3 + ({b2}) * e ^ 2 + ({2 * b4}) * e + ({b6}) = 0 := by",
                f"    rw [f_baseChange_real_{tag}] at he; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at he; linarith",
                f"  have hval : (curve{tag}Model.baseChange ℝ).toAffine.evalA he (curve{tag}Model.toAffine.mapA ℝ (({u_prod_expr} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.A)) =",
                f"      {_fmt_rat_expr(ur[0])} + {_fmt_rat_expr(ur[1])} * e + {_fmt_rat_expr(ur[2])} * e ^ 2 := by",
                "    simp only [Units.val_mul, " + ", ".join(f"val_unit{gn}_{tag}" for gn in cl["gen_names"]) + (f", ωA{tag}" if idx == 2 else "") + f", tA{tag}, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, hroot, evalA_root]",
                "    simp only [mapA_algebraMap, evalA_algebraMap, map_div₀, map_neg, map_one, map_ofNat]",
                f"    linear_combination ({q_ur_str}) * hfe",
                "  have hlt : " + f"{_fmt_rat_expr(ur[0])} + {_fmt_rat_expr(ur[1])} * e + {_fmt_rat_expr(ur[2])} * e ^ 2 < 0 := by",
                f"    set s : ℝ := {_fmt_rat_expr(hi)} - e",
                f"    set t : ℝ := e - {_fmt_rat_expr(lo)}",
                "    have hs : 0 ≤ s := sub_nonneg.mpr hhi",
                "    have ht : 0 ≤ t := sub_nonneg.mpr hlo",
                f"    have hst : s + t = {_fmt_rat_expr(L_iv)} := by dsimp only [s, t]; ring",
                f"    have hid : ({_fmt_rat_expr(L_iv ** 2)} : ℝ) * ({_fmt_rat_expr(ur[0])} + {_fmt_rat_expr(ur[1])} * e + {_fmt_rat_expr(ur[2])} * e ^ 2) =",
                f"        ({_fmt_rat_expr(B0)}) * s ^ 2 + ({_fmt_rat_expr(B1)}) * s * t + ({_fmt_rat_expr(B2)}) * t ^ 2 := by dsimp only [s, t]; ring",
                "    have hpos_st : 0 < s ^ 2 + t ^ 2 := by nlinarith",
                "    nlinarith [mul_nonneg hs ht, sq_nonneg s, sq_nonneg t]",
                "  change 0 < (curve" + tag + "Model.baseChange ℝ).toAffine.evalA he (curve" + tag + "Model.toAffine.mapA ℝ _) at hR",
                "  linarith",
                "",
            ])

    # B. 2-adic obstructions!
    lines.extend([
        f"noncomputable abbrev placeTwo{tag} : HeightOneSpectrum (𝓞 ℚ) :=",
        "  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)",
        "",
    ])

    # Emit reductionMod{M} and div_two_mem helpers for the exact needed modulus!
    if n_q2_roots in (0, 1):
        max_M = max((cl["M"] for cl in classes if cl["kill"].startswith("mod")), default=4)
        # Note: if n_q2_roots == 1, four_mul_root_mem_and_mod8 uses ZMod 8!
        if n_q2_roots == 1 or max_M == 8:
            mod_k, mod_val = 3, 8
            mHalf = 4
        else:
            mod_k, mod_val = 2, 4
            mHalf = 2
        # Always emit ZMod 8 for n_q2_roots==0 too? Wait: check if eval_f_ne_zero needs ZMod 8!
        # Let's check what modulus eval_f_ne_zero needs: always safe with ZMod 8 (3 bits, tiny)!
        mod_k, mod_val, mHalf = 3, 8, 4

        lines.extend([
            f"noncomputable def reductionModEight{tag} : placeTwo{tag}.adicCompletionIntegers ℚ →+* ZMod 8 :=",
            "  ((ZMod.ringEquivCongr (by norm_num : 2 ^ 3 = 8)).toRingHom.comp",
            "    (PadicInt.toZModPow (p := ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) 3)).comp",
            "    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm)",
            "",
            f"noncomputable def reductionModFour{tag} : placeTwo{tag}.adicCompletionIntegers ℚ →+* ZMod 4 :=",
            f"  (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4)).comp reductionModEight{tag}",
            "",
            f"private theorem zmod8_cast_eq_zero_{tag} : ∀ z : ZMod (2 ^ 3), (4 : ZMod (2 ^ 3)) * z = 0 → (ZMod.cast z : ZMod (2 ^ 1)) = 0 := by decide",
            "",
            f"theorem div_two_mem_of_four_mul_{tag} (a : placeTwo{tag}.adicCompletionIntegers ℚ)",
            f"    (h : 4 * reductionModEight{tag} a = 0) : (a : placeTwo{tag}.adicCompletion ℚ) / 2 ∈ placeTwo{tag}.adicCompletionIntegers ℚ := by",
            "  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩",
            "  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩",
            "  let e := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p2",
            "  let x : ℤ_[p2] := e.symm a",
            "  have h1 : PadicInt.toZModPow 1 x = 0 := by",
            "    rw [← PadicInt.cast_toZModPow 1 3 (by decide) x]",
            "    have hx8 : (4 : ZMod (2 ^ 3)) * PadicInt.toZModPow 3 x = 0 := by",
            "      have hc := congrArg (ZMod.ringEquivCongr (by norm_num : 2 ^ 3 = 8)).symm h",
            f"      simp only [reductionModEight{tag}, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat, map_zero, RingEquiv.symm_apply_apply] at hc",
            "      exact hc",
            f"    exact zmod8_cast_eq_zero_{tag} (PadicInt.toZModPow 3 x) hx8",
            "  have hmem : x ∈ Ideal.span {(2 : ℤ_[p2]) ^ 1} := (SetLike.ext_iff.mp (PadicInt.ker_toZModPow 1) x).mp h1",
            "  rw [pow_one, Ideal.mem_span_singleton] at hmem; obtain ⟨b, hb⟩ := hmem",
            "  have ha : a = e (2 * b) := by simpa [x] using congrArg e hb",
            f"  have haL : (a : placeTwo{tag}.adicCompletion ℚ) / 2 = (e b : placeTwo{tag}.adicCompletion ℚ) := by",
            f"    rw [div_eq_iff (by norm_num : (2 : placeTwo{tag}.adicCompletion ℚ) ≠ 0)]",
            "    have hval := congrArg Subtype.val (ha.trans (by rw [map_mul, map_ofNat]))",
            f"    change (a : placeTwo{tag}.adicCompletion ℚ) = 2 * (e b : placeTwo{tag}.adicCompletion ℚ) at hval",
            "    linear_combination hval",
            "  rw [haL]; exact (e b).2",
            "",
        ])

        # LocalObstruction section over abstract field L with [Field L] [Algebra ℚ L]
        lines.extend([
            f"section LocalObstruction{tag}",
            "",
            "variable (L : Type*) [Field L] [Algebra ℚ L]",
            "",
            f'set_option quotPrecheck false in local notation "𝐀" => (curve{tag}Model.baseChange L).toAffine.A',
            f'set_option quotPrecheck false in local notation "𝐓" => AdjoinRoot.root (curve{tag}Model.baseChange L).toAffine.f',
            "",
            f"theorem f_curve{tag}Model_baseChange :",
            f"    (curve{tag}Model.baseChange L).toAffine.f = X ^ 3 + C (algebraMap ℚ L {_fmt_rat_expr(a2_s)}) * X ^ 2 + C (algebraMap ℚ L {_fmt_rat_expr(a4_s)}) * X + C (algebraMap ℚ L {_fmt_rat_expr(a6_s)}) := by",
            f"  rw [baseChange_f, f_curve{tag}Model]",
            "  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]",
            "",
            f"theorem root_A_curve{tag}Model_baseChange_eq : 4 * 𝐓 ^ 3 + ({b2}) * 𝐓 ^ 2 + ({2 * b4}) * 𝐓 + ({b6}) = 0 := by",
            f"  have h : aeval 𝐓 (X ^ 3 + C (algebraMap ℚ L {_fmt_rat_expr(a2_s)}) * X ^ 2 + C (algebraMap ℚ L {_fmt_rat_expr(a4_s)}) * X + C (algebraMap ℚ L {_fmt_rat_expr(a6_s)}) : L[X]) = 0 := by",
            f"    rw [← f_curve{tag}Model_baseChange]; exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self",
            "  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h",
            f"  have h4a : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L {_fmt_rat_expr(a2_s)}) = {b2} := by rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a2_s)} = ({b2} : ℤ) by norm_num]; simp",
            f"  have h4b : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L {_fmt_rat_expr(a4_s)}) = {2 * b4} := by rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a4_s)} = ({2 * b4} : ℤ) by norm_num]; simp",
            f"  have h4c : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L {_fmt_rat_expr(a6_s)}) = {b6} := by rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a6_s)} = ({b6} : ℤ) by norm_num]; simp",
            "  linear_combination 4 * h - 𝐓 ^ 2 * h4a - 𝐓 * h4b - h4c",
            "",
            f"noncomputable def tL{tag} : 𝐀 := {fmt_alg_poly_r(t_of_r_fr, 'algebraMap L 𝐀 ∘ algebraMap ℚ L', '𝐓').replace('algebraMap L 𝐀 ∘ algebraMap ℚ L ', 'algebraMap L 𝐀 (algebraMap ℚ L ' ).replace(')', '))') if False else ''}",
        ])
        # Cleanly format tL{tag} using `algebraMap L 𝐀 (algebraMap ℚ L (...))`:
        lines.pop()

        def fmt_in_AL(fr_cs: Sequence[Fraction], r_var: str) -> str:
            terms = []
            for deg in (2, 1, 0):
                q = fr_cs[deg]
                if q == 0:
                    continue
                rpow = "" if deg == 0 else (r_var if deg == 1 else f"{r_var} ^ {deg}")
                if q.denominator == 1:
                    av = abs(q.numerator)
                    body = str(av) if not rpow else (rpow if av == 1 else f"{av} * {rpow}")
                    terms.append((1 if q.numerator > 0 else -1, body))
                else:
                    aq = abs(q)
                    am = f"algebraMap L 𝐀 (algebraMap ℚ L ({aq.numerator} / {aq.denominator}))"
                    body = am if not rpow else f"{am} * {rpow}"
                    terms.append((1 if q > 0 else -1, body))
            if not terms:
                return "0"
            out = terms[0][1] if terms[0][0] > 0 else f"-{terms[0][1]}"
            for sgn, body in terms[1:]:
                out += f" + {body}" if sgn > 0 else f" - {body}"
            return out

        lines.extend([
            f"noncomputable def tL{tag} : 𝐀 := {fmt_in_AL(t_of_r_fr, '𝐓')}",
            "",
            f"theorem mapA_tA{tag} : curve{tag}Model.toAffine.mapA L tA{tag} = tL{tag} L := by",
            f"  have hroot : curve{tag}Model.toAffine.mapA L (AdjoinRoot.root curve{tag}Model.toAffine.f) = 𝐓 := by",
            "    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]",
            f"  simp only [tA{tag}, tL{tag}, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, mapA_algebraMap, hroot]",
            "",
            f"theorem tL{tag}_cube : {_fmt_int_poly([g0, g1, g2, 1], f'(tL{tag} L)')} = 0 := by",
            f"  have h := congrArg (curve{tag}Model.toAffine.mapA L) tA{tag}_cube",
            f"  simpa only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero, mapA_tA{tag}] using h",
            "",
        ])
        # Second basis element b2L = (tL L)^2 if idx=1 else ωL = (w0 + w1*tL + tL^2)/2
        if idx == 2:
            lines.extend([
                f"noncomputable def ωL{tag} : 𝐀 := algebraMap L 𝐀 (1 / 2 : L) * ({w0} + {w1} * tL{tag} L + (tL{tag} L) ^ 2)",
                f"theorem two_mul_ωL{tag} : (2 : 𝐀) * ωL{tag} L = {w0} + {w1} * tL{tag} L + (tL{tag} L) ^ 2 := by",
                "  have : CharZero L := algebraRat.charZero L",
                f"  dsimp only [ωL{tag}]",
                "  have h2 : (2 : 𝐀) * algebraMap L 𝐀 (1 / 2 : L) = 1 := by rw [← map_ofNat (algebraMap L 𝐀) 2, ← map_mul]; norm_num",
                f"  linear_combination ({w0} + {w1} * tL{tag} L + (tL{tag} L) ^ 2) * h2",
                "",
                f"theorem mapA_ωA{tag} : curve{tag}Model.toAffine.mapA L ωA{tag} = ωL{tag} L := by",
                f"  simp only [ωA{tag}, ωL{tag}, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, mapA_algebraMap, mapA_tA{tag}]",
                "  have h12 : algebraMap ℚ L (1 / 2 : ℚ) = (1 / 2 : L) := by simp",
                "  rw [h12]",
                "",
            ])
        b2L_str = f"(tL{tag} L) ^ 2" if idx == 1 else f"ωL{tag} L"

        # Express 4*𝐓 and 16*𝐓^2 in basis [1, tL, b2L], plus exists_coords_baseChange and coords_eq_zero_baseChange!
        T4_pol = pari.lift(ch_f4)
        T16_sq = pari.lift(pari.Mod(T4_pol * T4_pol, f_red))
        basis_p = [pari(1), pari("x"), data["omega_poly"]]
        B_fr = [_poly_to_fracs(bp, 2) for bp in basis_p]
        B_mat = sp.Matrix([[sp.Rational(B_fr[c][r].numerator, B_fr[c][r].denominator) for c in range(3)] for r in range(3)])
        B_inv = B_mat.inv()

        def to_b_fr(pol) -> List[Fraction]:
            cs = _poly_to_fracs(pol, 2)
            v = B_inv * sp.Matrix([sp.Rational(c.numerator, c.denominator) for c in cs])
            return [Fraction(int(v[i].p), int(v[i].q)) for i in range(3)]

        # 4*𝐓 = T4_coords[0] + T4_coords[1]*tL + T4_coords[2]*b2L (ALL INTEGERS!)
        T4_b = [int(q) for q in to_b_fr(T4_pol)]
        assert all(q.denominator == 1 for q in to_b_fr(T4_pol))
        T16_b = [int(q) for q in to_b_fr(T16_sq)]
        assert all(q.denominator == 1 for q in to_b_fr(T16_sq))

        # Prove 4*𝐓 = T4_b[0] + T4_b[1]*tL + T4_b[2]*b2L:
        # Recall dr_mult * 𝐓 = sum r_of_t_ints[i] * tL^i (where dr_mult = 4 * den_4r)
        lines.extend([
            f"theorem four_T_eq_{tag} : 4 * 𝐓 = {_fmt_lin3(T4_b[0], T4_b[1], T4_b[2], f'tL{tag} L', b2L_str)} := by",
            "  have : CharZero L := algebraRat.charZero L",
            f"  have hdt : ({den_t} : 𝐀) * tL{tag} L = {_fmt_int_poly(t_of_r_ints, '𝐓')} := by",
            f"    dsimp only [tL{tag}]",
        ])
        h_dt_L = []
        for deg in (2, 1, 0):
            q = t_of_r_fr[deg]
            if q.denominator > 1:
                aq = abs(q)
                lines.append(f"    have hc{deg} : ({den_t} : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L ({aq.numerator} / {aq.denominator})) = {aq.numerator * (den_t // aq.denominator)} := by rw [← map_ofNat (algebraMap L 𝐀) {den_t}, ← map_mul, ← map_ofNat (algebraMap ℚ L) {den_t}, ← map_mul, show ({den_t} : ℚ) * ({aq.numerator} / {aq.denominator}) = ({aq.numerator * (den_t // aq.denominator)} : ℕ) by norm_num]; simp")
                rpow = "" if deg == 0 else (" * 𝐓" if deg == 1 else f" * 𝐓 ^ {deg}")
                h_dt_L.append(f"{'-' if q < 0 else ''}hc{deg}{rpow}")
        lines.append("    linear_combination " + " + ".join(h_dt_L) if h_dt_L else "    ring")
        lines.extend([
            f"  have hdr : ({dr_mult} : 𝐀) * 𝐓 = {_fmt_int_poly(r_of_t_ints, f'tL{tag} L')} := by",
            f"    have hmeq : ({mult_inv} : 𝐀) * ({_fmt_int_poly(r_of_t_ints, f'tL{tag} L')} - {dr_mult} * 𝐓) = 0 := by",
            f"      have hsq : ({mult_inv} : 𝐀) * ({_fmt_int_poly(r_of_t_ints, f'tL{tag} L')} - {dr_mult} * 𝐓) = {1 << s_inv} * (({r_of_t_ints[2]}) * ({den_t} * tL{tag} L) ^ 2 + ({r_of_t_ints[1] * den_t}) * ({den_t} * tL{tag} L) + ({r_of_t_ints[0] * den_t * den_t}) - ({dr_mult * den_t * den_t}) * 𝐓) := by ring",
            f"      rw [hsq, hdt]; linear_combination ({_fmt_int_poly(q_inv_ints, '𝐓')}) * root_A_curve{tag}Model_baseChange_eq L" if q_inv_ints != [0] else "      rw [hsq, hdt]; ring",
            f"    have hinv : algebraMap L 𝐀 (1 / {mult_inv} : L) * {mult_inv} = 1 := by rw [← map_ofNat (algebraMap L 𝐀) {mult_inv}, ← map_mul]; norm_num",
            f"    have hz : {_fmt_int_poly(r_of_t_ints, f'tL{tag} L')} - {dr_mult} * 𝐓 = 0 := by calc _ = algebraMap L 𝐀 (1 / {mult_inv} : L) * (({mult_inv} : 𝐀) * _) := by rw [← mul_assoc, hinv, one_mul]\n      _ = 0 := by rw [hmeq, mul_zero]",
            "    linear_combination -hz",
        ])
        if idx == 1:
            assert dr_mult == 4
            lines.append("  exact hdr")
        else:
            # dr_mult is 4 or 8; multiply goal by 2 and use two_mul_ωL and hdr!
            lines.extend([
                f"  have h2w := two_mul_ωL{tag} L",
                "  have h2eq : (2 : 𝐀) * (4 * 𝐓 - (" + _fmt_lin3(T4_b[0], T4_b[1], T4_b[2], f"tL{tag} L", b2L_str) + ")) = 0 := by",
                f"    linear_combination {'2 * hdr' if dr_mult == 4 else 'hdr'} - ({T4_b[2]}) * h2w",
                "  have h2inv : algebraMap L 𝐀 (1 / 2 : L) * 2 = 1 := by rw [← map_ofNat (algebraMap L 𝐀) 2, ← map_mul]; norm_num",
                "  have hz : 4 * 𝐓 - (" + _fmt_lin3(T4_b[0], T4_b[1], T4_b[2], f"tL{tag} L", b2L_str) + ") = 0 := by",
                "    calc _ = algebraMap L 𝐀 (1 / 2 : L) * (2 * _) := by rw [← mul_assoc, h2inv, one_mul]",
                "      _ = 0 := by rw [h2eq, mul_zero]",
                "  linear_combination hz",
            ])
        lines.append("")

        # 16 * T^2 = T16_b[0] + T16_b[1]*tL + T16_b[2]*b2L
        q_16 = _poly_div_exact_int((T4_pol * T4_pol - T16_sq) * (4 if idx == 2 else 1), f_red)
        lines.extend([
            f"theorem sixteen_T_sq_eq_{tag} : 16 * 𝐓 ^ 2 = {_fmt_lin3(T16_b[0], T16_b[1], T16_b[2], f'tL{tag} L', b2L_str)} := by",
            "  have : CharZero L := algebraRat.charZero L",
            f"  have h4 := four_T_eq_{tag} L",
        ])
        if idx == 1:
            lines.extend([
                "  have hsq : 16 * 𝐓 ^ 2 = (4 * 𝐓) ^ 2 := by ring",
                "  rw [hsq, h4]",
                f"  linear_combination ({_fmt_int_poly(q_16, f'tL{tag} L')}) * tL{tag}_cube L",
            ])
        else:
            lines.extend([
                f"  have h2w := two_mul_ωL{tag} L",
                f"  have h4eq : (4 : 𝐀) * (16 * 𝐓 ^ 2 - ({_fmt_lin3(T16_b[0], T16_b[1], T16_b[2], f'tL{tag} L', b2L_str)})) = 0 := by",
                f"    have hs : (4 : 𝐀) * (16 * 𝐓 ^ 2) = (2 * (4 * 𝐓)) ^ 2 := by ring",
                "    rw [mul_sub, hs, h4]",
                f"    have hlin : (2 : 𝐀) * ({_fmt_lin3(T4_b[0], T4_b[1], T4_b[2], f'tL{tag} L', b2L_str)}) = {_fmt_lin3(2*T4_b[0]+T4_b[2]*w0, 2*T4_b[1]+T4_b[2]*w1, T4_b[2], f'tL{tag} L', f'(tL{tag} L) ^ 2')} := by linear_combination ({T4_b[2]}) * h2w",
                "    rw [hlin]",
                f"    linear_combination ({_fmt_int_poly(q_16, f'tL{tag} L')}) * tL{tag}_cube L - ({2 * T16_b[2]}) * h2w",
                "  have h4inv : algebraMap L 𝐀 (1 / 4 : L) * 4 = 1 := by rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul]; norm_num",
                f"  have hz : 16 * 𝐓 ^ 2 - ({_fmt_lin3(T16_b[0], T16_b[1], T16_b[2], f'tL{tag} L', b2L_str)}) = 0 := by",
                "    calc _ = algebraMap L 𝐀 (1 / 4 : L) * (4 * _) := by rw [← mul_assoc, h4inv, one_mul]",
                "      _ = 0 := by rw [h4eq, mul_zero]",
                "  linear_combination hz",
            ])
        lines.append("")

        # exists_coords_baseChange{tag} and coords_eq_zero_baseChange{tag}
        lines.extend([
            f"theorem exists_coords_baseChange{tag} (s : 𝐀) : ∃ U V W : L,",
            f"    s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL{tag} L + algebraMap L 𝐀 W * {b2L_str} := by",
            "  have : CharZero L := algebraRat.charZero L",
            f"  have hmonic := (curve{tag}Model.baseChange L).toAffine.monic_f",
            "  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s",
            f"  have hs : AdjoinRoot.mk (curve{tag}Model.baseChange L).toAffine.f (p %ₘ (curve{tag}Model.baseChange L).toAffine.f) = AdjoinRoot.mk _ p := by",
            f"    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk (curve{tag}Model.baseChange L).toAffine.f p)",
            "    rwa [AdjoinRoot.modByMonicHom_mk] at h",
            f"  have hdeg : (p %ₘ (curve{tag}Model.baseChange L).toAffine.f).degree ≤ 2 := by",
            f"    have h1 : (curve{tag}Model.baseChange L).toAffine.f ≠ 1 := fun h ↦ by have h3 := natDegree_f (curve{tag}Model.baseChange L).toAffine; rw [h, natDegree_one] at h3; exact absurd h3 (by norm_num)",
            "    have h := natDegree_modByMonic_lt p hmonic h1; rw [natDegree_f] at h; exact_mod_cast degree_le_of_natDegree_le (show _ ≤ 2 by omega)",
            f"  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L, p %ₘ (curve{tag}Model.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 := ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩",
            f"  refine ⟨c0 + ({T4_b[0]} : L) * (1 / 4 : L) * c1 + ({T16_b[0]} : L) * (1 / 16 : L) * c2,",
            f"    ({T4_b[1]} : L) * (1 / 4 : L) * c1 + ({T16_b[1]} : L) * (1 / 16 : L) * c2,",
            f"    ({T4_b[2]} : L) * (1 / 4 : L) * c1 + ({T16_b[2]} : L) * (1 / 16 : L) * c2, ?_⟩",
            "  rw [← hs, hq]",
            "  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_intCast, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]",
            "  have h4inv : algebraMap L 𝐀 (1 / 4 : L) * 4 = 1 := by rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul]; norm_num",
            "  have h16inv : algebraMap L 𝐀 (1 / 16 : L) * 16 = 1 := by rw [← map_ofNat (algebraMap L 𝐀) 16, ← map_mul]; norm_num",
            f"  have hT : 𝐓 = algebraMap L 𝐀 (1 / 4 : L) * ({_fmt_lin3(T4_b[0], T4_b[1], T4_b[2], f'tL{tag} L', b2L_str)}) := by",
            f"    rw [← four_T_eq_{tag} L, ← mul_assoc, h4inv, one_mul]",
            f"  have hT2 : 𝐓 ^ 2 = algebraMap L 𝐀 (1 / 16 : L) * ({_fmt_lin3(T16_b[0], T16_b[1], T16_b[2], f'tL{tag} L', b2L_str)}) := by",
            f"    rw [← sixteen_T_sq_eq_{tag} L, ← mul_assoc, h16inv, one_mul]",
            "  rw [hT2, hT]; ring",
            "",
        ])

        # coords_eq_zero_baseChange{tag}: express [1, tL, b2L] in [1, T, T^2] and invert the 3x3 matrix!
        # tL = t_of_r_fr[0] + t_of_r_fr[1]*T + t_of_r_fr[2]*T^2
        # b2L = b2_of_r[0] + b2_of_r[1]*T + b2_of_r[2]*T^2
        b2_pol_of_4r = pari.lift(pari.Mod(pari.subst(data["omega_poly"], "x", ch_t), f4))
        b2_4r_fr = _poly_to_fracs(b2_pol_of_4r, 2)
        b2_of_r_fr = [b2_4r_fr[i] * (4 ** i) for i in range(3)]
        # Matrix M_tb: [1, tL, b2L] -> [1, T, T^2]:
        M_tb = sp.Matrix([
            [1, sp.Rational(t_of_r_fr[0].numerator, t_of_r_fr[0].denominator), sp.Rational(b2_of_r_fr[0].numerator, b2_of_r_fr[0].denominator)],
            [0, sp.Rational(t_of_r_fr[1].numerator, t_of_r_fr[1].denominator), sp.Rational(b2_of_r_fr[1].numerator, b2_of_r_fr[1].denominator)],
            [0, sp.Rational(t_of_r_fr[2].numerator, t_of_r_fr[2].denominator), sp.Rational(b2_of_r_fr[2].numerator, b2_of_r_fr[2].denominator)],
        ])
        M_tb_inv = M_tb.inv()
        # Quotient of (b2_pol_of_r(T) - b2L(T)) by root_A_eq:
        # Actually: prove b2L = b2_of_r(T) by clearing denominator!
        b2_den = math.lcm(*[q.denominator for q in b2_of_r_fr])
        b2_ints = [int(q * b2_den) for q in b2_of_r_fr]
        # Note: b2L = (w0 + w1*tL + tL^2)/idx -> idx * den_t^2 * b2L = int poly(T) mod f_4r_pol!
        b2_from_T = (
            (w0 * den_t * den_t + w1 * den_t * T_int_pol + T_int_pol * T_int_pol)
            if idx == 2 else (T_int_pol * T_int_pol)
        )
        b2_rhs_T = sum(b2_ints[i] * pari("x") ** i for i in range(3))
        lhs_b2_diff = b2_den * b2_from_T - idx * (den_t ** 2) * b2_rhs_T
        s_b2 = 0
        while True:
            rem_b2 = pari.divrem(lhs_b2_diff * (1 << s_b2), f_4r_pol)
            assert rem_b2[1] == 0
            if all(q.denominator == 1 for q in _poly_to_fracs(rem_b2[0], _safe_deg(rem_b2[0]))):
                q_b2_ints = _poly_to_ints(rem_b2[0], _safe_deg(rem_b2[0]))
                break
            s_b2 += 1
        mult_b2 = (1 << s_b2) * b2_den * idx * (den_t ** 2)

        def fmt_lin_L(row_idx: int) -> str:
            a0 = Fraction(int(M_tb[row_idx, 0].p), int(M_tb[row_idx, 0].q))
            a1 = Fraction(int(M_tb[row_idx, 1].p), int(M_tb[row_idx, 1].q))
            a2 = Fraction(int(M_tb[row_idx, 2].p), int(M_tb[row_idx, 2].q))
            return f"({_fmt_rat_expr(a0)} : L) * c0 + ({_fmt_rat_expr(a1)} : L) * c1 + ({_fmt_rat_expr(a2)} : L) * c2"

        lines.extend([
            f"theorem b2L_eq_T_{tag} : {b2L_str} = {fmt_in_AL(b2_of_r_fr, '𝐓')} := by",
            "  have : CharZero L := algebraRat.charZero L",
            f"  have hdt : ({den_t} : 𝐀) * tL{tag} L = {_fmt_int_poly(t_of_r_ints, '𝐓')} := by",
            f"    dsimp only [tL{tag}]",
        ])
        for deg in (2, 1, 0):
            q = t_of_r_fr[deg]
            if q.denominator > 1:
                aq = abs(q)
                lines.append(f"    have hc{deg} : ({den_t} : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L ({aq.numerator} / {aq.denominator})) = {aq.numerator * (den_t // aq.denominator)} := by rw [← map_ofNat (algebraMap L 𝐀) {den_t}, ← map_mul, ← map_ofNat (algebraMap ℚ L) {den_t}, ← map_mul, show ({den_t} : ℚ) * ({aq.numerator} / {aq.denominator}) = ({aq.numerator * (den_t // aq.denominator)} : ℕ) by norm_num]; simp")
        lines.append("    linear_combination " + " + ".join(h_dt_L) if h_dt_L else "    ring")
        lines.append(f"  have hbr : ({b2_den} : 𝐀) * ({fmt_in_AL(b2_of_r_fr, '𝐓')}) = {_fmt_int_poly(b2_ints, '𝐓')} := by")
        h_br_L = []
        for deg in (2, 1, 0):
            q = b2_of_r_fr[deg]
            if q.denominator > 1:
                aq = abs(q)
                lines.append(f"    have hb{deg} : ({b2_den} : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L ({aq.numerator} / {aq.denominator})) = {aq.numerator * (b2_den // aq.denominator)} := by rw [← map_ofNat (algebraMap L 𝐀) {b2_den}, ← map_mul, ← map_ofNat (algebraMap ℚ L) {b2_den}, ← map_mul, show ({b2_den} : ℚ) * ({aq.numerator} / {aq.denominator}) = ({aq.numerator * (b2_den // aq.denominator)} : ℕ) by norm_num]; simp")
                rpow = "" if deg == 0 else (" * 𝐓" if deg == 1 else f" * 𝐓 ^ {deg}")
                h_br_L.append(f"{'-' if q < 0 else ''}hb{deg}{rpow}")
        lines.append("    linear_combination " + " + ".join(h_br_L) if h_br_L else "    ring")
        lines.extend([
            f"  have hmul : ({mult_b2} : 𝐀) * ({b2L_str} - ({fmt_in_AL(b2_of_r_fr, '𝐓')})) = 0 := by",
            f"    have hstep : ({mult_b2} : 𝐀) * ({b2L_str} - ({fmt_in_AL(b2_of_r_fr, '𝐓')})) =",
            f"        {1 << s_b2} * ({b2_den} * (({w0 * den_t * den_t} : 𝐀) + ({w1 * den_t}) * ({den_t} * tL{tag} L) + ({den_t} * tL{tag} L) ^ 2) - ({idx * den_t * den_t}) * (({b2_den} : 𝐀) * ({fmt_in_AL(b2_of_r_fr, '𝐓')}))) := by"
            if idx == 2 else
            f"        {1 << s_b2} * ({b2_den} * ({den_t} * tL{tag} L) ^ 2 - ({den_t * den_t}) * (({b2_den} : 𝐀) * ({fmt_in_AL(b2_of_r_fr, '𝐓')}))) := by",
            f"      have h2w := two_mul_ωL{tag} L; linear_combination ({(1 << s_b2) * b2_den * den_t * den_t}) * h2w" if idx == 2 else "      ring",
            f"    rw [hstep, hdt, hbr]; linear_combination ({_fmt_int_poly(q_b2_ints, '𝐓')}) * root_A_curve{tag}Model_baseChange_eq L" if q_b2_ints != [0] else "    rw [hstep, hdt, hbr]; ring",
            f"  have hinv : algebraMap L 𝐀 (1 / {mult_b2} : L) * {mult_b2} = 1 := by rw [← map_ofNat (algebraMap L 𝐀) {mult_b2}, ← map_mul]; norm_num",
            f"  have hz : {b2L_str} - ({fmt_in_AL(b2_of_r_fr, '𝐓')}) = 0 := by calc _ = algebraMap L 𝐀 (1 / {mult_b2} : L) * (({mult_b2} : 𝐀) * _) := by rw [← mul_assoc, hinv, one_mul]\n    _ = 0 := by rw [hmul, mul_zero]",
            "  linear_combination hz",
            "",
            f"theorem coords_eq_zero_baseChange{tag} (c0 c1 c2 : L)",
            f"    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * tL{tag} L + algebraMap L 𝐀 c2 * {b2L_str} = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by",
            "  have : CharZero L := algebraRat.charZero L",
            f"  have hpoly : AdjoinRoot.mk (curve{tag}Model.baseChange L).toAffine.f",
            f"      (C ({fmt_lin_L(2)}) * X ^ 2 + C ({fmt_lin_L(1)}) * X + C ({fmt_lin_L(0)})) = 0 := by",
            f"    rw [← h, b2L_eq_T_{tag} L, tL{tag}]",
            "    have hq_div : ∀ a b : ℚ, algebraMap ℚ L (a / b) = algebraMap ℚ L a / algebraMap ℚ L b := fun a b ↦ map_div₀ (algebraMap ℚ L) a b",
            "    simp only [hq_div, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]",
            "    ring",
            "  rw [AdjoinRoot.mk_eq_zero] at hpoly",
            "  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))",
            "  have e0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz",
            "  have e1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz",
            "  have e2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz",
            "  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at e0 e1 e2",
            "  norm_num at e0 e1 e2",
        ])
        for ci, cnm in enumerate(("hc0", "hc1", "hc2")):
            a0 = Fraction(int(M_tb_inv[ci, 0].p), int(M_tb_inv[ci, 0].q))
            a1 = Fraction(int(M_tb_inv[ci, 1].p), int(M_tb_inv[ci, 1].q))
            a2 = Fraction(int(M_tb_inv[ci, 2].p), int(M_tb_inv[ci, 2].q))
            lines.append(f"  have {cnm} : c{ci} = 0 := by linear_combination ({_fmt_rat_expr(a0)}) * e0 + ({_fmt_rat_expr(a1)}) * e1 + ({_fmt_rat_expr(a2)}) * e2")
        lines.extend(["  exact ⟨hc0, hc1, hc2⟩", ""])

        # For each mod-4 / mod-8 class: emit u_mul_sq_coords + decide theorems + notMem_localCondition!
        # First emit the Q2 root lemma (either no root in Q2, or unique root 4x == r0 mod 8)!
        lines.extend([
            "variable {L} (O : ValuationSubring L) (ρ8 : O →+* ZMod 8)",
            "include ρ8",
            "",
        ])
        # Prove root-reduction for f4(4x) = (4x)^3 + b2*(4x)^2 + 8*b4*(4x) + 16*b6 = 0!
        if n_q2_roots == 0:
            # Find how many halvings of 4x are needed to get a mod-8 contradiction!
            # Level 0: y_0 = 4*x, c3=1, c2=b2, c1=8*b4, c0=16*b6
            # At step k: c3_k*y^3 + c2_k*y^2 + c1_k*y + c0_k = 0; check ZMod 8 solutions!
            # Every solution must be even (4*z = 0 in ZMod 8), substitute y = 2*y_{k+1} and divide by gcd/power of 2!
            c3, c2, c1, c0 = 1, b2, 8 * b4, 16 * b6
            steps = []
            while True:
                sols = [z for z in range(8) if (c3 * z**3 + c2 * z**2 + c1 * z + c0) % 8 == 0]
                if not sols:
                    steps.append((c3, c2, c1, c0, "empty"))
                    break
                if all(z % 2 == 0 for z in sols):
                    kind_cur, r_sh = "even", 0
                elif all(z % 2 == 1 for z in sols):
                    kind_cur, r_sh = "odd", 1
                else:
                    raise AssertionError(f"{spec.label}: mixed parity mod 8 roots {sols} in rootless f4!")
                steps.append((c3, c2, c1, c0, kind_cur))
                # Substitute y = r_sh + 2*y'
                nc3 = 8 * c3
                nc2 = 12 * c3 * r_sh + 4 * c2
                nc1 = 6 * c3 * r_sh * r_sh + 4 * c2 * r_sh + 2 * c1
                nc0 = c3 * r_sh**3 + c2 * r_sh**2 + c1 * r_sh + c0
                g_step = math.gcd(abs(nc3), abs(nc2), abs(nc1), abs(nc0))
                p2_div = 1 << _v2_int(g_step)
                c3, c2, c1, c0 = nc3 // p2_div, nc2 // p2_div, nc1 // p2_div, nc0 // p2_div
                assert len(steps) <= 8
            lines.extend([
                f"private theorem eval_f_ne_zero_padic2_{tag}",
                "    (hdiv2 : ∀ a : O, 4 * ρ8 a = 0 → (a : L) / 2 ∈ O)",
                f"    {{x : L}} (hx : (curve{tag}Model.baseChange L).toAffine.f.eval x = 0) : False := by",
                "  have : CharZero L := algebraRat.charZero L",
                f"  rw [f_curve{tag}Model_baseChange] at hx; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx",
                f"  have h4a : (4 : L) * algebraMap ℚ L {_fmt_rat_expr(a2_s)} = {b2} := by rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a2_s)} = ({b2} : ℤ) by norm_num]; simp",
                f"  have h4b : (4 : L) * algebraMap ℚ L {_fmt_rat_expr(a4_s)} = {2 * b4} := by rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a4_s)} = ({2 * b4} : ℤ) by norm_num]; simp",
                f"  have h4c : (4 : L) * algebraMap ℚ L {_fmt_rat_expr(a6_s)} = {b6} := by rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a6_s)} = ({b6} : ℤ) by norm_num]; simp",
                f"  have hX0 : (4 * x) ^ 3 + ({b2}) * (4 * x) ^ 2 + ({8 * b4}) * (4 * x) + ({16 * b6}) = 0 := by linear_combination 64 * hx - 16 * x ^ 2 * h4a - 16 * x * h4b - 16 * h4c",
                "  have hmem : 4 * x ∈ O := by",
                "    rcases O.mem_or_inv_mem (4 * x) with hm | hinv",
                "    · exact hm",
                "    · have hne : 4 * x ≠ 0 := fun h0 ↦ by rw [h0] at hX0; norm_num at hX0",
                f"      have heq : 4 * x = ({-b2} : L) + ({-8 * b4} : L) * (4 * x)⁻¹ + ({-16 * b6} : L) * ((4 * x)⁻¹) ^ 2 := by field_simp [hne]; linear_combination hX0",
                "      rw [heq]; exact add_mem (add_mem (by norm_cast; exact intCast_mem O _) (mul_mem (by norm_cast; exact intCast_mem O _) hinv)) (mul_mem (by norm_cast; exact intCast_mem O _) (pow_mem hinv 2))",
                "  let y0 : O := ⟨4 * x, hmem⟩",
            ])
            val_expr = "4 * x"
            for si, (sc3, sc2, sc1, sc0, kind_s) in enumerate(steps):
                yv = f"y{si}"
                if si > 0:
                    prev_kind = steps[si - 1][4]
                    if prev_kind == "even":
                        lines.append(f"  let {yv} : O := ⟨(y{si - 1} : L) / 2, hdiv2 y{si - 1} hev{si - 1}⟩")
                        val_expr = f"({val_expr}) / 2"
                    else:
                        lines.append(f"  let {yv} : O := ⟨((y{si - 1} - 1 : O) : L) / 2, hdiv2 (y{si - 1} - 1) hev{si - 1}⟩")
                        val_expr = f"(({val_expr}) - 1) / 2"
                lines.append(f"  have heq{si} : ({sc3} : O) * {yv} ^ 3 + ({sc2} : O) * {yv} ^ 2 + ({sc1} : O) * {yv} + ({sc0} : O) = 0 := by")
                lines.append("    apply Subtype.ext; push_cast")
                ratio = Fraction(sc3, 1 << (3 * si))
                lines.append(f"    change ({sc3} : L) * ({val_expr}) ^ 3 + ({sc2} : L) * ({val_expr}) ^ 2 + ({sc1} : L) * ({val_expr}) + ({sc0} : L) = 0")
                lines.append(f"    linear_combination ({_fmt_rat_expr(ratio)}) * hX0")
                lines.append(f"  have hmod{si} : ({sc3 % 8} : ZMod 8) * (ρ8 {yv}) ^ 3 + ({sc2 % 8} : ZMod 8) * (ρ8 {yv}) ^ 2 + ({sc1 % 8} : ZMod 8) * (ρ8 {yv}) + ({sc0 % 8} : ZMod 8) = 0 := by")
                lines.append(f"    have h := congrArg ρ8 heq{si}; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero] at h")
                lines.append("    have h1 : ((" + str(sc3) + " : ℤ) : ZMod 8) = " + str(sc3 % 8) + " := by decide")
                lines.append("    have h2 : ((" + str(sc2) + " : ℤ) : ZMod 8) = " + str(sc2 % 8) + " := by decide")
                lines.append("    have h3 : ((" + str(sc1) + " : ℤ) : ZMod 8) = " + str(sc1 % 8) + " := by decide")
                lines.append("    have h4 : ((" + str(sc0) + " : ℤ) : ZMod 8) = " + str(sc0 % 8) + " := by decide")
                lines.append("    push_cast at h1 h2 h3 h4; rw [h1, h2, h3, h4] at h; exact h")
                if kind_s == "even":
                    lines.append(f"  have hev{si} : 4 * ρ8 {yv} = 0 := by generalize ρ8 {yv} = z at hmod{si} ⊢; revert z hmod{si}; decide")
                elif kind_s == "odd":
                    lines.append(f"  have hev{si} : 4 * ρ8 ({yv} - 1) = 0 := by rw [map_sub, map_one]; generalize ρ8 {yv} = z at hmod{si} ⊢; revert z hmod{si}; decide")
                else:
                    lines.append(f"  generalize ρ8 {yv} = z at hmod{si}; revert z hmod{si}; decide")
            lines.append("")
        else:
            # n_q2_roots == 1 (307b1: r0_mod8=3, 443a1: r0_mod8=7)
            r0_m8 = q2_info["r0_mod8"]
            c3, c2, c1, c0 = 1, b2, 8 * b4, 16 * b6
            # Step 0 has solutions {r0_m8} union {even}; subsequent steps eliminate even!
            steps = []
            # First step:
            sols0 = [z for z in range(8) if (c3 * z**3 + c2 * z**2 + c1 * z + c0) % 8 == 0]
            assert all(z == r0_m8 or z % 2 == 0 for z in sols0)
            nc3, nc2, nc1, nc0 = 8 * c3, 4 * c2, 2 * c1, c0
            p2_div = 1 << _v2_int(math.gcd(abs(nc3), abs(nc2), abs(nc1), abs(nc0)))
            c3, c2, c1, c0 = nc3 // p2_div, nc2 // p2_div, nc1 // p2_div, nc0 // p2_div
            while True:
                sols = [z for z in range(8) if (c3 * z**3 + c2 * z**2 + c1 * z + c0) % 8 == 0]
                if not sols:
                    steps.append((c3, c2, c1, c0, "empty"))
                    break
                if all(z % 2 == 0 for z in sols):
                    kind_cur, r_sh = "even", 0
                elif all(z % 2 == 1 for z in sols):
                    kind_cur, r_sh = "odd", 1
                else:
                    raise AssertionError(f"{spec.label}: mixed parity mod 8 roots {sols} in 1-root f4!")
                steps.append((c3, c2, c1, c0, kind_cur))
                nc3 = 8 * c3
                nc2 = 12 * c3 * r_sh + 4 * c2
                nc1 = 6 * c3 * r_sh * r_sh + 4 * c2 * r_sh + 2 * c1
                nc0 = c3 * r_sh**3 + c2 * r_sh**2 + c1 * r_sh + c0
                p2_div = 1 << _v2_int(math.gcd(abs(nc3), abs(nc2), abs(nc1), abs(nc0)))
                c3, c2, c1, c0 = nc3 // p2_div, nc2 // p2_div, nc1 // p2_div, nc0 // p2_div
                assert len(steps) <= 8
            lines.extend([
                f"private theorem four_mul_root_mem_and_mod8_{tag}",
                "    (hdiv2 : ∀ a : O, 4 * ρ8 a = 0 → (a : L) / 2 ∈ O)",
                f"    {{x : L}} (hx : (curve{tag}Model.baseChange L).toAffine.f.eval x = 0) :",
                f"    ∃ x0 : O, (x0 : L) = 4 * x ∧ ρ8 x0 = {r0_m8} := by",
                "  have : CharZero L := algebraRat.charZero L",
                f"  rw [f_curve{tag}Model_baseChange] at hx; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx",
                f"  have h4a : (4 : L) * algebraMap ℚ L {_fmt_rat_expr(a2_s)} = {b2} := by rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a2_s)} = ({b2} : ℤ) by norm_num]; simp",
                f"  have h4b : (4 : L) * algebraMap ℚ L {_fmt_rat_expr(a4_s)} = {2 * b4} := by rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a4_s)} = ({2 * b4} : ℤ) by norm_num]; simp",
                f"  have h4c : (4 : L) * algebraMap ℚ L {_fmt_rat_expr(a6_s)} = {b6} := by rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a6_s)} = ({b6} : ℤ) by norm_num]; simp",
                f"  have hX0 : (4 * x) ^ 3 + ({b2}) * (4 * x) ^ 2 + ({8 * b4}) * (4 * x) + ({16 * b6}) = 0 := by linear_combination 64 * hx - 16 * x ^ 2 * h4a - 16 * x * h4b - 16 * h4c",
                "  have hmem : 4 * x ∈ O := by",
                "    rcases O.mem_or_inv_mem (4 * x) with hm | hinv",
                "    · exact hm",
                "    · have hne : 4 * x ≠ 0 := fun h0 ↦ by rw [h0] at hX0; norm_num at hX0",
                f"      have heq : 4 * x = ({-b2} : L) + ({-8 * b4} : L) * (4 * x)⁻¹ + ({-16 * b6} : L) * ((4 * x)⁻¹) ^ 2 := by field_simp [hne]; linear_combination hX0",
                "      rw [heq]; exact add_mem (add_mem (by norm_cast; exact intCast_mem O _) (mul_mem (by norm_cast; exact intCast_mem O _) hinv)) (mul_mem (by norm_cast; exact intCast_mem O _) (pow_mem hinv 2))",
                "  let y0 : O := ⟨4 * x, hmem⟩",
                f"  have heq0 : y0 ^ 3 + ({b2} : O) * y0 ^ 2 + ({8 * b4} : O) * y0 + ({16 * b6} : O) = 0 := by apply Subtype.ext; push_cast; exact hX0",
                f"  have hmod0 : (ρ8 y0) ^ 3 + ({b2 % 8} : ZMod 8) * (ρ8 y0) ^ 2 = 0 := by",
                "    have h := congrArg ρ8 heq0; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero] at h",
                f"    have hb2 : (({b2} : ℤ) : ZMod 8) = {b2 % 8} := by decide",
                f"    have hb4 : (({8 * b4} : ℤ) : ZMod 8) = 0 := by decide",
                f"    have hb6 : (({16 * b6} : ℤ) : ZMod 8) = 0 := by decide",
                "    push_cast at hb2 hb4 hb6; rw [hb2, hb4, hb6, zero_mul, add_zero, add_zero] at h; exact h",
                f"  have hcases : ρ8 y0 = {r0_m8} ∨ 4 * ρ8 y0 = 0 := by generalize ρ8 y0 = z at hmod0 ⊢; revert z hmod0; decide",
                "  rcases hcases with hr0 | hev0",
                "  · exact ⟨y0, rfl, hr0⟩",
                "  · exfalso",
            ])
            val_expr = "4 * x"
            for si, (sc3, sc2, sc1, sc0, kind_s) in enumerate(steps, start=1):
                yv = f"y{si}"
                prev_kind = "even" if si == 1 else steps[si - 2][4]
                if prev_kind == "even":
                    lines.append(f"    let {yv} : O := ⟨(y{si - 1} : L) / 2, hdiv2 y{si - 1} hev{si - 1}⟩")
                    val_expr = f"({val_expr}) / 2"
                else:
                    lines.append(f"    let {yv} : O := ⟨((y{si - 1} - 1 : O) : L) / 2, hdiv2 (y{si - 1} - 1) hev{si - 1}⟩")
                    val_expr = f"(({val_expr}) - 1) / 2"
                lines.append(f"    have heq{si} : ({sc3} : O) * {yv} ^ 3 + ({sc2} : O) * {yv} ^ 2 + ({sc1} : O) * {yv} + ({sc0} : O) = 0 := by")
                lines.append("      apply Subtype.ext; push_cast")
                ratio = Fraction(sc3, 1 << (3 * si))
                lines.append(f"      change ({sc3} : L) * ({val_expr}) ^ 3 + ({sc2} : L) * ({val_expr}) ^ 2 + ({sc1} : L) * ({val_expr}) + ({sc0} : L) = 0")
                lines.append(f"      linear_combination ({_fmt_rat_expr(ratio)}) * hX0")
                lines.append(f"    have hmod{si} : ({sc3 % 8} : ZMod 8) * (ρ8 {yv}) ^ 3 + ({sc2 % 8} : ZMod 8) * (ρ8 {yv}) ^ 2 + ({sc1 % 8} : ZMod 8) * (ρ8 {yv}) + ({sc0 % 8} : ZMod 8) = 0 := by")
                lines.append(f"      have h := congrArg ρ8 heq{si}; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_zero] at h")
                lines.append(f"      have h1 : (({sc3} : ℤ) : ZMod 8) = {sc3 % 8} := by decide")
                lines.append(f"      have h2 : (({sc2} : ℤ) : ZMod 8) = {sc2 % 8} := by decide")
                lines.append(f"      have h3 : (({sc1} : ℤ) : ZMod 8) = {sc1 % 8} := by decide")
                lines.append(f"      have h4 : (({sc0} : ℤ) : ZMod 8) = {sc0 % 8} := by decide")
                lines.append("      push_cast at h1 h2 h3 h4; rw [h1, h2, h3, h4] at h; exact h")
                if kind_s == "even":
                    lines.append(f"    have hev{si} : 4 * ρ8 {yv} = 0 := by generalize ρ8 {yv} = z at hmod{si} ⊢; revert z hmod{si}; decide")
                elif kind_s == "odd":
                    lines.append(f"    have hev{si} : 4 * ρ8 ({yv} - 1) = 0 := by rw [map_sub, map_one]; generalize ρ8 {yv} = z at hmod{si} ⊢; revert z hmod{si}; decide")
                else:
                    lines.append(f"    generalize ρ8 {yv} = z at hmod{si}; revert z hmod{si}; decide")
            lines.append("")

        # Unified local obstruction driver for mod-4 and mod-8 classes (0 or 1 Q_2-root)!
        r1_pt, r2_pt = data["r1_pt"], data["r2_pt"]
        lines.extend([
            f"private theorem notMem_localCondition_of_mod_{tag} {{M : ℕ}} (ρ : O →+* ZMod M)",
            "    (mHalf : ZMod M) (hm1 : mHalf * 1 ≠ 0) (oddSqs evenSqs : Finset (ZMod M))",
            "    (hsq : ∀ d : ZMod M, d ^ 2 ∈ oddSqs ∨ (mHalf * d = 0 ∧ d ^ 2 ∈ evenSqs))",
            "    (hdiv2 : ∀ a : O, 4 * ρ8 a = 0 → (a : L) / 2 ∈ O)",
            f"    (u : curve{tag}Model.toAffine.Aˣ) (αL : 𝐀)",
            f"    (hval : curve{tag}Model.toAffine.mapA L (u : curve{tag}Model.toAffine.A) = αL)",
            "    (f0 f1 f2 : L → L → L → L) (g0 g1 g2 : ZMod M → ZMod M → ZMod M → ZMod M)",
            "    (hcoords : ∀ U V W : L, ∀ s : 𝐀,",
            f"      s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL{tag} L + algebraMap L 𝐀 W * {b2L_str} →",
            f"      αL * s ^ 2 = algebraMap L 𝐀 (f0 U V W) + algebraMap L 𝐀 (f1 U V W) * tL{tag} L + algebraMap L 𝐀 (f2 U V W) * {b2L_str})",
            "    (h0_hom : ∀ (a b c r : O), f0 (a : L) (b : L) (c : L) = (r : L) → g0 (ρ a) (ρ b) (ρ c) = ρ r)",
            "    (h1_hom : ∀ (a b c r : O), f1 (a : L) (b : L) (c : L) = (r : L) → g1 (ρ a) (ρ b) (ρ c) = ρ r)",
            "    (h2_hom : ∀ (a b c r : O), f2 (a : L) (b : L) (c : L) = (r : L) → g2 (ρ a) (ρ b) (ρ c) = ρ r)",
            "    (h0_scale : ∀ (U V W t : L), f0 (U * t) (V * t) (W * t) = t ^ 2 * f0 U V W)",
            "    (h1_scale : ∀ (U V W t : L), f1 (U * t) (V * t) (W * t) = t ^ 2 * f1 U V W)",
            "    (h2_scale : ∀ (U V W t : L), f2 (U * t) (V * t) (W * t) = t ^ 2 * f2 U V W)",
            f"    (hpt_odd : ∀ a b c : ZMod M, ∀ s ∈ oddSqs, g1 a b c = ({r1_pt} : ZMod M) * s → g2 a b c = ({r2_pt} : ZMod M) * s → False)",
            f"    (hpt_even : ∀ a b c : ZMod M, ∀ s ∈ evenSqs, g1 a b c = ({r1_pt} : ZMod M) * s → g2 a b c = ({r2_pt} : ZMod M) * s → mHalf * a = 0 ∧ mHalf * b = 0 ∧ mHalf * c = 0)",
            "    (h1_odd : ∀ a b c : ZMod M, ∀ s ∈ oddSqs, g0 a b c = s → g1 a b c = 0 → g2 a b c = 0 → False)",
            "    (h1_even : ∀ a b c : ZMod M, ∀ s ∈ evenSqs, g0 a b c = s → g1 a b c = 0 → g2 a b c = 0 → mHalf * a = 0 ∧ mHalf * b = 0 ∧ mHalf * c = 0)",
        ])
        if n_q2_roots == 1:
            r0_m8 = q2_info["r0_mod8"]
            c1_t2_raw = (r0_m8 + b2 - 4) * T4_b[1] + T16_b[1]
            c2_t2_raw = (r0_m8 + b2 - 4) * T4_b[2] + T16_b[2]
            lines.extend([
                f"    (hρ_proj : ∀ y : O, ρ8 y = {r0_m8} → ρ y = ({r0_m8} : ZMod M))",
                f"    (ht2_odd : ∀ a b c : ZMod M, ∀ s ∈ oddSqs, g1 a b c = ({c1_t2_raw} : ZMod M) * s → g2 a b c = ({c2_t2_raw} : ZMod M) * s → False)",
                f"    (ht2_even : ∀ a b c : ZMod M, ∀ s ∈ evenSqs, g1 a b c = ({c1_t2_raw} : ZMod M) * s → g2 a b c = ({c2_t2_raw} : ZMod M) * s → mHalf * a = 0 ∧ mHalf * b = 0 ∧ mHalf * c = 0)",
            ])
        lines.extend([
            f"    : ((u : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) ∉ curve{tag}Model.toAffine.localCondition L := by",
            "  classical",
            "  have : CharZero L := algebraRat.charZero L",
            "  rw [mem_localCondition_iff, localRes_mk]",
            f"  set uL : 𝐀ˣ := Units.map (curve{tag}Model.toAffine.mapA L).toMonoidHom u",
            "  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _",
            "  rintro ⟨P, hP⟩",
            f"  have hP' : (curve{tag}Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) = ((uL : 𝐀ˣ) : (curve{tag}Model.baseChange L).toAffine.M) := by",
            "    rw [← μ_apply]; exact hP",
            "  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩",
            "  · rw [hPt] at hP'",
            f"    have h1 : ((uL : 𝐀ˣ) : (curve{tag}Model.baseChange L).toAffine.M) = 1 := hP'.symm",
            "    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1",
            "    obtain ⟨z, hz⟩ := h1",
            "    have key : αL * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by",
            "      rw [← hval, mul_pow, hz]; linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv",
            f"    obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange{tag} L (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀))",
            "    have hk := hcoords U V W _ hs; rw [key] at hk",
            f"    have hz0 : algebraMap L 𝐀 (f0 U V W - 1) + algebraMap L 𝐀 (f1 U V W) * tL{tag} L + algebraMap L 𝐀 (f2 U V W) * {b2L_str} = 0 := by",
            "      simp only [map_sub, map_one]; linear_combination -hk",
            f"    obtain ⟨e0, e1, e2⟩ := coords_eq_zero_baseChange{tag} L _ _ _ hz0",
            "    exact no_one_of_mod_pow O ρ mHalf hm1 oddSqs evenSqs hsq f0 f1 f2 g0 g1 g2 h0_hom h1_hom h2_hom h0_scale h1_scale h2_scale h1_odd h1_even U V W 1 one_ne_zero (by linear_combination e0) e1 e2",
            "  · rw [hPt, μ₀_some] at hP'",
            f"    by_cases hx : (curve{tag}Model.baseChange L).toAffine.f.eval x = 0",
        ])
        if n_q2_roots == 0:
            lines.append(f"    · exact eval_f_ne_zero_padic2_{tag} O ρ8 hdiv2 hx")
        else:
            r0_m8 = q2_info["r0_mod8"]
            lines.extend([
                "    · rw [μX_of_eval_f_eq_zero hx] at hP'",
                "      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'",
                "      have hu' : uL = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit * z ^ 2 := by",
                "        have hz' : z ^ 2 = ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit)⁻¹ * uL := hz",
                "        rw [hz', mul_inv_cancel_left]",
                "      have hv := congrArg Units.val hu'",
                "      rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_add, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv",
                "      have key : αL * (4 * ((z⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 16 * (algebraMap L 𝐀 x - 𝐓 + AdjoinRoot.mk (curve" + tag + "Model.baseChange L).toAffine.f ((curve" + tag + "Model.baseChange L).toAffine.fCofactor x)) := by",
                "        have h1 : αL * ((z⁻¹ : 𝐀ˣ) : 𝐀) ^ 2 = algebraMap L 𝐀 x - 𝐓 + AdjoinRoot.mk (curve" + tag + "Model.baseChange L).toAffine.f ((curve" + tag + "Model.baseChange L).toAffine.fCofactor x) := by",
                "          rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]",
                "        linear_combination 16 * h1",
                f"      obtain ⟨x0, hx0, hx0_mod⟩ := four_mul_root_mem_and_mod8_{tag} O ρ8 hdiv2 hx",
                f"      have ha₂ : (curve{tag}Model.baseChange L).toAffine.a₂ = algebraMap ℚ L {_fmt_rat_expr(a2_s)} := by simp [WeierstrassCurve.baseChange, curve{tag}Model]",
                f"      have ha₄ : (curve{tag}Model.baseChange L).toAffine.a₄ = algebraMap ℚ L {_fmt_rat_expr(a4_s)} := by simp [WeierstrassCurve.baseChange, curve{tag}Model]",
                f"      have h4a2A : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L {_fmt_rat_expr(a2_s)}) = {b2} := by rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a2_s)} = ({b2} : ℤ) by norm_num]; simp",
                f"      have h4a4A : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L {_fmt_rat_expr(a4_s)}) = {2 * b4} := by rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul, show (4 : ℚ) * {_fmt_rat_expr(a4_s)} = ({2 * b4} : ℤ) by norm_num]; simp",
                f"      have hcof : 16 * (algebraMap L 𝐀 x - 𝐓 + AdjoinRoot.mk (curve{tag}Model.baseChange L).toAffine.f ((curve{tag}Model.baseChange L).toAffine.fCofactor x)) =",
                f"          algebraMap L 𝐀 ((x0 : L) ^ 2 + ({b2 + 4} : L) * (x0 : L) + ({8 * b4} : L) + ((x0 : L) + ({b2 - 4} : L)) * ({T4_b[0]} : L) + ({T16_b[0]} : L)) +",
                f"          algebraMap L 𝐀 (((x0 : L) + ({b2 - 4} : L)) * ({T4_b[1]} : L) + ({T16_b[1]} : L)) * tL{tag} L +",
                f"          algebraMap L 𝐀 (((x0 : L) + ({b2 - 4} : L)) * ({T4_b[2]} : L) + ({T16_b[2]} : L)) * {b2L_str} := by",
                "        have h4x : algebraMap L 𝐀 (x0 : L) = 4 * algebraMap L 𝐀 x := by rw [hx0, map_mul, map_ofNat]",
                "        rw [fCofactor, ha₂, ha₄]",
                "        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_intCast, AdjoinRoot.mk_C, AdjoinRoot.mk_X]",
                "        rw [← AdjoinRoot.algebraMap_eq, h4x]",
                f"        linear_combination (4 * algebraMap L 𝐀 x + 4 * 𝐓) * h4a2A + 4 * h4a4A + (4 * algebraMap L 𝐀 x + ({b2 - 4})) * four_T_eq_{tag} L + sixteen_T_sq_eq_{tag} L",
                f"      obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange{tag} L (4 * ((z⁻¹ : 𝐀ˣ) : 𝐀))",
                "      have hk := hcoords U V W _ hs; rw [key, hcof] at hk",
                f"      have hz0 : algebraMap L 𝐀 (f0 U V W - ((x0 : L) ^ 2 + ({b2 + 4} : L) * (x0 : L) + ({8 * b4} : L) + ((x0 : L) + ({b2 - 4} : L)) * ({T4_b[0]} : L) + ({T16_b[0]} : L))) +",
                f"          algebraMap L 𝐀 (f1 U V W - (((x0 : L) + ({b2 - 4} : L)) * ({T4_b[1]} : L) + ({T16_b[1]} : L))) * tL{tag} L +",
                f"          algebraMap L 𝐀 (f2 U V W - (((x0 : L) + ({b2 - 4} : L)) * ({T4_b[2]} : L) + ({T16_b[2]} : L))) * {b2L_str} = 0 := by",
                "        simp only [map_sub] at hk ⊢; linear_combination -hk",
                f"      obtain ⟨-, e1, e2⟩ := coords_eq_zero_baseChange{tag} L _ _ _ hz0",
                "      have hx0_m : ρ x0 = (" + str(r0_m8) + " : ZMod M) := hρ_proj x0 hx0_mod",
                f"      refine no_point_of_mod_pow O ρ mHalf hm1 oddSqs evenSqs hsq f1 f2 g1 g2 h1_hom h2_hom h1_scale h2_scale ((x0 + ({b2 - 4} : O)) * ({T4_b[1]} : O) + ({T16_b[1]} : O)) ((x0 + ({b2 - 4} : O)) * ({T4_b[2]} : O) + ({T16_b[2]} : O)) ({c1_t2_raw} : ZMod M) ({c2_t2_raw} : ZMod M) ?_ ?_ ht2_odd ht2_even U V W 1 one_ne_zero ?_ ?_",
                "      · simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, hx0_m]; push_cast; ring",
                "      · simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, hx0_m]; push_cast; ring",
                f"      · change f1 U V W = (((x0 : L) + ({b2 - 4} : L)) * ({T4_b[1]} : L) + ({T16_b[1]} : L)) * 1 ^ 2; linear_combination e1",
                f"      · change f2 U V W = (((x0 : L) + ({b2 - 4} : L)) * ({T4_b[2]} : L) + ({T16_b[2]} : L)) * 1 ^ 2; linear_combination e2",
            ])
        lines.extend([
            "    · rw [μX_of_eval_f_ne_zero hx] at hP'",
            "      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'",
            "      have hu' : uL = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit * z ^ 2 := by",
            "        have hz' : z ^ 2 = ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit)⁻¹ * uL := hz",
            "        rw [hz', mul_inv_cancel_left]",
            "      have hv := congrArg Units.val hu'",
            "      rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv",
            "      have key : αL * (2 * ((z⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 4 * (algebraMap L 𝐀 x - 𝐓) := by",
            "        have h1 : αL * ((z⁻¹ : 𝐀ˣ) : 𝐀) ^ 2 = algebraMap L 𝐀 x - 𝐓 := by",
            "          rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]",
            "        linear_combination 4 * h1",
            f"      obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange{tag} L (2 * ((z⁻¹ : 𝐀ˣ) : 𝐀))",
            "      have hk := hcoords U V W _ hs; rw [key] at hk",
            f"      have h4xT : 4 * (algebraMap L 𝐀 x - 𝐓) = algebraMap L 𝐀 (4 * x - ({T4_b[0]} : L)) + algebraMap L 𝐀 ({r1_pt} : L) * tL{tag} L + algebraMap L 𝐀 ({r2_pt} : L) * {b2L_str} := by",
            "        simp only [map_sub, map_mul, map_neg, map_one, map_ofNat, map_intCast]",
            f"        linear_combination -(four_T_eq_{tag} L)",
            "      rw [h4xT] at hk",
            f"      have hz0 : algebraMap L 𝐀 (f0 U V W - (4 * x - ({T4_b[0]} : L))) + algebraMap L 𝐀 (f1 U V W - ({r1_pt} : L)) * tL{tag} L + algebraMap L 𝐀 (f2 U V W - ({r2_pt} : L)) * {b2L_str} = 0 := by",
            "        simp only [map_sub] at hk ⊢; linear_combination -hk",
            f"      obtain ⟨-, e1, e2⟩ := coords_eq_zero_baseChange{tag} L _ _ _ hz0",
            f"      refine no_point_of_mod_pow O ρ mHalf hm1 oddSqs evenSqs hsq f1 f2 g1 g2 h1_hom h2_hom h1_scale h2_scale ({r1_pt} : O) ({r2_pt} : O) ({r1_pt} : ZMod M) ({r2_pt} : ZMod M) ?_ ?_ hpt_odd hpt_even U V W 1 one_ne_zero ?_ ?_",
            "      · simp only [map_neg, map_one, map_ofNat, map_intCast]",
            "      · simp only [map_neg, map_one, map_ofNat, map_intCast]",
            f"      · change f1 U V W = ({r1_pt} : L) * 1 ^ 2; linear_combination e1",
            f"      · change f2 U V W = ({r2_pt} : L) * 1 ^ 2; linear_combination e2",
            "",
        ])

        # Helper lookup for generator coords/polys
        gen_info_by_name = {f"Eta{i}": fus[i] for i in range(len(fus))}
        for pe in pi_elems:
            gen_info_by_name[pe["name"]] = pe

        for cl in classes:
            if not cl["kill"].startswith("mod"):
                continue
            M_cl = cl["M"]
            Qi = cl["Q"]
            cn = cl["name"]
            u_prod_expr = " * ".join(f"unit{gn}_{tag}" for gn in cl["gen_names"])
            u_coords = cl["coords"]
            u_in_AL = _fmt_lin3(u_coords[0], u_coords[1], u_coords[2], f"tL{tag} L", b2L_str)

            # 1. Exact quadratic expansion identity in (curve{tag}Model.baseChange L).toAffine.A!
            u_sym, v_sym, w_sym, t_sym = sp.symbols("u v w t")
            b2_sym = t_sym ** 2 if idx == 1 else (w0 + w1 * t_sym + t_sym ** 2) / 2
            u_el_sym = u_coords[0] + u_coords[1] * t_sym + u_coords[2] * b2_sym
            s_sym = u_sym + v_sym * t_sym + w_sym * b2_sym
            lhs_sym = sp.expand(u_el_sym * s_sym ** 2)

            def q_sym(qs):
                return qs[0]*u_sym**2 + qs[1]*u_sym*v_sym + qs[2]*u_sym*w_sym + qs[3]*v_sym**2 + qs[4]*v_sym*w_sym + qs[5]*w_sym**2

            rhs_sym = sp.expand(q_sym(Qi[0]) + q_sym(Qi[1]) * t_sym + q_sym(Qi[2]) * b2_sym)
            scale_q = 8 if idx == 2 else 1
            diff_poly = sp.Poly(sp.expand(scale_q * (lhs_sym - rhs_sym)), t_sym)
            g_sp = sp.Poly(t_sym**3 + g2*t_sym**2 + g1*t_sym + g0, t_sym)
            quo_sp, rem_sp = sp.div(diff_poly, g_sp, domain="ZZ[u,v,w]")
            assert rem_sp == 0, f"Nonzero rem for {spec.label} {cn}!"
            quo_str = str(sp.expand(quo_sp.as_expr())).replace("**", " ^ ")

            lines.extend([
                f"private theorem {cn}_mul_sq_coords_{tag} (U V W : L) (s : 𝐀)",
                f"    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL{tag} L + algebraMap L 𝐀 W * {b2L_str}) :",
                f"    ({u_in_AL}) * s ^ 2 =",
                f"      algebraMap L 𝐀 ({_fmt_quad_form(Qi[0])}) +",
                f"      algebraMap L 𝐀 ({_fmt_quad_form(Qi[1])}) * tL{tag} L +",
                f"      algebraMap L 𝐀 ({_fmt_quad_form(Qi[2])}) * {b2L_str} := by",
                "  have : CharZero L := algebraRat.charZero L",
                "  rw [hs]; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]",
                "  generalize algebraMap L 𝐀 U = u; generalize algebraMap L 𝐀 V = v; generalize algebraMap L 𝐀 W = w",
                f"  set t := tL{tag} L",
            ])
            if idx == 1:
                lines.append(f"  linear_combination ({quo_str}) * tL{tag}_cube L")
            else:
                lines.extend([
                    f"  have h2w : (2 : 𝐀) * ωL{tag} L = {w0} + {w1} * t + t ^ 2 := two_mul_ωL{tag} L",
                    f"  have h8 : (8 : 𝐀) * (({u_in_AL}) * (u + v * t + w * ωL{tag} L) ^ 2 - (({_fmt_quad_form(Qi[0], 'u', 'v', 'w')}) + ({_fmt_quad_form(Qi[1], 'u', 'v', 'w')}) * t + ({_fmt_quad_form(Qi[2], 'u', 'v', 'w')}) * ωL{tag} L)) = 0 := by",
                    "    have hL : (8 : 𝐀) * ((" + u_in_AL + ") * (u + v * t + w * ωL" + tag + " L) ^ 2) =",
                    f"        ((2 : 𝐀) * ({u_in_AL})) * ((2 : 𝐀) * (u + v * t + w * ωL{tag} L)) ^ 2 := by ring",
                    "    rw [mul_sub, hL]",
                    f"    have hu2 : (2 : 𝐀) * ({u_in_AL}) = {2 * u_coords[0] + u_coords[2] * w0} + ({2 * u_coords[1] + u_coords[2] * w1}) * t + ({u_coords[2]}) * t ^ 2 := by linear_combination ({u_coords[2]}) * h2w",
                    f"    have hs2 : (2 : 𝐀) * (u + v * t + w * ωL{tag} L) = 2 * u + ({w0}) * w + (2 * v + ({w1}) * w) * t + w * t ^ 2 := by linear_combination w * h2w",
                    "    rw [hu2, hs2]",
                    f"    linear_combination ({quo_str}) * tL{tag}_cube L - (4 * ({_fmt_quad_form(Qi[2], 'u', 'v', 'w')})) * h2w",
                    "  have h8inv : algebraMap L 𝐀 (1 / 8 : L) * 8 = 1 := by rw [← map_ofNat (algebraMap L 𝐀) 8, ← map_mul]; norm_num",
                    "  have hz := calc _ = algebraMap L 𝐀 (1 / 8 : L) * ((8 : 𝐀) * _) := by rw [← mul_assoc, h8inv, one_mul]",
                    "    _ = 0 := by rw [h8, mul_zero]",
                    "  linear_combination hz",
                ])
            lines.append("")

            # 2. Decide theorems mod M_cl (4 or 8) with raw integer coefficients so `congrArg ρ` closes in 1 line!
            odd_s = "{1}"
            ev_s = "{0}" if M_cl == 4 else "{0, 4}"
            mh = 2 if M_cl == 4 else 4
            g0_s = _fmt_quad_form(Qi[0], "a", "b", "c")
            g1_s = _fmt_quad_form(Qi[1], "a", "b", "c")
            g2_s = _fmt_quad_form(Qi[2], "a", "b", "c")
            lines.extend([
                f"private theorem {cn}_pt_odd_{tag} : ∀ a b c : ZMod {M_cl}, ∀ s ∈ ({odd_s} : Finset (ZMod {M_cl})),",
                f"    {g1_s} = ({r1_pt} : ZMod {M_cl}) * s → {g2_s} = ({r2_pt} : ZMod {M_cl}) * s → False := by decide",
                f"private theorem {cn}_pt_even_{tag} : ∀ a b c : ZMod {M_cl}, ∀ s ∈ ({ev_s} : Finset (ZMod {M_cl})),",
                f"    {g1_s} = ({r1_pt} : ZMod {M_cl}) * s → {g2_s} = ({r2_pt} : ZMod {M_cl}) * s → {mh} * a = 0 ∧ {mh} * b = 0 ∧ {mh} * c = 0 := by decide",
                f"private theorem {cn}_one_odd_{tag} : ∀ a b c : ZMod {M_cl}, ∀ s ∈ ({odd_s} : Finset (ZMod {M_cl})),",
                f"    {g0_s} = s → {g1_s} = 0 → {g2_s} = 0 → False := by decide",
                f"private theorem {cn}_one_even_{tag} : ∀ a b c : ZMod {M_cl}, ∀ s ∈ ({ev_s} : Finset (ZMod {M_cl})),",
                f"    {g0_s} = s → {g1_s} = 0 → {g2_s} = 0 → {mh} * a = 0 ∧ {mh} * b = 0 ∧ {mh} * c = 0 := by decide",
            ])
            if n_q2_roots == 1:
                r0_m8 = q2_info["r0_mod8"]
                c1_t2_raw = (r0_m8 + b2 - 4) * T4_b[1] + T16_b[1]
                c2_t2_raw = (r0_m8 + b2 - 4) * T4_b[2] + T16_b[2]
                lines.extend([
                    f"private theorem {cn}_t2_odd_{tag} : ∀ a b c : ZMod {M_cl}, ∀ s ∈ ({odd_s} : Finset (ZMod {M_cl})),",
                    f"    {g1_s} = ({c1_t2_raw} : ZMod {M_cl}) * s → {g2_s} = ({c2_t2_raw} : ZMod {M_cl}) * s → False := by decide",
                    f"private theorem {cn}_t2_even_{tag} : ∀ a b c : ZMod {M_cl}, ∀ s ∈ ({ev_s} : Finset (ZMod {M_cl})),",
                    f"    {g1_s} = ({c1_t2_raw} : ZMod {M_cl}) * s → {g2_s} = ({c2_t2_raw} : ZMod {M_cl}) * s → {mh} * a = 0 ∧ {mh} * b = 0 ∧ {mh} * c = 0 := by decide",
                ])
            lines.append("")

            # 3. `notMem_localCondition` proof for this class!
            rho_use = "ρ8" if M_cl == 8 else "((ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4)).comp ρ8)"
            sq_lem = "sq_cases_zmod4" if M_cl == 4 else "sq_cases_zmod8"
            lines.extend([
                f"theorem {cn}_{tag}_notMem_localCondition (hdiv2 : ∀ a : O, 4 * ρ8 a = 0 → (a : L) / 2 ∈ O) :",
                f"    ((({u_prod_expr} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M)) ∉ curve{tag}Model.toAffine.localCondition L := by",
                "  have : CharZero L := algebraRat.charZero L",
                f"  let ρ : O →+* ZMod {M_cl} := {rho_use}",
                f"  refine notMem_localCondition_of_mod_{tag} O ρ8 ρ {mh} (by decide) {odd_s} {ev_s} {sq_lem} hdiv2 ({u_prod_expr}) ({u_in_AL}) ?_",
                f"    (fun U V W ↦ {_fmt_quad_form(Qi[0])}) (fun U V W ↦ {_fmt_quad_form(Qi[1])}) (fun U V W ↦ {_fmt_quad_form(Qi[2])})",
                f"    (fun a b c ↦ {g0_s}) (fun a b c ↦ {g1_s}) (fun a b c ↦ {g2_s})",
                f"    ({cn}_mul_sq_coords_{tag} L) ?_ ?_ ?_ (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)",
                f"    {cn}_pt_odd_{tag} {cn}_pt_even_{tag} {cn}_one_odd_{tag} {cn}_one_even_{tag}" +
                (f" (fun y hy ↦ by simp only [ρ, RingHom.comp_apply, hy]; decide) {cn}_t2_odd_{tag} {cn}_t2_even_{tag}" if n_q2_roots == 1 and M_cl == 4 else
                 (f" (fun _ hy ↦ hy) {cn}_t2_odd_{tag} {cn}_t2_even_{tag}" if n_q2_roots == 1 else "")),
                "  · simp only [Units.val_mul, " + ", ".join(f"val_unit{gn}_{tag}" for gn in cl["gen_names"]) +
                f", map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, mapA_tA{tag}" +
                (f", mapA_ωA{tag}" if idx == 2 else "") + "]",
            ])
            if len(cl["gen_names"]) > 1:
                # Product of >= 2 generators in [1, tL, b2L]: reduce mod tL_cube (and two_mul_ωL if idx == 2)!
                prod_raw = pari(1)
                for gn in cl["gen_names"]:
                    prod_raw = prod_raw * gen_info_by_name[gn]["pol"]
                r_fac = len(cl["gen_names"])
                if idx == 1:
                    q_mp = _poly_div_exact_int(prod_raw - cl["pol"], f_red)
                    lines.append(f"    linear_combination ({_fmt_int_poly(q_mp, f'tL{tag} L')}) * tL{tag}_cube L")
                else:
                    p2_r = 1 << r_fac
                    q_mp = _poly_div_exact_int((prod_raw - cl["pol"]) * p2_r, f_red)
                    fac_exprs = []
                    fac_lin_defs = []
                    for fi, gn in enumerate(cl["gen_names"]):
                        gc = gen_info_by_name[gn]["coords"]
                        fe = _fmt_lin3(gc[0], gc[1], gc[2], f"tL{tag} L", b2L_str)
                        fe2 = _fmt_lin3(2 * gc[0] + gc[2] * w0, 2 * gc[1] + gc[2] * w1, gc[2], f"tL{tag} L", f"(tL{tag} L) ^ 2")
                        fac_exprs.append(fe)
                        fac_lin_defs.append((fi, fe, fe2, gc[2]))
                    prod_fe = " * ".join(f"({fe})" for fe in fac_exprs)
                    prod_2fe = " * ".join(f"((2 : 𝐀) * ({fe}))" for fe in fac_exprs)
                    lines.append(f"    have h2w := two_mul_ωL{tag} L")
                    for fi, fe, fe2, gc2 in fac_lin_defs:
                        lines.append(f"    have hf{fi} : (2 : 𝐀) * ({fe}) = {fe2} := by linear_combination ({gc2}) * h2w")
                    lines.append(f"    have hmul : ({p2_r} : 𝐀) * ({prod_fe} - ({u_in_AL})) = 0 := by")
                    lines.append(f"      have hs : ({p2_r} : 𝐀) * ({prod_fe}) = {prod_2fe} := by ring")
                    lines.append("      rw [mul_sub, hs, " + ", ".join(f"hf{fi}" for fi in range(r_fac)) + "]")
                    lines.append(f"      linear_combination ({_fmt_int_poly(q_mp, f'tL{tag} L')}) * tL{tag}_cube L - ({(p2_r // 2) * u_coords[2]}) * h2w")
                    lines.append(f"    have hinv : algebraMap L 𝐀 (1 / {p2_r} : L) * {p2_r} = 1 := by rw [← map_ofNat (algebraMap L 𝐀) {p2_r}, ← map_mul]; norm_num")
                    lines.append(f"    have hz : {prod_fe} - ({u_in_AL}) = 0 := by calc _ = algebraMap L 𝐀 (1 / {p2_r} : L) * (({p2_r} : 𝐀) * _) := by rw [← mul_assoc, hinv, one_mul]\n      _ = 0 := by rw [hmul, mul_zero]")
                    lines.append("    linear_combination hz")
            for qi in range(3):
                lines.extend([
                    "  · intro a b c r hr",
                    f"    have hO : {_fmt_quad_form(Qi[qi], 'a', 'b', 'c')} = r := Subtype.ext (by push_cast; exact hr)",
                    "    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat] using congrArg ρ hO",
                ])
            lines.append("")

        lines.extend([f"end LocalObstruction{tag}", ""])

    else:
        # n_q2_roots == 3: diagonal Q_2 obstruction over ℚ_[2] via Hensel roots (`431a1`, `503a1`, `503b1`)!
        hroots = q2_info["hensel_roots"]
        lines.extend([
            f"section DiagObstruction{tag}",
            "",
            "private theorem fact_prime_two_diag : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩",
            "attribute [local instance] fact_prime_two_diag",
            "",
            f"private def padicValSub2_{tag} : ValuationSubring ℚ_[2] where",
            "  carrier := {x : ℚ_[2] | ‖x‖ ≤ 1}",
            "  mul_mem' {a b} ha hb := by rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]",
            "  one_mem' := by simp",
            "  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)",
            "  zero_mem' := by simp",
            "  neg_mem' {a} ha := by simpa using ha",
            "  mem_or_inv_mem' x := by",
            "    by_cases h : ‖x‖ ≤ 1",
            "    · exact Or.inl h",
            "    · push Not at h; exact Or.inr (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le)",
            "",
            f"private def padicValSub2Equiv_{tag} : padicValSub2_{tag} ≃+* ℤ_[2] where",
            "  toFun x := ⟨x.1, x.2⟩",
            "  invFun z := ⟨z.1, z.2⟩",
            "  left_inv _ := rfl",
            "  right_inv _ := rfl",
            "  map_mul' _ _ := rfl",
            "  map_add' _ _ := rfl",
            "",
            f"private noncomputable def e2_{tag} : placeTwo{tag}.adicCompletion ℚ ≃+* ℚ_[2] :=",
            f"  (show Rat.HeightOneSpectrum.primesEquiv placeTwo{tag} = ⟨2, Nat.prime_two⟩ from Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _) ▸",
            f"    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv placeTwo{tag}).toRingEquiv",
            "",
            f"private theorem e2_{tag}_rat (q : ℚ) : e2_{tag} (algebraMap ℚ (placeTwo{tag}.adicCompletion ℚ) q) = (q : ℚ_[2]) := by",
            f"  rw [show algebraMap ℚ (placeTwo{tag}.adicCompletion ℚ) q = (q : placeTwo{tag}.adicCompletion ℚ) from rfl, map_ratCast]",
            "",
            f"private def f4Int_{tag} : ℤ[X] := X ^ 3 + C ({b2}) * X ^ 2 + C ({8 * b4}) * X + C ({16 * b6})",
            "",
            f"private theorem exists_div_pow_two_of_toZModPow_eq_zero_{tag} {{r : ℕ}} {{w : ℤ_[2]}}",
            "    (h : PadicInt.toZModPow r w = 0) : ∃ v : ℤ_[2], w = (2 : ℤ_[2]) ^ r * v := by",
            "  have hmem : w ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ r} := (SetLike.ext_iff.mp (PadicInt.ker_toZModPow r) w).mp h",
            "  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hmem",
            "  exact ⟨v, hv⟩",
            "",
            f"private theorem toZModPow_of_pow_two_mul_{tag} {{k r : ℕ}} {{v w : ℤ_[2]}} {{c : ℤ}}",
            "    (hmul : w = (2 : ℤ_[2]) ^ r * v)",
            "    (hw : PadicInt.toZModPow (k + r) w = ((2 ^ r * c : ℤ) : ZMod (2 ^ (k + r)))) :",
            "    PadicInt.toZModPow k v = (c : ZMod (2 ^ k)) := by",
            "  have hmem : (2 : ℤ_[2]) ^ r * (v - (c : ℤ_[2])) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (k + r)} := by",
            "    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, mul_sub, ← hmul, map_sub, hw, map_mul, map_pow, map_ofNat, map_intCast]",
            "    push_cast; rw [sub_self]",
            "  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem",
            "  have hpow : ((2 : ℕ) : ℤ_[2]) ^ (k + r) = (2 : ℤ_[2]) ^ r * ((2 : ℕ) : ℤ_[2]) ^ k := by rw [add_comm, pow_add]; rfl",
            "  rw [hpow, mul_assoc] at hq",
            "  have hsub : v - (c : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ k * q := mul_left_cancel₀ (pow_ne_zero r (by norm_num : (2 : ℤ_[2]) ≠ 0)) hq",
            "  have h0 : PadicInt.toZModPow k (v - (c : ℤ_[2])) = 0 := by rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact ⟨q, hsub⟩",
            "  rw [map_sub, map_intCast, sub_eq_zero] at h0; exact h0",
            "",
        ])
        # Emit the 3 Hensel roots z0, z1, z2 ∈ ℤ_[2] and their specs!
        for ri, hr in enumerate(hroots):
            a_r, e_r, v_r, pr_r = hr["a"], hr["e"], hr["v"], hr["prec"]
            val_fa = a_r ** 3 + b2 * a_r ** 2 + 8 * b4 * a_r + 16 * b6
            val_fpa = 3 * a_r ** 2 + 2 * b2 * a_r + 8 * b4
            assert val_fa % (1 << e_r) == 0 and val_fpa % (1 << (v_r + 1)) != 0
            lines.extend([
                f"private theorem exists_z{ri}_{tag} : ∃ z : ℤ_[2], aeval z f4Int_{tag} = 0 ∧ PadicInt.toZModPow {pr_r} z = ({a_r} : ZMod (2 ^ {pr_r})) := by",
                f"  refine exists_padicInt_root_mod2 f4Int_{tag} {a_r} (e := {e_r}) (v := {v_r}) (by omega) ?_ ?_",
                f"  · have hev : f4Int_{tag}.eval {a_r} = {val_fa} := by simp [f4Int_{tag}]",
                f"    rw [hev]; exact ⟨{val_fa // (1 << e_r)}, by norm_num⟩",
                f"  · have hder : f4Int_{tag}.derivative = C 3 * X ^ 2 + C ({2 * b2}) * X + C ({8 * b4}) := by",
                f"      simp only [f4Int_{tag}, derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X, zero_mul, zero_add, mul_one]; ring",
                f"    have hev : f4Int_{tag}.derivative.eval {a_r} = {val_fpa} := by rw [hder]; simp",
                "    rw [hev]; omega",
                "",
                f"private noncomputable def z{ri}_{tag} : ℤ_[2] := (exists_z{ri}_{tag}).choose",
                f"private theorem z{ri}_root_{tag} : (z{ri}_{tag} : ℚ_[2]) ^ 3 + ({b2}) * (z{ri}_{tag} : ℚ_[2]) ^ 2 + ({8 * b4}) * (z{ri}_{tag} : ℚ_[2]) + ({16 * b6}) = 0 := by",
                f"  have h := congrArg (algebraMap ℤ_[2] ℚ_[2]) (exists_z{ri}_{tag}).choose_spec.1",
                f"  simpa only [f4Int_{tag}, map_add, map_mul, map_pow, map_zero, aeval_X, aeval_C, eq_intCast, map_intCast] using h",
                f"private theorem z{ri}_mod_{tag} : PadicInt.toZModPow {pr_r} z{ri}_{tag} = ({a_r} : ZMod (2 ^ {pr_r})) := (exists_z{ri}_{tag}).choose_spec.2",
                "",
                f"private noncomputable def ev{ri}_{tag} : (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.A →+* ℚ_[2] :=",
                f"  AdjoinRoot.lift (e2_{tag}.toRingHom) ((z{ri}_{tag} : ℚ_[2]) / 4) (by",
                f"    have hf : (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.f = X ^ 3 + C (algebraMap ℚ _ {_fmt_rat_expr(a2_s)}) * X ^ 2 + C (algebraMap ℚ _ {_fmt_rat_expr(a4_s)}) * X + C (algebraMap ℚ _ {_fmt_rat_expr(a6_s)}) := by",
                f"      rw [baseChange_f, f_curve{tag}Model]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]",
                f"    rw [hf]; simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e2_{tag}_rat]",
                f"    have hz := z{ri}_root_{tag}; push_cast; linear_combination (1 / 64 : ℚ_[2]) * hz)",
                "",
                f"private theorem ev{ri}_four_T_{tag} : ev{ri}_{tag} (4 * AdjoinRoot.root (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.f) = (z{ri}_{tag} : ℚ_[2]) := by",
                f"  rw [map_mul, map_ofNat, ev{ri}_{tag}, AdjoinRoot.lift_root]; ring",
                "",
            ])
        # Distinctness of z0, z1, z2 and cubic root exhaustion + fCofactor vanishes at distinct roots!
        for i1, i2 in ((0, 1), (0, 2), (1, 2)):
            p_min = min(hroots[i1]["prec"], hroots[i2]["prec"])
            lines.extend([
                f"private theorem z{i1}_ne_z{i2}_{tag} : (z{i1}_{tag} : ℚ_[2]) ≠ (z{i2}_{tag} : ℚ_[2]) := by",
                "  intro h",
                f"  have hz : z{i1}_{tag} = z{i2}_{tag} := Subtype.ext h",
                f"  have h1 := PadicInt.cast_toZModPow {p_min} {hroots[i1]['prec']} (by omega) z{i1}_{tag}",
                f"  have h2 := PadicInt.cast_toZModPow {p_min} {hroots[i2]['prec']} (by omega) z{i2}_{tag}",
                f"  rw [z{i1}_mod_{tag}] at h1; rw [z{i2}_mod_{tag}] at h2; rw [hz] at h1",
                "  have hne : (ZMod.cast (" + str(hroots[i1]["a"]) + f" : ZMod (2 ^ {hroots[i1]['prec']})) : ZMod (2 ^ {p_min})) ≠ ZMod.cast (" + str(hroots[i2]["a"]) + f" : ZMod (2 ^ {hroots[i2]['prec']})) := by decide",
                "  exact hne (h1.trans h2.symm)",
                "",
            ])
        lines.extend([
            f"private theorem root_f_cases_{tag} {{x : placeTwo{tag}.adicCompletion ℚ}}",
            f"    (hx : (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.f.eval x = 0) :",
            f"    4 * e2_{tag} x = (z0_{tag} : ℚ_[2]) ∨ 4 * e2_{tag} x = (z1_{tag} : ℚ_[2]) ∨ 4 * e2_{tag} x = (z2_{tag} : ℚ_[2]) := by",
            f"  have hf : (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.f = X ^ 3 + C (algebraMap ℚ _ {_fmt_rat_expr(a2_s)}) * X ^ 2 + C (algebraMap ℚ _ {_fmt_rat_expr(a4_s)}) * X + C (algebraMap ℚ _ {_fmt_rat_expr(a6_s)}) := by",
            f"    rw [baseChange_f, f_curve{tag}Model]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]",
            "  rw [hf] at hx; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx",
            f"  have he := congrArg e2_{tag} hx; simp only [map_add, map_mul, map_pow, map_zero, e2_{tag}_rat] at he",
            f"  set y : ℚ_[2] := 4 * e2_{tag} x",
            f"  have hy : y ^ 3 + ({b2}) * y ^ 2 + ({8 * b4}) * y + ({16 * b6}) = 0 := by dsimp only [y]; push_cast at he; linear_combination 64 * he",
            f"  have h01 := z0_ne_z1_{tag}; have h02 := z0_ne_z2_{tag}; have h12 := z1_ne_z2_{tag}",
            f"  have hr0 := z0_root_{tag}; have hr1 := z1_root_{tag}; have hr2 := z2_root_{tag}",
            "  have hsum : (z0_" + tag + " : ℚ_[2]) + z1_" + tag + " + z2_" + tag + f" = -({b2}) := by",
            f"    have d01 : ((z0_{tag} : ℚ_[2]) - z1_{tag}) * ((z0_{tag} : ℚ_[2]) ^ 2 + z0_{tag} * z1_{tag} + z1_{tag} ^ 2 + ({b2}) * (z0_{tag} + z1_{tag}) + ({8 * b4})) = 0 := by linear_combination hr0 - hr1",
            f"    have q01 : (z0_{tag} : ℚ_[2]) ^ 2 + z0_{tag} * z1_{tag} + z1_{tag} ^ 2 + ({b2}) * (z0_{tag} + z1_{tag}) + ({8 * b4}) = 0 := (mul_eq_zero.mp d01).resolve_left (sub_ne_zero.mpr h01)",
            f"    have d02 : ((z0_{tag} : ℚ_[2]) - z2_{tag}) * ((z0_{tag} : ℚ_[2]) ^ 2 + z0_{tag} * z2_{tag} + z2_{tag} ^ 2 + ({b2}) * (z0_{tag} + z2_{tag}) + ({8 * b4})) = 0 := by linear_combination hr0 - hr2",
            f"    have q02 : (z0_{tag} : ℚ_[2]) ^ 2 + z0_{tag} * z2_{tag} + z2_{tag} ^ 2 + ({b2}) * (z0_{tag} + z2_{tag}) + ({8 * b4}) = 0 := (mul_eq_zero.mp d02).resolve_left (sub_ne_zero.mpr h02)",
            f"    have d12 : ((z1_{tag} : ℚ_[2]) - z2_{tag}) * ((z0_{tag} : ℚ_[2]) + z1_{tag} + z2_{tag} + ({b2})) = 0 := by linear_combination q01 - q02",
            "    linear_combination (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)",
            f"  have hprod : (y - (z0_{tag} : ℚ_[2])) * ((y - (z1_{tag} : ℚ_[2])) * (y - (z2_{tag} : ℚ_[2]))) = 0 := by",
            f"    have d01 : ((z0_{tag} : ℚ_[2]) - z1_{tag}) * ((z0_{tag} : ℚ_[2]) ^ 2 + z0_{tag} * z1_{tag} + z1_{tag} ^ 2 + ({b2}) * (z0_{tag} + z1_{tag}) + ({8 * b4})) = 0 := by linear_combination hr0 - hr1",
            f"    have q01 : (z0_{tag} : ℚ_[2]) ^ 2 + z0_{tag} * z1_{tag} + z1_{tag} ^ 2 + ({b2}) * (z0_{tag} + z1_{tag}) + ({8 * b4}) = 0 := (mul_eq_zero.mp d01).resolve_left (sub_ne_zero.mpr h01)",
            f"    linear_combination hy - hr0 - (y - z0_{tag}) * q01 + (y - z0_{tag}) * (y - z1_{tag}) * hsum",
            "  rcases mul_eq_zero.mp hprod with h0 | h12'",
            "  · exact Or.inl (sub_eq_zero.mp h0)",
            "  · rcases mul_eq_zero.mp h12' with h1 | h2",
            "    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))",
            "    · exact Or.inr (Or.inr (sub_eq_zero.mp h2))",
            "",
        ])
        for ri in range(3):
            lines.extend([
                f"private theorem ev{ri}_fCofactor_eq_zero_{tag} {{x : placeTwo{tag}.adicCompletion ℚ}}",
                f"    (hx : (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.f.eval x = 0)",
                f"    (hne : 4 * e2_{tag} x ≠ (z{ri}_{tag} : ℚ_[2])) :",
                f"    ev{ri}_{tag} (AdjoinRoot.mk (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.f ((curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.fCofactor x)) = 0 := by",
                f"  have hf : (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.f = X ^ 3 + C (algebraMap ℚ _ {_fmt_rat_expr(a2_s)}) * X ^ 2 + C (algebraMap ℚ _ {_fmt_rat_expr(a4_s)}) * X + C (algebraMap ℚ _ {_fmt_rat_expr(a6_s)}) := by",
                f"    rw [baseChange_f, f_curve{tag}Model]; simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]",
                f"  have ha₂ : (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.a₂ = algebraMap ℚ _ {_fmt_rat_expr(a2_s)} := by simp [WeierstrassCurve.baseChange, curve{tag}Model]",
                f"  have ha₄ : (curve{tag}Model.baseChange (placeTwo{tag}.adicCompletion ℚ)).toAffine.a₄ = algebraMap ℚ _ {_fmt_rat_expr(a4_s)} := by simp [WeierstrassCurve.baseChange, curve{tag}Model]",
                "  rw [hf] at hx; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx",
                f"  have he := congrArg e2_{tag} hx; simp only [map_add, map_mul, map_pow, map_zero, e2_{tag}_rat] at he",
                "  rw [fCofactor, ha₂, ha₄]",
                f"  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ev{ri}_{tag}, AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e2_{tag}_rat]",
                f"  have hne' : (z{ri}_{tag} : ℚ_[2]) / 4 - e2_{tag} x ≠ 0 := fun h0 ↦ hne (by linear_combination -4 * h0)",
                f"  have hz := z{ri}_root_{tag}",
                f"  have hmul : ((z{ri}_{tag} : ℚ_[2]) / 4 - e2_{tag} x) * (((z{ri}_{tag} : ℚ_[2]) / 4) ^ 2 + (e2_{tag} x + ({_fmt_rat_expr(a2_s)} : ℚ_[2])) * ((z{ri}_{tag} : ℚ_[2]) / 4) + (e2_{tag} x ^ 2 + ({_fmt_rat_expr(a2_s)} : ℚ_[2]) * e2_{tag} x + ({_fmt_rat_expr(a4_s)} : ℚ_[2]))) = 0 := by",
                "    push_cast at he ⊢; linear_combination (1 / 64 : ℚ_[2]) * hz - he",
                "  exact (mul_eq_zero.mp hmul).resolve_left hne'",
                "",
            ])

        # Emit each diag_mod{M} class obstruction!
        for cl in classes:
            if not cl["kill"].startswith("diag_mod"):
                continue
            cn = cl["name"]
            u_prod_expr = " * ".join(f"unit{gn}_{tag}" for gn in cl["gen_names"])
            usc = cl["u_int_scale"]
            d_odd, b_pow, u_ics = usc["d_odd"], usc["b_pow"], usc["cs"]
            sc_sq = (1 << (2 * b_pow)) * d_odd * d_odd
            sc_lin = (1 << b_pow) * d_odd
            o_wit = cl["o_wit"]
            t2_wits = cl["t2_wits"]
            dg = cl["diag"]
            M_cl, k_M, m_i, u_m, d12_m, d13_m = dg["M"], dg["k_M"], dg["m_i"], dg["u_m"], dg["d12_m"], dg["d13_m"]

            # Prove in A (over Q): sc_sq * u_prod = u_ics[0] + u_ics[1]*(4*T) + u_ics[2]*(4*T)^2!
            u_at_T = pari.lift(pari.Mod(pari.subst(cl["pol"], "x", ch_t), f4))
            # Note: sc_sq * u_at_T == u_ics[0] + u_ics[1]*x + u_ics[2]*x^2 mod f4!
            # Clear tA = t_of_r(T) directly: express u_prod in terms of T using ch_t!
            # Even simpler: in A, we know den_t * tA = T_int_pol(T) and 2*ωA = w0 + w1*tA + tA^2!
            # Compute (den_t^{2*deg_t} * idx^deg_w) * (sc_sq * prod_val - (u_ics[0] + u_ics[1]*4T + u_ics[2]*16T^2)) as exact multiple of f_4r_pol!
            # Better: express each factor in [1, T, T^2] via `tA = t_of_r(T)` and `ωA = b2_of_r(T)`!
            # Actually, we can prove `u_eq_u4` in 1 step by substituting `tA` and `ωA` (already defined in A!) and clearing denominators with `root_A_curve{tag}Model_eq`!
            # Wait: `A` IS a Field over ℚ (`AdjoinRoot f` with `f` irreducible? No, `AdjoinRoot` is a `CommRing` over `ℚ` where `algebraMap ℚ A` is injective and `n ≠ 0` is invertible via `algebraMap ℚ A (1 / n) * n = 1`!).
            # Even simpler: we evaluate `ev_i (mapA L2 u_prod)` DIRECTLY in `ℚ_[2]` (WHICH IS A FIELD!!), using `ev_i (mapA L2 tA)`!
            # WHOA!! STOP AND ADMIRE THAT!!
            # In `ℚ_[2]`, `ev_i (mapA L2 (AdjoinRoot.root f)) = z_i / 4`, so `ev_i (mapA L2 tA)` = `t_of_r(z_i / 4)`, `ev_i (mapA L2 ωA)` = `ω_of_r(z_i / 4)`, and `sc_sq * ev_i (mapA L2 u_prod) - (u_ics[0] + u_ics[1]*z_i + u_ics[2]*z_i^2)` is a rational polynomial in `z_i` divisible by `f4(z_i)` — proved by ONE `linear_combination (...) * z{ri}_root_{tag}` IN THE FIELD `ℚ_[2]`!!
            # ZERO clearing of denominators in `A`, works identically for `idx=1` and `idx=2` and ANY product length!!
            gen_info_by_name = {f"Eta{i}": fus[i] for i in range(len(fus))}
            for pe in pi_elems:
                gen_info_by_name[pe["name"]] = pe
            prod_in_t = pari(1)
            for gn in cl["gen_names"]:
                prod_in_t = prod_in_t * gen_info_by_name[gn]["pol"]
            # Substitute x -> ch_t(y) (where y = z_i = 4*T):
            diff_y = sc_sq * pari.subst(prod_in_t, "x", pari.lift(ch_t)) - (u_ics[0] + u_ics[1] * pari("x") + u_ics[2] * pari("x") ** 2)
            rem_y = pari.divrem(diff_y, f4)
            assert rem_y[1] == 0
            q_y_fr = _poly_to_fracs(rem_y[0], _safe_deg(rem_y[0]))

            def fmt_q_z(ri_z: int) -> str:
                parts = []
                for deg, q in enumerate(q_y_fr):
                    if q == 0:
                        continue
                    zp = "" if deg == 0 else (f" * (z{ri_z}_{tag} : ℚ_[2])" if deg == 1 else f" * (z{ri_z}_{tag} : ℚ_[2]) ^ {deg}")
                    parts.append(f"({_fmt_rat_expr(q)} : ℚ_[2]){zp}")
                return " + ".join(parts) if parts else "0"

            for ri in range(3):
                lines.extend([
                    f"private theorem ev{ri}_u_{cn}_{tag} : ({sc_sq} : ℚ_[2]) * ev{ri}_{tag} (curve{tag}Model.toAffine.mapA _ (({u_prod_expr} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.A)) = (({u_ics[0]} : ℤ_[2]) + ({u_ics[1]} : ℤ_[2]) * z{ri}_{tag} + ({u_ics[2]} : ℤ_[2]) * z{ri}_{tag} ^ 2 : ℤ_[2]) := by",
                    "  have hroot : curve" + tag + "Model.toAffine.mapA (placeTwo" + tag + ".adicCompletion ℚ) (AdjoinRoot.root curve" + tag + "Model.toAffine.f) = AdjoinRoot.root (curve" + tag + "Model.baseChange (placeTwo" + tag + ".adicCompletion ℚ)).toAffine.f := by",
                    "    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]",
                    "  simp only [Units.val_mul, " + ", ".join(f"val_unit{gn}_{tag}" for gn in cl["gen_names"]) +
                    (f", ωA{tag}" if idx == 2 else "") +
                    f", tA{tag}, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, mapA_algebraMap, hroot, ev{ri}_{tag}, AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e2_{tag}_rat]",
                    f"  push_cast; linear_combination ({fmt_q_z(ri)}) * z{ri}_root_{tag}",
                    "",
                ])

            # Decide theorems for no_diag_of_mod_pow mod M_cl (8, 16, or 32)
            odd_s_d = "{1}" if M_cl == 8 else ("{1, 9}" if M_cl == 16 else "{1, 9, 17, 25}")
            ev_s_d = "{0, 4}" if M_cl in (8, 16) else "{0, 4, 16}"
            mh_d = M_cl // 2
            sq_lem_d = f"sq_cases_zmod{M_cl}"
            lines.extend([
                f"private theorem {cn}_diag_odd_{tag} :",
                f"    ∀ sa ∈ ({odd_s_d} : Finset (ZMod {M_cl})) ∪ ({ev_s_d} : Finset (ZMod {M_cl})),",
                f"    ∀ sb ∈ ({odd_s_d} : Finset (ZMod {M_cl})) ∪ ({ev_s_d} : Finset (ZMod {M_cl})),",
                f"    ∀ sc ∈ ({odd_s_d} : Finset (ZMod {M_cl})) ∪ ({ev_s_d} : Finset (ZMod {M_cl})),",
                f"    ∀ sd ∈ ({odd_s_d} : Finset (ZMod {M_cl})),",
                f"    ({u_m[0]} : ZMod {M_cl}) * sa - ({u_m[1]} : ZMod {M_cl}) * sb = ({d12_m} : ZMod {M_cl}) * sd →",
                f"    ({u_m[0]} : ZMod {M_cl}) * sa - ({u_m[2]} : ZMod {M_cl}) * sc = ({d13_m} : ZMod {M_cl}) * sd → False := by decide",
                f"private theorem {cn}_diag_even_{tag} :",
                f"    ∀ sa ∈ ({odd_s_d} : Finset (ZMod {M_cl})) ∪ ({ev_s_d} : Finset (ZMod {M_cl})),",
                f"    ∀ sb ∈ ({odd_s_d} : Finset (ZMod {M_cl})) ∪ ({ev_s_d} : Finset (ZMod {M_cl})),",
                f"    ∀ sc ∈ ({odd_s_d} : Finset (ZMod {M_cl})) ∪ ({ev_s_d} : Finset (ZMod {M_cl})),",
                f"    ∀ sd ∈ ({ev_s_d} : Finset (ZMod {M_cl})),",
                f"    ({u_m[0]} : ZMod {M_cl}) * sa - ({u_m[1]} : ZMod {M_cl}) * sb = ({d12_m} : ZMod {M_cl}) * sd →",
                f"    ({u_m[0]} : ZMod {M_cl}) * sa - ({u_m[2]} : ZMod {M_cl}) * sc = ({d13_m} : ZMod {M_cl}) * sd →",
                f"    sa ∈ ({ev_s_d} : Finset (ZMod {M_cl})) ∧ sb ∈ ({ev_s_d} : Finset (ZMod {M_cl})) ∧ sc ∈ ({ev_s_d} : Finset (ZMod {M_cl})) := by decide",
                "",
            ])

            # Main theorem `{cn}_{tag}_notMem_localCondition` at placeTwo{tag}!
            i0 = o_wit["root_idx"]
            lines.extend([
                f"theorem {cn}_{tag}_notMem_localCondition :",
                f"    ((({u_prod_expr} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M)) ∉ curve{tag}Model.toAffine.localCondition (placeTwo{tag}.adicCompletion ℚ) := by",
                "  classical",
                "  rw [mem_localCondition_iff, localRes_mk]",
                f"  let L2 := placeTwo{tag}.adicCompletion ℚ",
                f"  set uL : (curve{tag}Model.baseChange L2).toAffine.Aˣ := Units.map (curve{tag}Model.toAffine.mapA L2).toMonoidHom ({u_prod_expr})",
                "  rintro ⟨P, hP⟩",
                f"  have hP' : (curve{tag}Model.baseChange L2).toAffine.μ₀ (Multiplicative.toAdd P) = ((uL : _) : (curve{tag}Model.baseChange L2).toAffine.M) := by rw [← μ_apply]; exact hP",
                "  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩",
                # Case 1: P = 0 (O branch)
                "  · rw [hPt] at hP'",
                f"    have h1 : ((uL : _) : (curve{tag}Model.baseChange L2).toAffine.M) = 1 := hP'.symm",
                "    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1",
                "    obtain ⟨z, hz⟩ := h1",
                f"    have hev := congrArg ev{i0}_{tag} hz",
                f"    have hsq : IsSquare (({u_ics[0]} : ℤ_[2]) + ({u_ics[1]} : ℤ_[2]) * z{i0}_{tag} + ({u_ics[2]} : ℤ_[2]) * z{i0}_{tag} ^ 2 : ℚ_[2]) := by",
                f"      refine ⟨({sc_lin} : ℚ_[2]) * ev{i0}_{tag} z, ?_⟩",
                f"      have hu := ev{i0}_u_{cn}_{tag}",
                "      change _ = _ at hu",
                f"      rw [← hu]; change ({sc_sq} : ℚ_[2]) * ev{i0}_{tag} (uL : _) = _; rw [← hev, map_pow]; ring",
                f"    have hmod_z : PadicInt.toZModPow {o_wit['k'] + 3} z{i0}_{tag} = ({hroots[i0]['a']} : ZMod (2 ^ {o_wit['k'] + 3})) := by",
                f"      have h := PadicInt.cast_toZModPow {o_wit['k'] + 3} {hroots[i0]['prec']} (by omega) z{i0}_{tag}",
                f"      rw [z{i0}_mod_{tag}] at h; rw [← h]; decide",
                f"    refine not_isSquare_padic_of_mod_eight (k := {o_wit['k']}) (a := {o_wit['a']}) ?_ (by omega) ({'Or.inl (by decide)' if o_wit['k'] % 2 == 1 else 'Or.inr (by omega)'}) hsq",
                "    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_intCast, hmod_z]; decide",
                # Case 2: P = some x y
                "  · rw [hPt, μ₀_some] at hP'",
                f"    by_cases hx : (curve{tag}Model.baseChange L2).toAffine.f.eval x = 0",
                # Subcase 2a: 2-torsion (f(x) = 0)
                "    · rw [μX_of_eval_f_eq_zero hx] at hP'",
                "      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'",
                "      have hu' : uL = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit * z ^ 2 := by",
                "        have hz' : z ^ 2 = ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit)⁻¹ * uL := hz",
                "        rw [hz', mul_inv_cancel_left]",
                "      have hv := congrArg Units.val hu'",
                "      rw [Units.val_mul, IsUnit.unit_spec, Units.val_pow_eq_pow_val, map_add, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv",
                f"      rcases root_f_cases_{tag} hx with hxj | hxj | hxj",
            ])
            for j in range(3):
                wj = t2_wits[j]
                iw = wj["eval_idx"]
                kw, aw = wj["k"], wj["a"]
                neq_lem = f"z{j}_ne_z{iw}_{tag}" if j < iw else f"(z{iw}_ne_z{j}_{tag}).symm"
                lines.extend([
                    f"      · have hcof0 := ev{iw}_fCofactor_eq_zero_{tag} hx (by rw [hxj]; exact {neq_lem})",
                    f"        have hev := congrArg ev{iw}_{tag} hv",
                    f"        simp only [map_add, map_sub, map_mul, map_pow, hcof0, add_zero, ev{iw}_{tag}, AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hev",
                    f"        have hsq : IsSquare (((z{j}_{tag} - z{iw}_{tag}) * (({u_ics[0]} : ℤ_[2]) + ({u_ics[1]} : ℤ_[2]) * z{iw}_{tag} + ({u_ics[2]} : ℤ_[2]) * z{iw}_{tag} ^ 2) : ℤ_[2]) : ℚ_[2]) := by",
                    f"          have hu := ev{iw}_u_{cn}_{tag}",
                    f"          refine ⟨2 * ({sc_lin} : ℚ_[2]) * ev{iw}_{tag} (uL : _) * ev{iw}_{tag} ((z⁻¹ : _) : _), ?_⟩",
                    "          have hinvz : ev" + str(iw) + "_" + tag + " (z : _) * ev" + str(iw) + "_" + tag + " ((z⁻¹ : _) : _) = 1 := by rw [← map_mul, Units.mul_inv, map_one]",
                    f"          have hsub : (z{j}_{tag} : ℚ_[2]) - z{iw}_{tag} = 4 * (e2_{tag} x - (z{iw}_{tag} : ℚ_[2]) / 4) := by rw [← hxj]; ring",
                    f"          push_cast; rw [hsub, ← hu]; change _ = (2 * ({sc_lin} : ℚ_[2]) * ev{iw}_{tag} (uL : _) * ev{iw}_{tag} ((z⁻¹ : _) : _)) * _",
                    f"          have hev' : ev{iw}_{tag} (uL : _) = (e2_{tag} x - (z{iw}_{tag} : ℚ_[2]) / 4) * (ev{iw}_{tag} (z : _)) ^ 2 := hev",
                    "          have hkey : (e2_" + tag + " x - (z" + str(iw) + "_" + tag + " : ℚ_[2]) / 4) = ev" + str(iw) + "_" + tag + " (uL : _) * (ev" + str(iw) + "_" + tag + " ((z⁻¹ : _) : _)) ^ 2 := by",
                    "            rw [hev', mul_assoc, ← mul_pow, hinvz, one_pow, mul_one]",
                    "          rw [hkey]; ring",
                    f"        have hmj : PadicInt.toZModPow {kw + 3} z{j}_{tag} = ({hroots[j]['a']} : ZMod (2 ^ {kw + 3})) := by",
                    f"          have h := PadicInt.cast_toZModPow {kw + 3} {hroots[j]['prec']} (by omega) z{j}_{tag}; rw [z{j}_mod_{tag}] at h; rw [← h]; decide",
                    f"        have hmi : PadicInt.toZModPow {kw + 3} z{iw}_{tag} = ({hroots[iw]['a']} : ZMod (2 ^ {kw + 3})) := by",
                    f"          have h := PadicInt.cast_toZModPow {kw + 3} {hroots[iw]['prec']} (by omega) z{iw}_{tag}; rw [z{iw}_mod_{tag}] at h; rw [← h]; decide",
                    f"        refine not_isSquare_padic_of_mod_eight (k := {kw}) (a := {aw}) ?_ (by omega) ({'Or.inl (by decide)' if kw % 2 == 1 else 'Or.inr (by omega)'}) hsq",
                    "        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_intCast, hmj, hmi]; decide",
                ])
            # Subcase 2b: non-2-torsion point (f(x) ≠ 0) -> diagonal system via no_diag_of_mod_pow!
            lines.extend([
                "    · rw [μX_of_eval_f_ne_zero hx] at hP'",
                "      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'",
                "      have hu' : uL = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit * z ^ 2 := by",
                "        have hz' : z ^ 2 = ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit)⁻¹ * uL := hz",
                "        rw [hz', mul_inv_cancel_left]",
                "      have hv := congrArg Units.val hu'",
                "      rw [Units.val_mul, IsUnit.unit_spec, Units.val_pow_eq_pow_val, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv",
                f"      let ρM : padicValSub2_{tag} →+* ZMod {M_cl} := ((ZMod.ringEquivCongr (by norm_num : 2 ^ {k_M} = {M_cl})).toRingHom.comp (PadicInt.toZModPow (p := 2) {k_M})).comp (padicValSub2Equiv_{tag}).toRingHom",
            ])
            for ri in range(3):
                mi_r = m_i[ri]
                lines.extend([
                    f"      let w{ri} : ℤ_[2] := ({u_ics[0]} : ℤ_[2]) + ({u_ics[1]} : ℤ_[2]) * z{ri}_{tag} + ({u_ics[2]} : ℤ_[2]) * z{ri}_{tag} ^ 2",
                    f"      have hkey{ri} : (w{ri} : ℚ_[2]) * ((2 / ({sc_lin} : ℚ_[2])) * ev{ri}_{tag} ((z⁻¹ : _) : _)) ^ 2 = 4 * e2_{tag} x - (z{ri}_{tag} : ℚ_[2]) := by",
                    f"        have hu := ev{ri}_u_{cn}_{tag}",
                    f"        have hev := congrArg ev{ri}_{tag} hv",
                    f"        simp only [map_sub, map_mul, map_pow, ev{ri}_{tag}, AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hev",
                    f"        have hinvz : ev{ri}_{tag} (z : _) * ev{ri}_{tag} ((z⁻¹ : _) : _) = 1 := by rw [← map_mul, Units.mul_inv, map_one]",
                    f"        have h1 : ev{ri}_{tag} (uL : _) * (ev{ri}_{tag} ((z⁻¹ : _) : _)) ^ 2 = e2_{tag} x - (z{ri}_{tag} : ℚ_[2]) / 4 := by",
                    "          rw [hev, mul_assoc, ← mul_pow, hinvz, one_pow, mul_one]",
                    f"        dsimp only [w{ri}]; rw [← hu]; change ({sc_sq} : ℚ_[2]) * ev{ri}_{tag} (uL : _) * _ = _",
                    f"        have hsc0 : ({sc_lin} : ℚ_[2]) ≠ 0 := by norm_num",
                    f"        have hdiv : ({sc_sq} : ℚ_[2]) * (2 / ({sc_lin} : ℚ_[2])) ^ 2 = 4 := by field_simp [hsc0]; norm_num",
                    "        calc ({sc_sq} : ℚ_[2]) * ev" + str(ri) + "_" + tag + " (uL : _) * ((2 / (" + str(sc_lin) + " : ℚ_[2])) * ev" + str(ri) + "_" + tag + " ((z⁻¹ : _) : _)) ^ 2",
                    f"            = (({sc_sq} : ℚ_[2]) * (2 / ({sc_lin} : ℚ_[2])) ^ 2) * (ev{ri}_{tag} (uL : _) * (ev{ri}_{tag} ((z⁻¹ : _) : _)) ^ 2) := by ring",
                    "          _ = 4 * (e2_" + tag + " x - (z" + str(ri) + "_" + tag + " : ℚ_[2]) / 4) := by rw [hdiv, h1]",
                    "          _ = _ := by ring",
                ])
                if mi_r == 0:
                    lines.extend([
                        f"      let ueff{ri} : ℤ_[2] := w{ri}",
                        f"      let S{ri} : ℚ_[2] := (2 / ({sc_lin} : ℚ_[2])) * ev{ri}_{tag} ((z⁻¹ : _) : _)",
                        f"      have hS{ri} : (ueff{ri} : ℚ_[2]) * S{ri} ^ 2 = 4 * e2_{tag} x - (z{ri}_{tag} : ℚ_[2]) := hkey{ri}",
                        f"      have hu{ri}_mod : PadicInt.toZModPow {k_M} ueff{ri} = ({u_m[ri]} : ZMod (2 ^ {k_M})) := by",
                        f"        have hm := PadicInt.cast_toZModPow {k_M} {hroots[ri]['prec']} (by omega) z{ri}_{tag}",
                        f"        rw [z{ri}_mod_{tag}] at hm",
                        f"        have hzm : PadicInt.toZModPow {k_M} z{ri}_{tag} = ({hroots[ri]['a']} : ZMod (2 ^ {k_M})) := by rw [← hm]; decide",
                        "        dsimp only [ueff" + str(ri) + ", w" + str(ri) + "]; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_intCast, hzm]; decide",
                    ])
                else:
                    lines.extend([
                        f"      have hw{ri}_0 : PadicInt.toZModPow {2 * mi_r} w{ri} = 0 := by",
                        f"        have hm := PadicInt.cast_toZModPow {2 * mi_r} {hroots[ri]['prec']} (by omega) z{ri}_{tag}",
                        f"        rw [z{ri}_mod_{tag}] at hm",
                        f"        have hzm : PadicInt.toZModPow {2 * mi_r} z{ri}_{tag} = ({hroots[ri]['a']} : ZMod (2 ^ {2 * mi_r})) := by rw [← hm]; decide",
                        "        dsimp only [w" + str(ri) + "]; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_intCast, hzm]; decide",
                        f"      obtain ⟨ueff{ri}, hueff{ri}⟩ := exists_div_pow_two_of_toZModPow_eq_zero_{tag} hw{ri}_0",
                        f"      let S{ri} : ℚ_[2] := (2 : ℚ_[2]) ^ {mi_r} * ((2 / ({sc_lin} : ℚ_[2])) * ev{ri}_{tag} ((z⁻¹ : _) : _))",
                        f"      have hS{ri} : (ueff{ri} : ℚ_[2]) * S{ri} ^ 2 = 4 * e2_{tag} x - (z{ri}_{tag} : ℚ_[2]) := by",
                        f"        have hw_q : (w{ri} : ℚ_[2]) = (2 : ℚ_[2]) ^ {2 * mi_r} * (ueff{ri} : ℚ_[2]) := by simpa [map_mul, map_pow] using congrArg (algebraMap ℤ_[2] ℚ_[2]) hueff{ri}",
                        f"        dsimp only [S{ri}]; rw [← hkey{ri}, hw_q]; ring",
                        f"      have hu{ri}_mod : PadicInt.toZModPow {k_M} ueff{ri} = ({u_m[ri]} : ZMod (2 ^ {k_M})) := by",
                        f"        refine toZModPow_of_pow_two_mul_{tag} hueff{ri} ?_",
                        f"        have hm := PadicInt.cast_toZModPow {k_M + 2 * mi_r} {hroots[ri]['prec']} (by omega) z{ri}_{tag}",
                        f"        rw [z{ri}_mod_{tag}] at hm",
                        f"        have hzm : PadicInt.toZModPow {k_M + 2 * mi_r} z{ri}_{tag} = ({hroots[ri]['a']} : ZMod (2 ^ {k_M + 2 * mi_r})) := by rw [← hm]; decide",
                        "        dsimp only [w" + str(ri) + "]; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat, map_intCast, hzm]; decide",
                    ])
            lines.extend([
                f"      have hd12_mod : PadicInt.toZModPow {k_M} (z1_{tag} - z0_{tag}) = ({d12_m} : ZMod (2 ^ {k_M})) := by",
                f"        have h0 := PadicInt.cast_toZModPow {k_M} {hroots[0]['prec']} (by omega) z0_{tag}; rw [z0_mod_{tag}] at h0",
                f"        have h1 := PadicInt.cast_toZModPow {k_M} {hroots[1]['prec']} (by omega) z1_{tag}; rw [z1_mod_{tag}] at h1",
                f"        rw [map_sub, ← h0, ← h1]; decide",
                f"      have hd13_mod : PadicInt.toZModPow {k_M} (z2_{tag} - z0_{tag}) = ({d13_m} : ZMod (2 ^ {k_M})) := by",
                f"        have h0 := PadicInt.cast_toZModPow {k_M} {hroots[0]['prec']} (by omega) z0_{tag}; rw [z0_mod_{tag}] at h0",
                f"        have h2 := PadicInt.cast_toZModPow {k_M} {hroots[2]['prec']} (by omega) z2_{tag}; rw [z2_mod_{tag}] at h2",
                f"        rw [map_sub, ← h0, ← h2]; decide",
                f"      refine no_diag_of_mod_pow padicValSub2_{tag} ρM {mh_d} (by decide) {odd_s_d} {ev_s_d} {sq_lem_d}",
                f"        (padicValSub2Equiv_{tag}.symm ueff0) (padicValSub2Equiv_{tag}.symm ueff1) (padicValSub2Equiv_{tag}.symm ueff2)",
                f"        (padicValSub2Equiv_{tag}.symm (z1_{tag} - z0_{tag})) (padicValSub2Equiv_{tag}.symm (z2_{tag} - z0_{tag}))",
                f"        {u_m[0]} {u_m[1]} {u_m[2]} {d12_m} {d13_m} ?_ ?_ ?_ ?_ ?_ {cn}_diag_odd_{tag} {cn}_diag_even_{tag} (by decide)",
                "        S0 S1 S2 1 one_ne_zero ?_ ?_",
                "      · simp only [ρM, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, hu0_mod]; rfl",
                "      · simp only [ρM, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, hu1_mod]; rfl",
                "      · simp only [ρM, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, hu2_mod]; rfl",
                "      · simp only [ρM, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, hd12_mod]; rfl",
                "      · simp only [ρM, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, hd13_mod]; rfl",
                "      · change (ueff0 : ℚ_[2]) * S0 ^ 2 - (ueff1 : ℚ_[2]) * S1 ^ 2 = ((z1_" + tag + " : ℚ_[2]) - z0_" + tag + ") * 1 ^ 2; linear_combination hS0 - hS1",
                "      · change (ueff0 : ℚ_[2]) * S0 ^ 2 - (ueff2 : ℚ_[2]) * S2 ^ 2 = ((z2_" + tag + " : ℚ_[2]) - z0_" + tag + ") * 1 ^ 2; linear_combination hS0 - hS2",
                "",
            ])
        lines.extend([f"end DiagObstruction{tag}", ""])

    # C. Final assembly: unit distinctness, φ.ker classification, selmerGroup₂ = ⊥, rank = 0, Ш[2] = ⊥!
    class_by_names = {tuple(cl["gen_names"]): cl for cl in classes}

    def emit_not_mem_loc_term(cl: Dict) -> str:
        cn = cl["name"]
        if cl["kill"] == "real":
            return f"{cn}_{tag}_notMem_real"
        elif cl["kill"].startswith("mod"):
            return (
                f"(@{cn}_{tag}_notMem_localCondition _ _ "
                f"(HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo{tag}) "
                f"(placeTwo{tag}.adicCompletionIntegers ℚ) reductionModEight{tag} div_two_mem_of_four_mul_{tag})"
            )
        else:
            return f"{cn}_{tag}_notMem_localCondition"

    # Helper lemmas for each nontrivial class: `u_prod ≠ 1` and `m ∈ selmerGroup₂ (fun _ : Unit ↦ ℝ) → m ≠ u_prod`
    for cl in classes:
        cn = cl["name"]
        u_prod_expr = " * ".join(f"unit{gn}_{tag}" for gn in cl["gen_names"])
        kill_term = emit_not_mem_loc_term(cl)
        lines.extend([
            f"private theorem {cn}_{tag}_ne_one :",
            f"    ((({u_prod_expr} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M)) ≠ 1 :=",
            f"  fun h ↦ {kill_term} (h ▸ Subgroup.one_mem _)",
            "",
        ])

    # Characterize φ.ker (size <= 2 for r2=1; size <= 4 for r2=0)
    if len(fus) == 1:
        lines.extend([
            f"private theorem eq_one_or_eq_of_card_le_two_{tag} {{G : Type*}} [Group G] [Finite G]",
            "    (h : Nat.card G ≤ 2) {e : G} (he : e ≠ 1) (x : G) : x = 1 ∨ x = e := by",
            "  classical; by_contra hx; rw [not_or] at hx",
            "  have : Fintype G := Fintype.ofFinite G",
            "  have hs : ({1, e, x} : Finset G).card = 3 := by",
            "    rw [Finset.card_insert_of_notMem (by simp [he.symm, Ne.symm hx.1]), Finset.card_pair (Ne.symm hx.2)]",
            "  have h3 := Finset.card_le_univ ({1, e, x} : Finset G)",
            "  rw [hs, ← Nat.card_eq_fintype_card] at h3; omega",
            "",
            "open scoped Classical in",
            f"theorem eq_one_or_eta_{tag} {{m : curve{tag}Model.toAffine.M}}",
            f"    (hmA : m ∈ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)",
            f"    (hN : curve{tag}Model.toAffine.normM m = 1) :",
            f"    m = 1 ∨ m = ((unitEta0_{tag} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) := by",
            f"  have hA := card_selmerGroupA_empty_curve{tag}Model",
            f"  have : Finite (curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) := Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)",
            f"  let φ := curve{tag}Model.toAffine.normM.domRestrict (curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)",
            f"  let n : curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := ⟨_, curve{tag}Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩",
            "  have hn1 : φ n ≠ 1 := by",
            f"    change curve{tag}Model.toAffine.normM (QuotientGroup.mk (-1 : curve{tag}Model.toAffine.Aˣ)) ≠ 1",
            "    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]",
            "    rintro ⟨z, hz⟩; have hz' : z ^ 2 = -1 := by simpa using hz; nlinarith [sq_nonneg z]",
            f"  have hrange : 2 ≤ Nat.card (MonoidHom.range (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by",
            f"    have hfin : Finite (MonoidHom.range (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=",
            f"      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)",
            "    let s : Finset NormClass := {1, φ n}",
            "    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)",
            f"    have hsub : (s : Set NormClass) ⊆ (MonoidHom.range (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ : Set NormClass) := by",
            "      intro x hx; simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx",
            "      rcases hx with rfl | rfl; exact Subgroup.one_mem _; exact ⟨n, rfl⟩",
            "    have h := Set.ncard_le_ncard hsub (Set.finite_coe_iff.mp hfin)",
            "    rw [Set.ncard_coe_finset, hs] at h; rwa [← Nat.card_coe_set_eq] at h",
            f"  have hmul := Subgroup.card_ker_mul_card_range (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ",
            "  rw [hA] at hmul",
            "  have hker : Nat.card φ.ker ≤ 2 := by nlinarith",
            f"  let e : φ.ker := ⟨⟨_, unitEta0_{tag}_mem_selmerGroupA⟩, by rw [MonoidHom.mem_ker]; exact normM_unitEta0_{tag}⟩",
            f"  have he : e ≠ 1 := fun h ↦ Eta0_{tag}_ne_one (congrArg (fun x : φ.ker ↦ ((x : curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve{tag}Model.toAffine.M)) h)",
            "  let k : φ.ker := ⟨⟨m, hmA⟩, by rw [MonoidHom.mem_ker]; exact hN⟩",
            f"  rcases eq_one_or_eq_of_card_le_two_{tag} hker he k with h | h",
            f"  · exact Or.inl (congrArg (fun x : φ.ker ↦ ((x : curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve{tag}Model.toAffine.M)) h)",
            f"  · exact Or.inr (congrArg (fun x : φ.ker ↦ ((x : curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve{tag}Model.toAffine.M)) h)",
            "",
        ])
    else:
        assert len(fus) == 2
        lines.extend([
            f"private theorem eq_of_card_le_four_{tag} {{G : Type*}} [Group G] [Finite G]",
            "    (h : Nat.card G ≤ 4) {e0 e1 e01 : G}",
            "    (h0 : e0 ≠ 1) (h1 : e1 ≠ 1) (h01 : e01 ≠ 1) (h0_1 : e0 ≠ e1) (h0_01 : e0 ≠ e01) (h1_01 : e1 ≠ e01)",
            "    (x : G) : x = 1 ∨ x = e0 ∨ x = e1 ∨ x = e01 := by",
            "  classical; by_contra hx; push Not at hx; obtain ⟨hx1, hx0, hx1', hx01⟩ := hx",
            "  have : Fintype G := Fintype.ofFinite G",
            "  have hs : ({1, e0, e1, e01, x} : Finset G).card = 5 := by",
            "    rw [Finset.card_insert_of_notMem (by simp [h0.symm, h1.symm, h01.symm, Ne.symm hx1]),",
            "      Finset.card_insert_of_notMem (by simp [h0_1, h0_01, Ne.symm hx0]),",
            "      Finset.card_insert_of_notMem (by simp [h1_01, Ne.symm hx1']),",
            "      Finset.card_pair (Ne.symm hx01)]",
            "  have h5 := Finset.card_le_univ ({1, e0, e1, e01, x} : Finset G)",
            "  rw [hs, ← Nat.card_eq_fintype_card] at h5; omega",
            "",
            "open scoped Classical in",
            f"theorem eq_one_or_eta_{tag} {{m : curve{tag}Model.toAffine.M}}",
            f"    (hmA : m ∈ curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)",
            f"    (hN : curve{tag}Model.toAffine.normM m = 1) :",
            f"    m = 1 ∨ m = ((unitEta0_{tag} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) ∨",
            f"      m = ((unitEta1_{tag} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) ∨",
            f"      m = (((unitEta0_{tag} * unitEta1_{tag} : curve{tag}Model.toAffine.Aˣ)) : curve{tag}Model.toAffine.M) := by",
            f"  have hA := card_selmerGroupA_empty_curve{tag}Model",
            f"  have : Finite (curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) := Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)",
            f"  let φ := curve{tag}Model.toAffine.normM.domRestrict (curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)",
            f"  let n : curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := ⟨_, curve{tag}Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩",
            "  have hn1 : φ n ≠ 1 := by",
            f"    change curve{tag}Model.toAffine.normM (QuotientGroup.mk (-1 : curve{tag}Model.toAffine.Aˣ)) ≠ 1",
            "    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]",
            "    rintro ⟨z, hz⟩; have hz' : z ^ 2 = -1 := by simpa using hz; nlinarith [sq_nonneg z]",
            f"  have hrange : 2 ≤ Nat.card (MonoidHom.range (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by",
            f"    have hfin : Finite (MonoidHom.range (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=",
            f"      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)",
            "    let s : Finset NormClass := {1, φ n}",
            "    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)",
            f"    have hsub : (s : Set NormClass) ⊆ (MonoidHom.range (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ : Set NormClass) := by",
            "      intro x hx; simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx",
            "      rcases hx with rfl | rfl; exact Subgroup.one_mem _; exact ⟨n, rfl⟩",
            "    have h := Set.ncard_le_ncard hsub (Set.finite_coe_iff.mp hfin)",
            "    rw [Set.ncard_coe_finset, hs] at h; rwa [← Nat.card_coe_set_eq] at h",
            f"  have hmul := Subgroup.card_ker_mul_card_range (G := curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ",
            "  rw [hA] at hmul",
            "  have hker : Nat.card φ.ker ≤ 4 := by nlinarith",
            f"  let e0 : φ.ker := ⟨⟨_, unitEta0_{tag}_mem_selmerGroupA⟩, by rw [MonoidHom.mem_ker]; exact normM_unitEta0_{tag}⟩",
            f"  let e1 : φ.ker := ⟨⟨_, unitEta1_{tag}_mem_selmerGroupA⟩, by rw [MonoidHom.mem_ker]; exact normM_unitEta1_{tag}⟩",
            "  let e01 : φ.ker := e0 * e1",
            f"  let toM : φ.ker → curve{tag}Model.toAffine.M := fun x ↦ ((x : curve{tag}Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve{tag}Model.toAffine.M)",
            f"  have h0 : e0 ≠ 1 := fun h ↦ Eta0_{tag}_ne_one (congrArg toM h)",
            f"  have h1 : e1 ≠ 1 := fun h ↦ Eta1_{tag}_ne_one (congrArg toM h)",
            f"  have h01 : e01 ≠ 1 := fun h ↦ Eta0Eta1_{tag}_ne_one (congrArg toM h)",
            f"  have h0_1 : e0 ≠ e1 := fun h ↦ Eta0Eta1_{tag}_ne_one (by",
            f"    have hm : toM e0 = toM e1 := congrArg toM h",
            f"    change toM e0 * toM e1 = 1; rw [hm]; exact M.mul_self _)",
            f"  have h0_01 : e0 ≠ e01 := fun h ↦ Eta1_{tag}_ne_one (by",
            f"    have hm : toM e0 = toM e0 * toM e1 := congrArg toM h",
            "    calc toM e1 = (toM e0 * toM e0) * toM e1 := by rw [M.mul_self, one_mul]",
            "      _ = toM e0 * (toM e0 * toM e1) := mul_assoc _ _ _",
            "      _ = toM e0 * toM e0 := by rw [← hm]",
            "      _ = 1 := M.mul_self _)",
            f"  have h1_01 : e1 ≠ e01 := fun h ↦ Eta0_{tag}_ne_one (by",
            f"    have hm : toM e1 = toM e0 * toM e1 := congrArg toM h",
            "    calc toM e0 = toM e0 * (toM e1 * toM e1) := by rw [M.mul_self, mul_one]",
            "      _ = (toM e0 * toM e1) * toM e1 := (mul_assoc _ _ _).symm",
            "      _ = toM e1 * toM e1 := by rw [← hm]",
            "      _ = 1 := M.mul_self _)",
            "  let k : φ.ker := ⟨⟨m, hmA⟩, by rw [MonoidHom.mem_ker]; exact hN⟩",
            f"  rcases eq_of_card_le_four_{tag} hker h0 h1 h01 h0_1 h0_01 h1_01 k with h | h | h | h",
            "  · exact Or.inl (congrArg toM h)",
            "  · exact Or.inr (Or.inl (congrArg toM h))",
            "  · exact Or.inr (Or.inr (Or.inl (congrArg toM h)))",
            "  · exact Or.inr (Or.inr (Or.inr (congrArg toM h)))",
            "",
        ])

    # selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) = ⊥
    eta_choices: List[Tuple[str, ...]] = [(), ("Eta0",)] if len(fus) == 1 else [(), ("Eta0",), ("Eta1",), ("Eta0", "Eta1")]
    if len(split2) == 1:
        pi_cosets: List[Tuple[str, ...]] = [()]
    elif len(split2) == 2:
        pi_cosets = [(), (pi_elems[0]["name"],)]
    else:
        pi_cosets = [(), ("Pi12",), ("Pi13",), ("Pi12", "Pi13")]

    lines.extend([
        "open scoped Classical in",
        f"theorem selmerGroup₂_curve{tag}Model_eq_bot :",
        f"    curve{tag}Model.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) = ⊥ := by",
        "  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_",
        f"  have hm' := (curve{tag}Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) (fun _ : Unit ↦ ℝ)).mp hm",
        f"  have hloc2 := hm'.2.1 placeTwo{tag}",
    ])
    if any(cl["kill"] == "real" for cl in classes):
        lines.append("  have hlocR := hm'.2.2 ()")

    def emit_kill_branch(indent: str, p_names: Tuple[str, ...], e_names: Tuple[str, ...]) -> None:
        all_n = e_names + p_names
        if not all_n:
            lines.append(f"{indent}exact h")
            return
        cl = class_by_names[all_n]
        u_prod = " * ".join(f"unit{gn}_{tag}" for gn in all_n)
        kill_term = emit_not_mem_loc_term(cl)
        hloc_var = "hlocR" if cl["kill"] == "real" else "hloc2"
        if not p_names:
            lines.append(f"{indent}exact absurd (h ▸ {hloc_var}) {kill_term}")
        else:
            p_prod = " * ".join(f"unit{pn}_{tag}" for pn in p_names)
            lines.append(f"{indent}have hm_eq : m = ((({u_prod} : curve{tag}Model.toAffine.Aˣ)) : curve{tag}Model.toAffine.M) := by")
            if not e_names:
                lines.append(f"{indent}  have hp : (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) * (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) = 1 := M.mul_self _")
                lines.append(f"{indent}  calc m = m * 1 := (mul_one m).symm")
                lines.append(f"{indent}    _ = m * ((({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) * (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M)) := by rw [hp]")
                lines.append(f"{indent}    _ = (m * (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M)) * (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) := (mul_assoc _ _ _).symm")
                lines.append(f"{indent}    _ = 1 * _ := by rw [h]")
                lines.append(f"{indent}    _ = _ := one_mul _")
            else:
                e_prod = " * ".join(f"unit{en}_{tag}" for en in e_names)
                lines.append(f"{indent}  have hp : (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) * (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) = 1 := M.mul_self _")
                lines.append(f"{indent}  calc m = m * 1 := (mul_one m).symm")
                lines.append(f"{indent}    _ = m * ((({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) * (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M)) := by rw [hp]")
                lines.append(f"{indent}    _ = (m * (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M)) * (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) := (mul_assoc _ _ _).symm")
                lines.append(f"{indent}    _ = (({e_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) * (({p_prod} : curve{tag}Model.toAffine.Aˣ) : curve{tag}Model.toAffine.M) := by rw [h]")
                lines.append(f"{indent}    _ = _ := by simp only [QuotientGroup.mk_mul, mul_assoc]")
            lines.append(f"{indent}exact absurd (hm_eq ▸ {hloc_var}) {kill_term}")

    if len(pi_cosets) == 1:
        lines.append(f"  have hmA := selmerGroup₂_curve{tag}Model_le_selmerGroupA_empty (fun _ : Unit ↦ ℝ) hm")
        rc_vars = " | ".join("h" for _ in eta_choices)
        lines.append(f"  rcases eq_one_or_eta_{tag} hmA hm'.1 with {rc_vars}")
        for e_names in eta_choices:
            lines.append("  ·")
            emit_kill_branch("    ", (), e_names)
    else:
        rc_pi = " | ".join(f"hmC{ci}" for ci in range(len(pi_cosets)))
        lines.append(f"  rcases mem_selmerGroupA_empty_or_mul_pi_{tag} (fun _ : Unit ↦ ℝ) hm with {rc_pi}")
        for ci, p_names in enumerate(pi_cosets):
            lines.append("  ·")
            if not p_names:
                hN_arg = "hm'.1"
            else:
                norm_rws = ", ".join(f"normM_unit{pn}_{tag}" for pn in p_names)
                lines.append(f"    have hNc : curve{tag}Model.toAffine.normM (m * ((({' * '.join(f'unit{pn}_{tag}' for pn in p_names)} : curve{tag}Model.toAffine.Aˣ)) : curve{tag}Model.toAffine.M)) = 1 := by")
                lines.append(f"      simp only [QuotientGroup.mk_mul, map_mul, hm'.1, {norm_rws}, one_mul]")
                hN_arg = "hNc"
            rc_vars = " | ".join("h" for _ in eta_choices)
            lines.append(f"    rcases eq_one_or_eta_{tag} hmC{ci} {hN_arg} with {rc_vars}")
            for e_names in eta_choices:
                lines.append("    ·")
                emit_kill_branch("      ", p_names, e_names)

    lines.extend([
        "",
        "open scoped Classical in",
        f"theorem range_μ_curve{tag}Model_eq_bot [inst : DecidableEq ℚ] :",
        f"    (μ (W := curve{tag}Model.toAffine)).range = ⊥ := by",
        "  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _",
        "  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_",
        f"  have hSel := curve{tag}Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) hm",
        f"  rw [selmerGroup₂_curve{tag}Model_eq_bot] at hSel",
        "  exact hSel",
        "",
        f"noncomputable def pointEquiv{tag} :",
        f"    curve{tag}Model.toAffine.Point ≃+ E{tag}Q.toAffine.Point := by",
        f"  rw [← variableChange{tag}_smul]",
        f"  exact Point.addEquivVariableChange E{tag}Q variableChange{tag}",
        "",
        f"theorem finrank_point_curve{tag}Model [inst : DecidableEq ℚ] :",
        f"    finrank ℤ curve{tag}Model.toAffine.Point = 0 := by",
        f"  have hfg : AddGroup.FG curve{tag}Model.toAffine.Point := fg_point_of_numberField (W := curve{tag}Model.toAffine)",
        "  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _",
        f"  have h := curve{tag}Model.toAffine.card_range_μ",
        f"  rw [@range_μ_curve{tag}Model_eq_bot fun a b ↦ Classical.propDecidable (a = b), Subgroup.card_bot] at h",
        "  have h3 := Nat.dvd_one.mp (Dvd.intro _ h.symm)",
        "  by_contra hr",
        "  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)",
        "  omega",
        "",
        f"theorem finrank_point_E{tag}Q : finrank ℤ E{tag}Q.toAffine.Point = 0 := by",
        f"  rw [← pointEquiv{tag}.toIntLinearEquiv.finrank_eq]",
        f"  exact finrank_point_curve{tag}Model",
        "",
        f"theorem card_ker_nsmul_two_curve{tag}Model [inst : DecidableEq ℚ] :",
        f"    Nat.card (nsmulAddMonoidHom (α := curve{tag}Model.toAffine.Point) 2).ker = 1 := by",
        f"  have hfg : AddGroup.FG curve{tag}Model.toAffine.Point := fg_point_of_numberField (W := curve{tag}Model.toAffine)",
        "  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _",
        f"  have h := curve{tag}Model.toAffine.card_range_μ",
        f"  rw [@range_μ_curve{tag}Model_eq_bot fun a b ↦ Classical.propDecidable (a = b), Subgroup.card_bot] at h",
        "  exact Nat.dvd_one.mp (Dvd.intro_left _ h.symm)",
        "",
        f"theorem sha_torsionBy_two_curve{tag}Model : AddSubgroup.torsionBy curve{tag}Model.sha 2 = ⊥ := by",
        "  let _ : Algebra (TauTrack.S51.ShaTwo.InfCompletion Rat.infinitePlace) ℝ :=",
        "    (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).toAlgebra",
        "  have : IsScalarTower ℚ (TauTrack.S51.ShaTwo.InfCompletion Rat.infinitePlace) ℝ :=",
        "    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)",
        "  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_",
        "  refine (TauTrack.S51.ShaTwo.card_selmerGroup₂_le_of_tower _ (isUnit_iff_ne_zero.2 (by norm_num))",
        "    (G := fun _ : Unit ↦ ℝ) (fun _ ↦ Rat.infinitePlace)).trans ?_",
        f"  rw [selmerGroup₂_curve{tag}Model_eq_bot, Subgroup.card_bot, finrank_point_curve{tag}Model,",
        f"    card_ker_nsmul_two_curve{tag}Model]",
        "  norm_num",
        "",
        f"/-- **`Ш({spec.label})[2] = 0`**. -/",
        f"theorem sha_torsionBy_two_E{tag}Q : AddSubgroup.torsionBy E{tag}Q.sha 2 = ⊥ :=",
        f"  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange{tag}",
        f"    variableChange{tag}_smul 2 sha_torsionBy_two_curve{tag}Model",
        "",
        f"end TauTrack.Level{N}",
        "",
    ])

    p_sha = out_dir / f"ShaTwo{tag}.lean"
    _write(p_sha, "\n".join(lines))
    return p_sha
