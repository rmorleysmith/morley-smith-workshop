"""Shared arithmetic, quaternion-theta, modular-form, CM-ideal, and DupBounds
routines for the T017 prime-level Strong BSD generator.

All computations run in exact integer/rational arithmetic via cypari2 + qalg,
strictly within a 4 GB memory cap.
"""

from __future__ import annotations

import math
import os
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import cypari2
from sympy import factorint, integer_nthroot

# Ensure qalg.py (extended to p ≡ 1 mod 8) is importable
_THIS_DIR = Path(__file__).resolve().parent
_QALG_DIR = _THIS_DIR.parent / "bocherer389"
if str(_QALG_DIR) not in sys.path:
    sys.path.insert(0, str(_QALG_DIR))

import qalg  # noqa: E402

pari = cypari2.Pari()
pari.default("realprecision", 50)

MOD_PRIME = 1000000009
SIEVE_MODS = [64, 63, 65, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]


@dataclass(frozen=True)
class CurveSpec:
    """Specification of a prime-conductor rank-0 elliptic curve target."""
    label: str
    N: int
    # Working integral minimal model (for NS curves this is nsCurve1 k!)
    work_ainvs: Tuple[int, int, int, int, int]
    # Target LMFDB/Cremona models (optimal and optional 2-isogenous partner)
    target1_name: str
    target1_ainvs: Tuple[int, int, int, int, int]
    target2_name: Optional[str]
    target2_ainvs: Optional[Tuple[int, int, int, int, int]]
    # Neumann-Setzer parameter k (None for trivial-torsion curves)
    ns_k: Optional[int]
    # VariableChange from nsCurve{1,2} k to target{1,2} (u=1, r, s, t) or None if rfl
    ns_vc: Optional[Tuple[int, int, int]]
    # Chart kind: "wt4_fricke" or "wt2_hecke2"
    chart_kind: str
    # CM field: "Kneg2" (D=-8, j0=8000) or "Kneg7" (D=-7, j0=-3375)
    cm_field: str
    # Split representation N = a^2 + 2 b^2 (Kneg2) or a^2 + a b + 2 b^2 (Kneg7)
    # and conductor-1 CM point parameter b_cm in tau1 = (-b_cm + sqrt(D)) / (2N)
    cm_pi: Tuple[int, int]
    cm_b: int


CURVES: Dict[str, CurveSpec] = {
    "89b1": CurveSpec(
        label="89b1",
        N=89,
        work_ainvs=(1, 1, 0, 4, 5),
        target1_name="curve89b1",
        target1_ainvs=(1, 1, 0, 4, 5),
        target2_name="curve89b2",
        target2_ainvs=(1, 1, 0, -1, 0),
        ns_k=1,
        ns_vc=None,
        chart_kind="wt4_fricke",
        cm_field="Kneg2",
        cm_pi=(-9, 2),
        cm_b=80,
    ),
    "113a1": CurveSpec(
        label="113a1",
        N=113,
        work_ainvs=(1, -2, 0, 4, -7),
        target1_name="curve113a1",
        target1_ainvs=(1, 1, 1, 3, -4),
        target2_name="curve113a2",
        target2_ainvs=(1, 1, 1, -2, -2),
        ns_k=-2,
        ns_vc=(1, 0, 0),
        chart_kind="wt4_fricke",
        cm_field="Kneg7",
        cm_pi=(3, -8),
        cm_b=85,
    ),
    "139a1": CurveSpec(
        label="139a1",
        N=139,
        work_ainvs=(1, 1, 0, -3, -4),
        target1_name="curve139a1",
        target1_ainvs=(1, 1, 0, -3, -4),
        target2_name=None,
        target2_ainvs=None,
        ns_k=None,
        ns_vc=None,
        chart_kind="wt2_hecke2",
        cm_field="Kneg2",
        cm_pi=(11, 3),
        cm_b=100,
    ),
    "179a1": CurveSpec(
        label="179a1",
        N=179,
        work_ainvs=(0, 0, 1, -1, -1),
        target1_name="curve179a1",
        target1_ainvs=(0, 0, 1, -1, -1),
        target2_name=None,
        target2_ainvs=None,
        ns_k=None,
        ns_vc=None,
        chart_kind="wt2_hecke2",
        cm_field="Kneg2",
        cm_pi=(9, 7),
        cm_b=156,
    ),
    "233a1": CurveSpec(
        label="233a1",
        N=233,
        work_ainvs=(1, 3, 0, 4, 13),
        target1_name="curve233a1",
        target1_ainvs=(1, 0, 1, 0, 11),
        target2_name="curve233a2",
        target2_ainvs=(1, 0, 1, -5, 3),
        ns_k=3,
        ns_vc=(-1, 0, 1),
        chart_kind="wt4_fricke",
        cm_field="Kneg2",
        cm_pi=(-15, 2),
        cm_b=218,
    ),
}


# ---------------------------------------------------------------------------
# Basic arithmetic, PARI matrices, and q-series helpers
# ---------------------------------------------------------------------------

def pari_mat(rows: Sequence[Sequence[int]]):
    """Build a PARI matrix from a row-major Python list of lists."""
    r = len(rows)
    c = len(rows[0])
    flat = []
    for row in rows:
        flat.extend(row)
    return pari.matrix(r, c, flat)


def matindexrank_modp(rows: Sequence[Sequence[int]], p: int = MOD_PRIME) -> Tuple[List[int], List[int]]:
    """Return 0-indexed (row_indices, col_indices) of a maximal independent submatrix mod p."""
    M = pari.Mod(pari_mat([[x % p for x in row] for row in rows]), p)
    ir = pari.matindexrank(M)
    r_idx = [int(k) - 1 for k in ir[0]]
    c_idx = [int(k) - 1 for k in ir[1]]
    return r_idx, c_idx


def solve_exact_lin(rows: Sequence[Sequence[int]], rhs: Sequence[int], p: int = MOD_PRIME) -> Optional[Tuple[int, List[int]]]:
    """Solve M * x = rhs over Q, returning (D, x_int) with D > 0, gcd(D, x_int) = 1, M * x_int = D * rhs.

    Uses mod-p matindexrank to select a square invertible submatrix, solves exactly via PARI matsolve,
    and verifies on ALL rows in exact Python integer arithmetic.
    """
    ncols = len(rows[0])
    r_idx, c_idx = matindexrank_modp(rows, p)
    if len(r_idx) == 0:
        return None
    # Restrict to independent rows and independent columns
    sub = pari_mat([[rows[r][c] for c in c_idx] for r in r_idx])
    b_sub = pari.Col([rhs[r] for r in r_idx])
    sol_sub = pari.matsolve(sub, b_sub)
    # Clear denominators
    den = 1
    for j in range(len(c_idx)):
        d = int(pari.denominator(sol_sub[j]))
        den = den * d // math.gcd(den, d)
    x_int = [0] * ncols
    for j, c in enumerate(c_idx):
        x_int[c] = int(sol_sub[j] * den)
    # Reduce by overall gcd
    g = den
    for v in x_int:
        g = math.gcd(g, abs(v))
    den //= g
    x_int = [v // g for v in x_int]
    # Verify on EVERY row!
    for r in range(len(rows)):
        lhs = sum(rows[r][c] * x_int[c] for c in range(ncols))
        if lhs != den * rhs[r]:
            return None
    return den, x_int


def sturm_bound(N: int, k: int) -> int:
    """Sturm bound floor(k * (N + 1) / 12) for M_k(Gamma0(N)) at prime N."""
    return (k * (N + 1)) // 12


def mul_ser(a: Sequence[int], b: Sequence[int], nmax: int) -> List[int]:
    out = [0] * (nmax + 1)
    la = min(len(a), nmax + 1)
    lb = min(len(b), nmax + 1)
    for i in range(la):
        ai = a[i]
        if ai == 0:
            continue
        lim = min(lb, nmax + 1 - i)
        for j in range(lim):
            out[i + j] += ai * b[j]
    return out


def pow_ser(a: Sequence[int], e: int, nmax: int) -> List[int]:
    res = [0] * (nmax + 1)
    res[0] = 1
    base = list(a[: nmax + 1]) + [0] * max(0, nmax + 1 - len(a))
    while e > 0:
        if e & 1:
            res = mul_ser(res, base, nmax)
        e >>= 1
        if e:
            base = mul_ser(base, base, nmax)
    return res


def scale_ser(a: Sequence[int], c: int) -> List[int]:
    return [c * x for x in a]


def add_ser(a: Sequence[int], b: Sequence[int]) -> List[int]:
    return [x + y for x, y in zip(a, b)]


def expand_ser(a: Sequence[int], N: int, nmax: int) -> List[int]:
    out = [0] * (nmax + 1)
    for k in range(0, nmax // N + 1):
        out[k * N] = a[k]
    return out


def theta_deriv_ser(a: Sequence[int]) -> List[int]:
    return [n * v for n, v in enumerate(a)]


def e4_series(nmax: int) -> List[int]:
    s = [0] * (nmax + 1)
    s[0] = 1
    for n in range(1, nmax + 1):
        t = 0
        for d in range(1, math.isqrt(n) + 1):
            if n % d == 0:
                t += d ** 3
                if d * d != n:
                    t += (n // d) ** 3
        s[n] = 240 * t
    return s


def e6_series(nmax: int) -> List[int]:
    s = [0] * (nmax + 1)
    s[0] = 1
    for n in range(1, nmax + 1):
        t = 0
        for d in range(1, math.isqrt(n) + 1):
            if n % d == 0:
                t += d ** 5
                if d * d != n:
                    t += (n // d) ** 5
        s[n] = -504 * t
    return s


def pent_series(nmax: int) -> List[int]:
    s = [0] * (nmax + 1)
    k = 0
    while True:
        found = False
        for m in ([0] if k == 0 else [k, -k]):
            idx = m * (3 * m - 1) // 2
            if idx <= nmax:
                s[idx] = -1 if (abs(m) % 2 == 1) else 1
                found = True
        if not found:
            break
        k += 1
    return s


def delta_series(nmax: int) -> List[int]:
    p24 = pow_ser(pent_series(nmax), 24, nmax)
    return [0] + p24[:nmax]


def eta_sym_series(N: int, nmax: int) -> List[int]:
    """q^{(N+1)/2} * pent(q)^12 * pent(q^N)^12."""
    p = pent_series(nmax)
    p12 = pow_ser(p, 12, nmax)
    pN12 = expand_ser(p12, N, nmax)
    prod = mul_ser(p12, pN12, nmax)
    v = (N + 1) // 2
    out = [0] * (nmax + 1)
    for i in range(nmax + 1 - v):
        out[i + v] = prod[i]
    return out


def hecke_prod_two_series(f: Sequence[int], nmax: int) -> List[int]:
    """heckeProdTwoZ(f) = f(q^2) * (f_even(q)^2 - q * f_odd(q)^2). Needs len(f) >= 2*nmax + 2."""
    assert len(f) >= 2 * nmax + 2
    f_q2 = expand_ser(f, 2, nmax)
    f_ev = [f[2 * n] for n in range(nmax + 1)]
    f_od = [f[2 * n + 1] for n in range(nmax + 1)]
    ev2 = mul_ser(f_ev, f_ev, nmax)
    od2 = mul_ser(f_od, f_od, nmax)
    q_od2 = [0] + od2[:nmax]
    diff = [ev2[i] - q_od2[i] for i in range(nmax + 1)]
    return mul_ser(f_q2, diff, nmax)


# ---------------------------------------------------------------------------
# Elliptic curve invariants & x(q) series
# ---------------------------------------------------------------------------

def binv(ainvs: Sequence[int]) -> Tuple[int, int, int, int]:
    a1, a2, a3, a4, a6 = ainvs
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return b2, b4, b6, b8


def curve_invariants(ainvs: Sequence[int]) -> Dict[str, int]:
    b2, b4, b6, b8 = binv(ainvs)
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    disc = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    return {"b2": b2, "b4": b4, "b6": b6, "b8": b8, "c4": c4, "c6": c6, "disc": disc}


def ell_ap_list(ainvs: Sequence[int], nmax: int) -> List[int]:
    """Return [0, a_1, a_2, ..., a_{nmax}] (0-indexed with a_0 = 0)."""
    E = pari.ellinit(list(ainvs))
    return [0] + [int(x) for x in pari.ellan(E, nmax)]


def x_series(ainvs: Sequence[int], an: Sequence[int], nmax: int) -> List[int]:
    """Compute integral Laurent series x(q) = sum_{k=0}^{nmax+2} X[k] q^{k-2} (X[0] = 1).

    an is 0-indexed: an[1] = 1, an[n] = a_n(E).
    """
    b2, b4, b6, _ = binv(ainvs)
    X = [Fraction(0)] * (nmax + 3)
    X[0] = Fraction(1)
    F2 = [0] * (nmax + 4)
    for i in range(1, nmax + 4):
        ai = an[i]
        if ai == 0:
            continue
        for j in range(1, nmax + 5 - i):
            F2[i + j - 2] += ai * an[j]
    X2 = [Fraction(0)] * (nmax + 3)
    X2[0] = Fraction(1)
    X3 = [Fraction(0)] * (nmax + 3)
    X3[0] = Fraction(1)
    P = [Fraction(0)] * (nmax + 3)
    P[0] = Fraction(4)
    for k in range(1, nmax + 3):
        lhs_rem = sum((i - 2) * (k - i - 2) * X[i] * X[k - i] for i in range(1, k))
        rem_x2 = sum(X[i] * X[k - i] for i in range(1, k))
        rem_x3 = rem_x2 + sum(X[i] * X2[k - i] for i in range(1, k))
        rem_P = (
            4 * rem_x3
            + (b2 * X2[k - 2] if k >= 2 else 0)
            + (2 * b4 * X[k - 4] if k >= 4 else 0)
            + (b6 if k == 6 else 0)
        )
        rhs_rem = rem_P + sum(F2[j] * P[k - j] for j in range(1, k + 1))
        xk = (lhs_rem - rhs_rem) / (4 * (k + 1))
        X[k] = xk
        X2[k] = 2 * xk + rem_x2
        X3[k] = 3 * xk + rem_x3
        P[k] = 12 * xk + rem_P
    assert all(v.denominator == 1 for v in X), "Non-integral x(q) coefficient!"
    return [int(v) for v in X]


def split_node_mod_N(ainvs: Sequence[int], N: int) -> Tuple[int, int, int, int]:
    """Find the split multiplicative node (x0, y0) and slopes (m1, m2) mod N."""
    a1, a2, a3, a4, a6 = ainvs
    # Singular point satisfies 2y + a1 x + a3 = 0 and 3x^2 + 2 a2 x + a4 - a1 y = 0 (mod N)
    x0 = y0 = None
    for x in range(N):
        y = (-(a1 * x + a3) * pow(2, -1, N)) % N
        eq = (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % N
        dx = (3 * x * x + 2 * a2 * x + a4 - a1 * y) % N
        if eq == 0 and dx == 0:
            x0, y0 = x, y
            break
    assert x0 is not None, f"No node found mod {N}"
    # Quadratic part at (x0 + X, y0 + Y): Y^2 + a1 X Y - (3 x0 + a2) X^2 = 0
    # So (Y - m1 X)(Y - m2 X) = Y^2 - (m1 + m2) X Y + m1 m2 X^2 => m1 + m2 = -a1, m1 m2 = -(3 x0 + a2)
    c2 = (3 * x0 + a2) % N
    slopes = [m for m in range(N) if (m * m + a1 * m - c2) % N == 0]
    assert len(slopes) == 2, f"Expected 2 distinct slopes mod {N}, got {slopes}"
    m1, m2 = slopes
    # Verify algebraic identity mod N
    for x in (0, 1, 2, x0):
        for y in (0, 1, 2, y0):
            lhs = (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % N
            rhs = (((y - y0) - m1 * (x - x0)) * ((y - y0) - m2 * (x - x0)) - (x - x0) ** 3) % N
            assert lhs == rhs
    return x0, y0, m1, m2


# ---------------------------------------------------------------------------
# Quaternion lattice basis, Brandt eigenvector, Fricke duals, and Cholesky
# ---------------------------------------------------------------------------

def ldl_witness(G: List[List[int]]) -> Tuple[List[Fraction], List[Fraction]]:
    """Compute exact rational LDL^T decomposition G = U^T diag(d0, d1, d2, d3) U
    for 4x4 positive-definite symmetric G, returning ([d0,d1,d2,d3], [u01,u02,u03,u12,u13,u23]).
    Matches TauTrack.Siegel.pos_of_squares directly.
    """
    M = [[Fraction(G[i][j]) for j in range(4)] for i in range(4)]
    ds: List[Fraction] = []
    U = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    for k in range(4):
        d = M[k][k]
        assert d > 0
        ds.append(d)
        for j in range(k + 1, 4):
            U[k][j] = M[k][j] / d
        for i in range(k + 1, 4):
            for j in range(k + 1, 4):
                M[i][j] -= d * U[k][i] * U[k][j]
    # Verify exact equality G = U^T diag(ds) U
    for i in range(4):
        for j in range(4):
            val = sum(ds[k] * U[k][i] * U[k][j] for k in range(4))
            assert val == G[i][j]
    us = [U[0][1], U[0][2], U[0][3], U[1][2], U[1][3], U[2][3]]
    return ds, us


def permute_gram(G: List[List[int]], perm: Sequence[int]) -> List[List[int]]:
    return [[G[perm[i]][perm[j]] for j in range(4)] for i in range(4)]


def compute_fricke_L_cert(data: Dict, target_hi: float) -> Dict:
    """Compute exact rational parameters (qlo, qhi, s_lo, s_hi, x_lo, x_hi, M, err_tail, L_lo, L_hi)
    for PrimeLevelBridge.L_re_bounds_of_fricke_table, with 0 < L_lo and L_hi < target_hi.
    """
    N = data["N"]
    an = data["an"]
    sum_abs_c = sum(abs(c) for _, c in data["nf_terms"])
    C_abs = Fraction(sum_abs_c, data["nf_den"])
    sN = math.sqrt(N)
    # Rational bounds s_lo < sqrt(N) < s_hi
    s_lo = Fraction(math.floor(sN * 1000), 1000)
    s_hi = Fraction(math.ceil(sN * 1000), 1000)
    assert s_lo * s_lo < N < s_hi * s_hi
    # Pi bounds from Mathlib Real.pi_gt_d4 (3.1415 < pi) and Real.pi_lt_d4 (pi < 3.1416)
    pi_lo = Fraction(31415, 10000)
    pi_hi = Fraction(31416, 10000)
    # x = 2 * pi / sqrt(N) in [x_lo, x_hi]
    x_lo = 2 * pi_lo / s_hi
    x_hi = 2 * pi_hi / s_lo
    assert 0 < x_lo < x_hi <= 1
    # Upper bound on exp(x_hi) via Real.exp_bound' (n = 5):
    # exp(x) <= sum_{k=0}^4 x^k/k! + x^5 * (6 / (120 * 5))
    exp_xhi_ub = sum((x_hi ** k) / math.factorial(k) for k in range(5)) + (x_hi ** 5) * Fraction(6, 600)
    # Lower bound on exp(x_lo) via Real.sum_le_exp_of_nonneg (n = 5):
    exp_xlo_lb = sum((x_lo ** k) / math.factorial(k) for k in range(5))
    # Choose simple rationals qlo <= 1/exp_xhi_ub and qhi >= 1/exp_xlo_lb
    for den in (50, 100, 200, 500):
        qlo = Fraction(math.floor(float(1 / exp_xhi_ub) * den), den)
        qhi = Fraction(math.ceil(float(1 / exp_xlo_lb) * den), den)
        if qlo <= 0 or qlo * exp_xhi_ub > 1 or qhi * exp_xlo_lb < 1 or Fraction(6, 5) * qhi >= 1:
            continue
        r = Fraction(6, 5) * qhi
        M = 20
        while M < data["M_nf"]:
            tail_exact = C_abs * 1200000 * (r ** M) / (1 - r)
            if float(tail_exact) < 0.02:
                break
            M += 5
        if M >= data["M_nf"]:
            continue
        err_tail = Fraction(math.ceil(float(tail_exact) * 1000), 1000)
        assert tail_exact <= err_tail
        sLo = sum((Fraction(an[m], m) * (qlo ** m if an[m] >= 0 else qhi ** m)) for m in range(1, M))
        sHi = sum((Fraction(an[m], m) * (qhi ** m if an[m] >= 0 else qlo ** m)) for m in range(1, M))
        L_lo = 2 * (sLo - err_tail)
        L_hi = 2 * (sHi + err_tail)
        if L_lo > Fraction(1, 10) and float(L_hi) < target_hi:
            # Round L_hi_rat up slightly to simple fraction for clean comparison
            L_hi_rat = Fraction(math.ceil(float(L_hi) * 100), 100)
            if L_hi <= L_hi_rat and float(L_hi_rat) < target_hi:
                return {
                    "C_abs": C_abs,
                    "s_lo": s_lo,
                    "s_hi": s_hi,
                    "x_lo": x_lo,
                    "x_hi": x_hi,
                    "qlo": qlo,
                    "qhi": qhi,
                    "M": M,
                    "err_tail": err_tail,
                    "L_lo": L_lo,
                    "L_hi": L_hi,
                    "L_hi_rat": L_hi_rat,
                }
    raise AssertionError(f"Could not find Fricke L-value certificate for N={N}")


def compute_real_period_cert(work_ainvs: Tuple[int, int, int, int, int], B_req: Fraction) -> Dict:
    """Compute exact rational parameters (a1, a2, s, M1, M2, B) for
    PrimeLevelBridge.minimalRealPeriod_ge_of_two_bounds proving B <= minimalRealPeriod with B > B_req.
    """
    inv = curve_invariants(work_ainvs)
    g2 = Fraction(inv["c4"], 12)
    g3 = Fraction(inv["c6"], 216)
    # Find the unique real root e of 4 X^3 - g2 X - g3 = 0 (since disc < 0)
    roots = [r for r in pari.polroots(pari(f"4*x^3 - ({g2})*x - ({g3})")) if abs(float(r.imag())) < 1e-10]
    assert len(roots) == 1
    e_f = float(roots[0].real())
    # Check if e is rational (2-torsion curve: 4 X^3 - g2 X - g3 has a rational root X0 = x0 + b2/12)
    b2 = inv["b2"]
    e_rat = None
    # Check integer/half/twelfth roots near e_f
    for den in (1, 2, 3, 4, 6, 12):
        num = round(e_f * den)
        cand = Fraction(num, den)
        if 4 * cand ** 3 - g2 * cand - g3 == 0:
            e_rat = cand
            break

    def C_val(x: Fraction) -> Fraction:
        return 4 * x ** 3 - g2 * x - g3

    # Helper to check C(X) <= M1 * (X - a1) on (a1, a2) (if a1 < a2) and C(X) <= M2 * (X - s)^3 on (a2, inf)
    def verify_bounds(a1: Fraction, a2: Fraction, s: Fraction, M1: Fraction, M2: Fraction) -> Optional[Dict]:
        if not (a1 <= a2 and s < a2 and M1 > 0 and M2 > 0):
            return None
        # Check C(X) > 0 for all X > a1: write X = a1 + t (t > 0):
        # C(a1 + t) = 4 t^3 + 12 a1 t^2 + (12 a1^2 - g2) t + C(a1)
        # Need C(a1) >= 0, and quadratic 4 t^2 + 12 a1 t + (12 a1^2 - g2) >= 0 on t >= 0 (or positive!)
        p3 = Fraction(4)
        p2 = 12 * a1
        p1 = 12 * a1 * a1 - g2
        p0 = C_val(a1)
        if p0 < 0:
            return None
        # If p2 >= 0 and p1 >= 0, obviously > 0 for t > 0; else check discriminant of 4 t^2 + p2 t + p1 < 0!
        if not ((p2 >= 0 and p1 >= 0) or (p2 * p2 - 16 * p1 < 0)):
            return None
        # Check M1 * (X - a1) - C(X) >= 0 on [a1, a2] if a1 < a2:
        # Since C(a1) = 0 when a1 = e_rat, M1*(X - a1) - C(X) = (X - a1) * (M1 - 4(X-a1)^2 - 12 a1 (X-a1) - (12 a1^2 - g2))
        # On t = X - a1 in [0, a2 - a1], Q(t) = M1 - (4 t^2 + 12 a1 t + (12 a1^2 - g2)) is concave!
        # So Q(t) >= 0 on [0, d] iff Q(0) >= 0 AND Q(d) >= 0 (actually convex -Q: max at endpoints or wait:
        # 4 t^2 + 12 a1 t + (12 a1^2 - g2) is CONVEX in t, so its MAX on [0, d] is at t = 0 or t = d!!).
        if a1 < a2:
            if p0 != 0:
                return None  # only use two-interval when a1 = exact rational root e_rat
            d = a2 - a1
            val0 = p1
            vald = 4 * d * d + 12 * a1 * d + p1
            if M1 < max(val0, vald):
                return None
        # Check M2 * (X - s)^3 - C(X) >= 0 on X >= a2:
        # Substitute u = X - a2 >= 0, let delta = a2 - s > 0, so X - s = u + delta:
        # Expand M2*(u + delta)^3 - (4*(u + a2)^3 - g2*(u + a2) - g3) = c3 u^3 + c2 u^2 + c1 u + c0
        delta = a2 - s
        c3 = M2 - 4
        c2 = 3 * M2 * delta - 12 * a2
        c1 = 3 * M2 * delta * delta - (12 * a2 * a2 - g2)
        c0 = M2 * (delta ** 3) - C_val(a2)
        if not (c3 >= 0 and c2 >= 0 and c1 >= 0 and c0 >= 0):
            return None
        # Compute numeric lower bound B_val = 4*sqrt(a2-a1)/sqrt(M1) + 4/sqrt(M2*(a2-s))
        val = (4 * math.sqrt(float(a2 - a1) / float(M1)) if a1 < a2 else 0.0) + 4 / math.sqrt(float(M2 * delta))
        if val <= float(B_req) + 0.05:
            return None
        # Pick simple rational B1, B2 with B1^2 <= 16*(a2-a1)/M1 and B2^2 <= 16/(M2*(a2-s)) and B1 + B2 > B_req
        if a1 < a2:
            t1_sq = 16 * (a2 - a1) / M1
            B1 = Fraction(math.floor(math.sqrt(float(t1_sq)) * 100), 100)
            assert B1 * B1 <= t1_sq
        else:
            B1 = Fraction(0)
        t2_sq = Fraction(16) / (M2 * delta)
        B2 = Fraction(math.floor(math.sqrt(float(t2_sq)) * 100), 100)
        assert B2 * B2 <= t2_sq
        if B1 + B2 <= B_req:
            return None
        return {
            "g2": g2,
            "g3": g3,
            "e_rat": e_rat,
            "a1": a1,
            "a2": a2,
            "s": s,
            "M1": M1,
            "M2": M2,
            "B1": B1,
            "B2": B2,
            "B": B1 + B2,
            "p_coeffs": (p3, p2, p1, p0),
            "c_coeffs": (c3, c2, c1, c0),
        }

    # Try single-tail first (a1 = a2 > e_f, s = 0 or s <= a2 - 1/2), then two-interval if e_rat is known!
    best = None
    # Single-tail candidates
    for s_cand in [Fraction(0), Fraction(math.floor(e_f)), Fraction(math.floor(e_f * 2), 2), Fraction(math.floor(e_f) - 1)]:
        for num in range(math.floor(e_f * 4) + 1, math.floor(e_f * 4) + 20):
            a2 = Fraction(num, 4)
            if a2 <= s_cand or float(a2) <= e_f + 1e-6:
                continue
            delta = a2 - s_cand
            # Smallest M2 making c3, c2, c1, c0 >= 0
            m_req = max(
                Fraction(4),
                12 * a2 / (3 * delta),
                (12 * a2 * a2 - g2) / (3 * delta * delta),
                C_val(a2) / (delta ** 3),
            )
            if m_req <= 0:
                continue
            M2 = Fraction(math.ceil(float(m_req) * 4), 4)
            if M2 < m_req:
                M2 += Fraction(1, 4)
            res = verify_bounds(a2, a2, s_cand, Fraction(1), M2)
            if res is not None and (best is None or res["B"] > best["B"]):
                best = res
    if best is not None:
        return best

    # Two-interval candidates with a1 = e_rat
    assert e_rat is not None, f"Single-tail period bound insufficient and no rational root for {work_ainvs}"
    for s_cand in [e_rat, e_rat - Fraction(1, 2), Fraction(0), Fraction(math.floor(e_f))]:
        for step in range(1, 24):
            a2 = e_rat + Fraction(step, 4)
            if a2 <= s_cand:
                continue
            d = a2 - e_rat
            p1 = 12 * e_rat * e_rat - g2
            m1_req = max(p1, 4 * d * d + 12 * e_rat * d + p1)
            M1 = Fraction(math.ceil(float(m1_req)))
            if M1 < m1_req:
                M1 += 1
            delta = a2 - s_cand
            m2_req = max(
                Fraction(4),
                12 * a2 / (3 * delta),
                (12 * a2 * a2 - g2) / (3 * delta * delta),
                C_val(a2) / (delta ** 3),
            )
            M2 = Fraction(math.ceil(float(m2_req) * 4), 4)
            if M2 < m2_req:
                M2 += Fraction(1, 4)
            res = verify_bounds(e_rat, a2, s_cand, M1, M2)
            if res is not None and (best is None or res["B"] > best["B"]):
                best = res
    assert best is not None, f"Could not find real period lower bound > {B_req} for {work_ainvs}"
    return best


def cholesky_witness(G: List[List[int]]) -> Tuple[int, List[int], List[List[int]]]:
    """Return (D, weights, U) for 4x4 positive-definite symmetric G such that:
      D * x^T G x = sum_i weights[i] * (sum_j U[i][j] x_j)^2
    with D > 0, weights[i] > 0, U upper triangular with U[i][i] > 0.
    """
    M = [[Fraction(G[i][j]) for j in range(4)] for i in range(4)]
    pivots = []
    rows_u = []
    for k in range(4):
        d = M[k][k]
        assert d > 0
        pivots.append(d)
        row = [Fraction(0)] * 4
        for j in range(k, 4):
            row[j] = M[k][j] / d
        rows_u.append(row)
        for i in range(k + 1, 4):
            for j in range(k + 1, 4):
                M[i][j] -= d * row[i] * row[j]
    # Clear denominators per row
    int_rows = []
    rat_w = []
    for k in range(4):
        den = 1
        for v in rows_u[k]:
            den = den * v.denominator // math.gcd(den, v.denominator)
        int_rows.append([int(v * den) for v in rows_u[k]])
        rat_w.append(pivots[k] / (den * den))
    D = 1
    for w in rat_w:
        D = D * w.denominator // math.gcd(D, w.denominator)
    weights = [int(w * D) for w in rat_w]
    # Verify exact matrix equality D * G = U^T diag(weights) U
    for i in range(4):
        for j in range(4):
            val = sum(weights[k] * int_rows[k][i] * int_rows[k][j] for k in range(4))
            assert val == D * G[i][j]
    return D, weights, int_rows


def lower_cholesky(G: List[List[int]]) -> Dict[str, int]:
    """Compute exact lower-triangular integer Cholesky decomposition of `G`:
      D * q(a,b,c,d) = w0*a^2 + w1*(v10*a + v11*b)^2
                     + w2*(v20*a + v21*b + v22*c)^2
                     + w3*(v30*a + v31*b + v32*c + v33*d)^2
    with D, w0, w1, w2, w3, v11, v22, v33 > 0 (for TauTrack.HeegnerDenom.FastThetaPure.Chol4).
    """
    G_rev = [[G[3 - i][3 - j] for j in range(4)] for i in range(4)]
    D, ws, U = cholesky_witness(G_rev)
    w0 = ws[3] * U[3][3] * U[3][3]
    w1, v10, v11 = ws[2], U[2][3], U[2][2]
    w2, v20, v21, v22 = ws[1], U[1][3], U[1][2], U[1][1]
    w3, v30, v31, v32, v33 = ws[0], U[0][3], U[0][2], U[0][1], U[0][0]
    assert D > 0 and w0 > 0 and w1 > 0 and w2 > 0 and w3 > 0 and v11 > 0 and v22 > 0 and v33 > 0
    for a, b, c, d in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 2, -3, 4), (-2, 3, -1, 5)]:
        vec = [a, b, c, d]
        q = sum(G[i][j] * vec[i] * vec[j] for i in range(4) for j in range(4))
        rhs = (
            w0 * a * a
            + w1 * (v10 * a + v11 * b) ** 2
            + w2 * (v20 * a + v21 * b + v22 * c) ** 2
            + w3 * (v30 * a + v31 * b + v32 * c + v33 * d) ** 2
        )
        assert D * q == rhs
    return {
        "D": D, "w0": w0, "w1": w1, "w2": w2, "w3": w3,
        "v10": v10, "v11": v11,
        "v20": v20, "v21": v21, "v22": v22,
        "v30": v30, "v31": v31, "v32": v32, "v33": v33,
    }


def gram_to_adj(G: List[List[int]], N: int) -> List[List[int]]:
    """Compute A = N * G^{-1} as an exact integer 4x4 matrix."""
    Gp = pari_mat(G)
    Ap = N * Gp ** (-1)
    A = [[int(Ap[j][i]) for j in range(4)] for i in range(4)]
    # Verify G * A = N * I
    for i in range(4):
        for j in range(4):
            s = sum(G[i][k] * A[k][j] for k in range(4))
            assert s == (N if i == j else 0)
    return A


def gram_isometry(G_src: List[List[int]], G_dst: List[List[int]]) -> Optional[List[List[int]]]:
    """Return unimodular P (4x4 int) with P^T G_dst P = G_src, or None."""
    Ps = pari.qfisom(pari_mat(G_src), pari_mat(G_dst))
    if Ps == 0:
        return None
    P = [[int(Ps[j][i]) for j in range(4)] for i in range(4)]
    # Verify P^T G_dst P = G_src and det(P) = +-1
    for i in range(4):
        for j in range(4):
            val = sum(P[a][i] * G_dst[a][b] * P[b][j] for a in range(4) for b in range(4))
            assert val == G_src[i][j]
    assert abs(int(pari.matdet(Ps))) == 1
    return P


def box_bounds(A: List[List[int]], N: int, M: int) -> Tuple[int, int, int, int]:
    """Smallest (b0, b1, b2, b3) such that 2 * M * A[i][i] < N * (b_i + 1)^2."""
    bs = []
    for i in range(4):
        aii = A[i][i]
        assert aii >= 0
        # Need (b + 1)^2 > (2 * M * aii) / N, i.e., N * (b + 1)^2 > 2 * M * aii
        b = math.isqrt((2 * M * aii) // N)
        while N * (b + 1) * (b + 1) <= 2 * M * aii:
            b += 1
        bs.append(b)
    return tuple(bs)  # type: ignore


def build_level_data(spec: CurveSpec, verbose: bool = False) -> Dict:
    """Compute quaternion basis, sparse newform combination, Fricke duals, and shell bounds."""
    N = spec.N
    an_check = ell_ap_list(spec.work_ainvs, 40)
    S_nf = sturm_bound(N, 2) + 1  # S > floor(2(N+1)/12)
    M_nf_min = (S_nf - 1) ** 2
    wt_fg = 4 if spec.chart_kind == "wt4_fricke" else 2
    M_x0 = sturm_bound(N, 4 * wt_fg + 4)  # 20 for wt4, 12 for wt2
    M_bez = sturm_bound(N, 12)
    M_cm = sturm_bound(N, 14)
    # For wt2 Hecke2 we need F up to 2*M_bez + 1 for heckeProdTwoZ!
    M_sturm = max(M_x0, M_cm, (2 * M_bez + 1) if wt_fg == 2 else M_bez)
    M_nf = max(M_nf_min, M_sturm)
    if verbose:
        print(f"[{spec.label}] N={N}, S_nf={S_nf}, M_nf={M_nf}, M_x0={M_x0}, M_bez={M_bez}, M_cm={M_cm}, M_sturm={M_sturm}")

    lvl = qalg.Level(N)
    h = lvl.h

    # Find Brandt eigenvector matching a_p(E)
    # Simultaneous eigenspace of T_p for small primes p != N
    T_rows = []
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        if p == N:
            continue
        Bp = lvl.brandt(p)
        ap = an_check[p]
        for r in range(h):
            T_rows.append([Bp[r][c] - (ap if r == c else 0) for c in range(h)])
    Mp = pari.Mod(pari_mat(T_rows), MOD_PRIME)
    ind_r = [int(k) - 1 for k in pari.matindexrank(Mp)[0]]
    ker = pari.matkerint(pari_mat([T_rows[r] for r in ind_r]))
    assert int(pari.matsize(ker)[1]) == 1, f"Expected 1D Brandt eigenspace for {spec.label}, got {pari.matsize(ker)[1]}"
    eig = [int(ker[0][r]) for r in range(h)]
    # Wait: Brandt matrix B_p satisfies (B_p)_{i,j} = (1/w_j) * theta_{i,j}[p],
    # so for a column eigenvector v of B_p (B_p v = a_p v),
    # for ANY row i: sum_j (v_j / w_j) * theta_{i,j}(q) = (v_i / w_i) * ... is a multiple of f_N!
    # Pick row i maximizing sparsity and minimizing denominator of (v_j / w_j) and having q^1 coeff != 0!
    best_nf = None
    for row_i in range(h):
        # Compute c_j = v_j / w_j as Fractions; merge unimodularly isometric Gram matrices!
        raw = [Fraction(eig[j], lvl.w[j]) for j in range(h)]
        # Group by theta series up to 30, verified by exact gram_isometry!
        merged_j: List[int] = []
        merged_G: List[List[List[int]]] = []
        merged_th: List[List[int]] = []
        merged_w: List[Fraction] = []
        for j in range(h):
            if raw[j] == 0:
                continue
            th = lvl.theta_counts(row_i, j, 30)
            Gj = [[int(x) for x in row] for row in lvl.gram(row_i, j)]
            placed = False
            for gi in range(len(merged_j)):
                if merged_th[gi] == th and gram_isometry(Gj, merged_G[gi]) is not None:
                    merged_w[gi] += raw[j]
                    placed = True
                    break
            if not placed:
                merged_j.append(j)
                merged_G.append(Gj)
                merged_th.append(th)
                merged_w.append(raw[j])
        # Drop cancelled entries
        nz_groups = [(merged_j[gi], merged_th[gi], merged_w[gi]) for gi in range(len(merged_j)) if merged_w[gi] != 0]
        if not nz_groups:
            continue
        q1 = sum(w * th[1] for _, th, w in nz_groups)
        if q1 == 0:
            continue
        scaled = [(j, th, w / q1) for j, th, w in nz_groups]
        if sum(w for _, _, w in scaled) != 0:
            continue
        den = 1
        for _, _, r in scaled:
            den = den * r.denominator // math.gcd(den, r.denominator)
        int_c = [0] * h
        for j, _, r in scaled:
            int_c[j] = int(r * den)
        nz = len(scaled)
        l1 = sum(abs(int_c[j]) for j, _, _ in scaled)
        ok = True
        for m in range(1, 31):
            val = sum(int_c[j] * th[m] for j, th, _ in scaled)
            if val != den * an_check[m]:
                ok = False
                break
        if not ok:
            continue
        score = (0 if den <= 2 else den, nz, l1)
        if best_nf is None or score < best_nf[0]:
            best_nf = (score, row_i, den, int_c)

    assert best_nf is not None, f"Could not express f_N as Brandt row combination for {spec.label}"
    _, nf_row, nf_den, nf_coeffs = best_nf
    if verbose:
        nz_list = [(j, c) for j, c in enumerate(nf_coeffs) if c != 0]
        print(f"  f_N = (1/{nf_den}) * sum(row={nf_row}): {len(nz_list)} lattices {nz_list}")

    # Collect all distinct (up to isometry) candidate pairs (i, j) with their theta series up to M_search
    M_search = min(max(M_sturm, 80), 120)
    # Always put the newform lattices FIRST so they are included in the M2 basis!
    nf_pairs = [(nf_row, j) for j, c in enumerate(nf_coeffs) if c != 0]
    all_pairs = list(nf_pairs)
    seen_pairs = set(nf_pairs)
    for i in range(h):
        for j in range(i, h):
            if (i, j) not in seen_pairs and (j, i) not in seen_pairs:
                all_pairs.append((i, j))
                seen_pairs.add((i, j))

    # Build M2 basis (keeping ALL nf_pairs + independent pairs up to dim M2)
    cand_thetas = [lvl.theta_counts(i, j, M_search) for (i, j) in all_pairs]
    # First check rank of all candidates
    all_r, _ = matindexrank_modp(cand_thetas)
    dim_M2 = len(all_r)
    # Greedily keep ALL nf_pairs first, then extend to full rank dim_M2 using matindexrank
    # Actually matindexrank_modp scans rows in order (or pivoted); to guarantee ALL nf_pairs are kept,
    # include all nf_pairs + any additional rows needed for rank dim_M2.
    chosen_pairs = list(nf_pairs)
    chosen_thetas = [lvl.theta_counts(i, j, M_search) for (i, j) in chosen_pairs]
    cur_rk = len(matindexrank_modp(chosen_thetas)[0])
    # Add candidates one batch at a time using matindexrank on [chosen; rest]
    # Even simpler: run matindexrank on all_pairs; union with nf_pairs!
    chosen_set = set(chosen_pairs)
    for idx in all_r:
        pr = all_pairs[idx]
        if pr not in chosen_set:
            chosen_pairs.append(pr)
            chosen_set.add(pr)

    # Now close chosen_pairs under Fricke dual A = N * G^{-1} (up to unimodular isometry!)
    basis_grams = []
    basis_adjs = []
    for (i, j) in chosen_pairs:
        G = [[int(x) for x in row] for row in lvl.gram(i, j)]
        basis_grams.append(G)
        basis_adjs.append(gram_to_adj(G, N))

    # Check if every A_k is isometric to some G_m in basis_grams; if not, append A_k itself!
    k_idx = 0
    while k_idx < len(basis_grams):
        A = basis_adjs[k_idx]
        found = False
        for m_idx, G_m in enumerate(basis_grams):
            if gram_isometry(A, G_m) is not None:
                found = True
                break
        if not found:
            # Append dual lattice (A, G) directly!
            basis_grams.append(A)
            basis_adjs.append(basis_grams[k_idx])
            chosen_pairs.append((-1, k_idx))  # mark as explicit dual of k_idx
        k_idx += 1

    # Dual-LLL-reduce (when strictly smaller box) and sort coordinates so A[0][0] >= A[1][1] >= A[2][2] >= A[3][3]
    for k in range(len(basis_grams)):
        Gk = basis_grams[k]
        Ak = basis_adjs[k]
        if M_nf > 450:
            Ap = pari_mat(Ak)
            U = pari.qflllgram(Ap)
            A_red = U.mattranspose() * Ap * U
            Uinv = U ** (-1)
            G_red = Uinv * pari_mat(Gk) * Uinv.mattranspose()
            G2 = [[int(G_red[j][i]) for j in range(4)] for i in range(4)]
            A2 = [[int(A_red[j][i]) for j in range(4)] for i in range(4)]
            b_old = box_bounds(Ak, N, M_nf)
            b_new = box_bounds(A2, N, M_nf)
            v_old = (2 * b_old[0] + 1) * (2 * b_old[1] + 1) * (2 * b_old[2] + 1) * (2 * b_old[3] + 1)
            v_new = (2 * b_new[0] + 1) * (2 * b_new[1] + 1) * (2 * b_new[2] + 1) * (2 * b_new[3] + 1)
            if v_new < v_old:
                Gk, Ak = G2, A2
        perm = sorted(range(4), key=lambda i: Ak[i][i], reverse=True)
        basis_grams[k] = permute_gram(Gk, perm)
        basis_adjs[k] = permute_gram(Ak, perm)

    # Compute exact dual_idx and unimodular isometry P_k (P_k^T G_{dual[k]} P_k = A_k) for every k!
    nlat = len(basis_grams)
    dual_map = []
    for k in range(nlat):
        A = basis_adjs[k]
        iso = None
        for m in range(nlat):
            P = gram_isometry(A, basis_grams[m])
            if P is not None:
                iso = (m, P)
                break
        assert iso is not None, f"Missing Fricke dual for lattice {k}"
        dual_map.append(iso)

    # Identify which basis indices appear in f_N (they are indices 0..len(nf_pairs)-1!)
    nf_terms = []
    for idx, (i, j) in enumerate(nf_pairs):
        nf_terms.append((idx, nf_coeffs[j]))
    nf_idx_set = {idx for idx, _ in nf_terms}

    # Compute exact theta series up to M_nf for nf_idx_set, and M_sturm for the rest!
    # Wait: compute via PARI qfrep (fast, exact!) for all lattices!
    thetas_full: List[List[int]] = []
    lat_M: List[int] = []
    for k in range(nlat):
        Mk = M_nf if k in nf_idx_set else M_sturm
        lat_M.append(Mk)
        rep = pari.qfrep(pari_mat(basis_grams[k]), Mk, 1)  # flag=1: even Gram half-counts r(2m)/2 for m=1..Mk
        sh = [1] + [2 * int(rep[m - 1]) for m in range(1, Mk + 1)]
        thetas_full.append(sh)

    # Verify an_full matches ellan(E, M_nf) identically!
    an_full = ell_ap_list(spec.work_ainvs, M_nf)
    for m in range(0, M_nf + 1):
        val = sum(c * thetas_full[idx][m] for idx, c in nf_terms)
        assert val == nf_den * an_full[m], f"Newform mismatch at q^{m}: {val} != {nf_den * an_full[m]}"

    # Pick an independent M2 basis subset of size dim_M2 from the nlat lattices
    M2_idx, _ = matindexrank_modp([th[: M_search + 1] for th in thetas_full])
    assert len(M2_idx) == dim_M2

    if verbose:
        print(f"  nlat={nlat} (dimM2={dim_M2}, nf_lats={len(nf_idx_set)}), Fricke-closed with exact qfisom!")

    return {
        "spec": spec,
        "N": N,
        "S_nf": S_nf,
        "M_nf": M_nf,
        "M_x0": M_x0,
        "M_bez": M_bez,
        "M_cm": M_cm,
        "M_sturm": M_sturm,
        "nlat": nlat,
        "dim_M2": dim_M2,
        "M2_idx": M2_idx,
        "grams": basis_grams,
        "adjs": basis_adjs,
        "dual_map": dual_map,
        "thetas": thetas_full,
        "lat_M": lat_M,
        "nf_den": nf_den,
        "nf_terms": nf_terms,
        "nf_idx_set": nf_idx_set,
        "an": an_full,
    }


# ---------------------------------------------------------------------------
# Solving (F, G) for wt-2 and wt-4
# ---------------------------------------------------------------------------

def solve_FG(data: Dict, verbose: bool = False) -> Dict:
    """Find sparse integer (F, G) in M_k(Gamma0(N)) with F = c q^2 + ..., G = c + ..., F*x = G.

    For wt-2: basis is {theta_i : i in M2_idx}.
    For wt-4: basis is [E4, E4_N] + {theta_a * theta_b : a <= b in M2_idx} (independent subset).
    Returns coefficients, leading c > 0 (minimized via extended gcd + LLL), and exact q-series up to M_sturm.
    """
    spec: CurveSpec = data["spec"]
    N = data["N"]
    M_sturm = data["M_sturm"]
    thetas = data["thetas"]
    M2_idx = data["M2_idx"]
    wt = 4 if spec.chart_kind == "wt4_fricke" else 2

    M_solve = min(M_sturm, max(90, 2 * (sturm_bound(N, 4) + 10)))
    Xint = x_series(spec.work_ainvs, data["an"], M_solve + 2)

    if wt == 2:
        basis_tags = [("th", i) for i in M2_idx]
        basis_ser_solve = [thetas[i][: M_solve + 1] for i in M2_idx]
        basis_ser_full = [thetas[i][: M_sturm + 1] for i in M2_idx]
    else:
        e4_full = e4_series(M_sturm)
        e4N_full = expand_ser(e4_full, N, M_sturm)
        cand_tags = [("e4",), ("e4N",)]
        cand_ser = [e4_full[: M_solve + 1], e4N_full[: M_solve + 1]]
        for p1 in range(len(M2_idx)):
            i = M2_idx[p1]
            for p2 in range(p1, len(M2_idx)):
                j = M2_idx[p2]
                cand_tags.append(("pair", i, j))
                cand_ser.append(mul_ser(thetas[i], thetas[j], M_solve))
        ind_4, _ = matindexrank_modp(cand_ser)
        basis_tags = [cand_tags[k] for k in ind_4]
        basis_ser_solve = [cand_ser[k] for k in ind_4]
        basis_ser_full = []
        for tag in basis_tags:
            if tag[0] == "e4":
                basis_ser_full.append(e4_full)
            elif tag[0] == "e4N":
                basis_ser_full.append(e4N_full)
            else:
                basis_ser_full.append(mul_ser(thetas[tag[1]], thetas[tag[2]], M_sturm))

    dim = len(basis_tags)
    ncols_eq = M_solve - 3
    rows_eq = []
    for m in range(-2, ncols_eq):
        row = [0] * (2 * dim)
        for idx_b, s in enumerate(basis_ser_solve):
            row[idx_b] = sum(s[i] * Xint[m + 2 - i] for i in range(0, m + 3))
            if m >= 0:
                row[dim + idx_b] = -s[m]
        rows_eq.append(row)

    ind_r, _ = matindexrank_modp(rows_eq)
    ker = pari.matkerint(pari_mat([rows_eq[r] for r in ind_r]))
    kdim = int(pari.matsize(ker)[1])
    assert kdim >= 1, f"No (F, G) solution for {spec.label}!"

    # Extract integer kernel vectors
    kvecs = [[int(ker[c][r]) for r in range(2 * dim)] for c in range(kdim)]
    f2_vals = [sum(v[i] * basis_ser_solve[i][2] for i in range(dim)) for v in kvecs]

    # Compute gcd of f2_vals and build a vector with F[2] = gcd > 0 via extended Euclidean reduction,
    # then LLL-reduce the sublattice of vectors with F[2] = 0 and Babai-reduce our solution!
    g_all = 0
    for f2 in f2_vals:
        g_all = math.gcd(g_all, abs(f2))
    assert g_all > 0, f"All (F, G) solutions have F[2] = 0 for {spec.label}!"

    # Build unimodular combination achieving F[2] = g_all via HNF / iterative xgcd
    cur_v = None
    cur_g = 0
    for v, f2 in zip(kvecs, f2_vals):
        if f2 == 0:
            continue
        if cur_v is None:
            cur_v = list(v) if f2 > 0 else [-x for x in v]
            cur_g = abs(f2)
        else:
            # xgcd(cur_g, f2)
            a, b = cur_g, f2
            x0, x1 = 1, 0
            y0, y1 = 0, 1
            while b != 0:
                q = a // b
                a, b = b, a - q * b
                x0, x1 = x1, x0 - q * x1
                y0, y1 = y1, y0 - q * y1
            if a < 0:
                a, x0, y0 = -a, -x0, -y0
            cur_v = [x0 * cur_v[i] + y0 * v[i] for i in range(2 * dim)]
            cur_g = a
    assert cur_g == g_all

    # Build F[2]=0 sublattice in kvecs and LLL-reduce it, then shorten cur_v!
    if kdim > 1:
        sub_eq = pari_mat([[f2 for f2 in f2_vals]])
        sub_ker = pari.matkerint(sub_eq)
        sdim = int(pari.matsize(sub_ker)[1])
        null_vecs = []
        for c in range(sdim):
            comb = [int(sub_ker[c][j]) for j in range(kdim)]
            nv = [sum(comb[j] * kvecs[j][r] for j in range(kdim)) for r in range(2 * dim)]
            null_vecs.append(nv)
        # Apply LLL to null_vecs + [cur_v] by putting null_vecs in columns and reducing cur_v via qflll / Babai
        if sdim > 0:
            # Scale null_vecs matrix and use pari.qflll(N_mat) to get unimodular U
            N_mat = pari_mat([[null_vecs[c][r] for c in range(sdim)] for r in range(2 * dim)])
            U = pari.qflll(N_mat)
            N_red = N_mat * U
            # Also reduce cur_v against columns of N_red by nearest-plane / least squares (exact integer rounding)
            # Solve (N_red^T N_red) * alpha ≈ N_red^T cur_v over R via PARI, round, repeat 3x!
            G_gram = N_red.mattranspose() * N_red
            for _ in range(4):
                rhs_v = N_red.mattranspose() * pari.Col(cur_v)
                alpha = pari.matsolve(G_gram, rhs_v)
                al_int = [int(pari.round(alpha[j])) for j in range(sdim)]
                if all(x == 0 for x in al_int):
                    break
                cur_v = [cur_v[r] - sum(al_int[c] * int(N_red[c][r]) for c in range(sdim)) for r in range(2 * dim)]
            # Check if we also want to verify F(tau1) != 0 and Bezout works; if cur_v works, great!
        # Also keep small null_vecs available for movable-zero perturbation if Bezout fails!
        null_vecs_red = [
            [int(N_red[c][r]) for r in range(2 * dim)] for c in range(sdim)
        ] if sdim > 0 else []
    else:
        null_vecs_red = []

    # Candidate perturbations of cur_v (keeping F[2] = G[0] = g_all!) so movable zeros avoid T_2/w_N orbits!
    pert_vecs = [cur_v]
    for nv in null_vecs_red:
        for sgn in (1, -1, 2, -2):
            pert_vecs.append([cur_v[r] + sgn * nv[r] for r in range(2 * dim)])
    if len(null_vecs_red) >= 2:
        for s1 in (1, -1):
            for s2 in (1, -1):
                pert_vecs.append(
                    [cur_v[r] + s1 * null_vecs_red[0][r] + s2 * null_vecs_red[1][r] for r in range(2 * dim)]
                )

    # Check Bezout solvability mod p (fast!) for each candidate until one passes!
    M_bez = data["M_bez"]
    E0_bez = eta_sym_series(N, M_bez)
    if spec.chart_kind == "wt4_fricke":
        U_b_tags, U_b_sers = build_weight_basis(data, 8, M_bez)
        V_b_sers = U_b_sers
        e4_b = e4_series(M_bez)
        e4N_b = expand_ser(e4_b, N, M_bez)
    else:
        _, U_b_sers = build_weight_basis(data, 10, M_bez)
        _, V_b_sers = build_weight_basis(data, 6, M_bez)

    dual_map = data["dual_map"]
    chosen_v = None
    for cand_v in pert_vecs:
        cF_t = cand_v[:dim]
        F_t = [0] * (M_sturm + 1)
        for idx_b, s in enumerate(basis_ser_full):
            cf = cF_t[idx_b]
            if cf:
                for m in range(M_sturm + 1):
                    F_t[m] += cf * s[m]
        if spec.chart_kind == "wt4_fricke":
            F_part = [0] * (M_bez + 1)
            for tag, c in zip(basis_tags, cF_t):
                if c == 0:
                    continue
                if tag[0] == "e4":
                    for m in range(M_bez + 1):
                        F_part[m] += c * (N ** 4) * e4N_b[m]
                elif tag[0] == "e4N":
                    for m in range(M_bez + 1):
                        F_part[m] += c * e4_b[m]
                else:
                    wi = dual_map[tag[1]][0]
                    wj = dual_map[tag[2]][0]
                    prod = mul_ser(thetas[wi], thetas[wj], M_bez)
                    for m in range(M_bez + 1):
                        F_part[m] += c * (N ** 2) * prod[m]
        else:
            F_part = hecke_prod_two_series(F_t, M_bez)
        cols_t = [mul_ser(u, F_t[: M_bez + 1], M_bez) for u in U_b_sers] + [
            mul_ser(v, F_part, M_bez) for v in V_b_sers
        ]
        # Rank check mod p: rank([cols_t]) == rank([cols_t | E0_bez])
        rows_A = [[cols_t[c][m] % MOD_PRIME for c in range(len(cols_t))] for m in range(M_bez + 1)]
        rows_B = [rows_A[m] + [E0_bez[m] % MOD_PRIME] for m in range(M_bez + 1)]
        rkA = len(matindexrank_modp(rows_A)[0])
        rkB = len(matindexrank_modp(rows_B)[0])
        if rkA == rkB:
            chosen_v = cand_v
            break
    assert chosen_v is not None, f"No Bezout-separable (F, G) found for {spec.label}!"
    cur_v = chosen_v

    cF_raw = cur_v[:dim]
    cG_raw = cur_v[dim:]

    # Build full q-series up to M_sturm
    F_ser = [0] * (M_sturm + 1)
    G_ser = [0] * (M_sturm + 1)
    for idx_b, s in enumerate(basis_ser_full):
        cf = cF_raw[idx_b]
        cg = cG_raw[idx_b]
        if cf:
            for m in range(M_sturm + 1):
                F_ser[m] += cf * s[m]
        if cg:
            for m in range(M_sturm + 1):
                G_ser[m] += cg * s[m]

    assert F_ser[0] == 0 and F_ser[1] == 0 and F_ser[2] == g_all and G_ser[0] == g_all

    # Verify weight-(4k+4) identity up to M_x0!
    b2, b4, b6, _ = binv(spec.work_ainvs)
    M_x0 = data["M_x0"]
    phi_ser = [2 * data["an"][m] for m in range(M_sturm + 1)]
    dF = theta_deriv_ser(F_ser[: M_x0 + 1])
    dG = theta_deriv_ser(G_ser[: M_x0 + 1])
    H_ser = [
        a - b
        for a, b in zip(
            mul_ser(F_ser[: M_x0 + 1], dG, M_x0),
            mul_ser(G_ser[: M_x0 + 1], dF, M_x0),
        )
    ]
    H_full = [
        a - b
        for a, b in zip(
            mul_ser(F_ser, theta_deriv_ser(G_ser), M_sturm),
            mul_ser(G_ser, theta_deriv_ser(F_ser), M_sturm),
        )
    ]
    G2 = mul_ser(G_ser, G_ser, M_x0)
    G3 = mul_ser(G2, G_ser, M_x0)
    F2 = mul_ser(F_ser, F_ser, M_x0)
    F3 = mul_ser(F2, F_ser, M_x0)
    G2F = mul_ser(G2, F_ser, M_x0)
    GF2 = mul_ser(G_ser, F2, M_x0)
    inner = [4 * G3[m] + b2 * G2F[m] + 2 * b4 * GF2[m] + b6 * F3[m] for m in range(M_x0 + 1)]
    lhs = [4 * x for x in mul_ser(H_ser, H_ser, M_x0)]
    rhs = mul_ser(mul_ser(phi_ser, phi_ser, M_x0), mul_ser(F_ser, inner, M_x0), M_x0)
    assert lhs == rhs, f"Weierstrass differential identity FAILED for {spec.label}!"

    if verbose:
        pfs = sorted(factorint(g_all).keys())
        print(f"  (F, G) wt={wt}: F[2]=G[0]={g_all} (primes {pfs}), max|c|={max(abs(x) for x in cur_v)}, H[2]={H_ser[2]}")

    return {
        "wt": wt,
        "basis_tags": basis_tags,
        "cF": cF_raw,
        "cG": cG_raw,
        "lead_c": g_all,
        "F_ser": F_ser,
        "G_ser": G_ser,
        "H_ser": H_full,
        "phi_ser": phi_ser,
    }


# ---------------------------------------------------------------------------
# Weight-12 Bezout solver (Fricke for wt-4, Hecke T2 for wt-2)
# ---------------------------------------------------------------------------

def build_weight_basis(data: Dict, wt: int, nmax: int, include_eisen: bool = True) -> Tuple[List, List[List[int]]]:
    """Build an independent basis of M_wt(Gamma0(N)) from theta_i, E4, E4_N, E6, E6_N."""
    N = data["N"]
    thetas = data["thetas"]
    M2_idx = data["M2_idx"]
    e4 = e4_series(nmax)
    e4N = expand_ser(e4, N, nmax)
    e6 = e6_series(nmax)
    e6N = expand_ser(e6, N, nmax)

    if wt == 2:
        tags = [("th", i) for i in M2_idx]
        sers = [thetas[i][: nmax + 1] for i in M2_idx]
        return tags, sers

    # Build recursively by products of lower weight bases!
    # Keep expressions as simple tagged products of generators!
    # Generators: ("th", i), ("e4",), ("e4N",), ("e6",), ("e6N",)
    # Represent any basis element as a sorted tuple of generator tags!
    def prod_ser_of(tup):
        res = [0] * (nmax + 1)
        res[0] = 1
        for g in tup:
            if g[0] == "th":
                res = mul_ser(res, thetas[g[1]], nmax)
            elif g[0] == "e4":
                res = mul_ser(res, e4, nmax)
            elif g[0] == "e4N":
                res = mul_ser(res, e4N, nmax)
            elif g[0] == "e6":
                res = mul_ser(res, e6, nmax)
            elif g[0] == "e6N":
                res = mul_ser(res, e6N, nmax)
            else:
                raise ValueError(g)
        return res

    # Build M4 first
    c4_tags = ([ (("e4",),), (("e4N",),) ] if include_eisen else [])
    for a in range(len(M2_idx)):
        for b in range(a, len(M2_idx)):
            c4_tags.append((("th", M2_idx[a]), ("th", M2_idx[b])))
    c4_sers = [prod_ser_of(t) for t in c4_tags]
    i4, _ = matindexrank_modp(c4_sers)
    b4_tags = [c4_tags[k] for k in i4]
    b4_sers = [c4_sers[k] for k in i4]
    if wt == 4:
        return b4_tags, b4_sers

    # Build M6 = span({E6, E6_N} U M2 * M4)
    c6_tags = ([ (("e6",),), (("e6N",),) ] if include_eisen else [])
    c6_sers = [prod_ser_of(t) for t in c6_tags]
    for i in M2_idx:
        for t4, s4 in zip(b4_tags, b4_sers):
            c6_tags.append((("th", i),) + t4)
            c6_sers.append(mul_ser(thetas[i], s4, nmax))
    i6, _ = matindexrank_modp(c6_sers)
    b6_tags = [c6_tags[k] for k in i6]
    b6_sers = [c6_sers[k] for k in i6]
    if wt == 6:
        return b6_tags, b6_sers

    # Build M8 = span(M4 * M4 U M2 * M6)
    # Using M4 * {E4, E4_N, first few M4} + M2 * M6 is very fast and spans M8!
    c8_tags = []
    c8_sers = []
    for i in M2_idx:
        for t6, s6 in zip(b6_tags, b6_sers):
            c8_tags.append((("th", i),) + t6)
            c8_sers.append(mul_ser(thetas[i], s6, nmax))
    if include_eisen:
        for e_tag, e_s in [(("e4",), e4), (("e4N",), e4N)]:
            for t4, s4 in zip(b4_tags, b4_sers):
                c8_tags.append((e_tag,) + t4)
                c8_sers.append(mul_ser(e_s, s4, nmax))
    i8, _ = matindexrank_modp(c8_sers)
    b8_tags = [c8_tags[k] for k in i8]
    b8_sers = [c8_sers[k] for k in i8]
    if wt == 8:
        return b8_tags, b8_sers

    # Build M10 = span(M2 * M8 U {E4, E4_N} * M6)
    c10_tags = []
    c10_sers = []
    for i in M2_idx:
        for t8, s8 in zip(b8_tags, b8_sers):
            c10_tags.append((("th", i),) + t8)
            c10_sers.append(mul_ser(thetas[i], s8, nmax))
    if include_eisen:
        for e_tag, e_s in [(("e4",), e4), (("e4N",), e4N)]:
            for t6, s6 in zip(b6_tags, b6_sers):
                c10_tags.append((e_tag,) + t6)
                c10_sers.append(mul_ser(e_s, s6, nmax))
    i10, _ = matindexrank_modp(c10_sers)
    b10_tags = [c10_tags[k] for k in i10]
    b10_sers = [c10_sers[k] for k in i10]
    if wt == 10:
        return b10_tags, b10_sers

    raise ValueError(f"Unsupported weight {wt}")


def solve_weight12_bezout(data: Dict, fg: Dict, verbose: bool = False) -> Dict:
    """Solve weight-12 Bezout identity:
      - wt4_fricke: U * F + V * F_dual_scaled = D * E0  (U, V in M_8, where F_dual_scaled = N^2 * (N^-2 F.dual) = F.dual!)
        Wait: U * F + V * (N^-2 F.dual) = E0  <=>  (N^2 D) U_int * F + D V_int * F.dual = (N^2 D) E0!
        Wait: since V_rat = (N^2 / D_bez) V_int, let's solve directly for U_rat * F + V_rat * F_dual = E0
        where F_dual(q) is the EXACT integer q-series of F.dual!
        Then U = (1/D) U_int, V = (N^2 / D) V_int gives U * F + V * (N^-2 F.dual) = (1/D)(U_int F + V_int F.dual) = E0!!
      - wt2_hecke2: U * F + V * F_{T2} = E0  (U in M_10, V in M_6, U = (1/D) U_int, V = (1/D) V_int).
    """
    spec: CurveSpec = data["spec"]
    N = data["N"]
    M_bez = data["M_bez"]
    thetas = data["thetas"]
    dual_map = data["dual_map"]
    E0 = eta_sym_series(N, M_bez)
    F_ser = fg["F_ser"][: M_bez + 1]

    if spec.chart_kind == "wt4_fricke":
        # Compute EXACT integer q-series of F.dual = N^4 c_e4 E4_N + c_e4N E4 + N^2 sum c theta_{w(i)} theta_{w(j)}
        e4 = e4_series(M_bez)
        e4N = expand_ser(e4, N, M_bez)
        F_dual = [0] * (M_bez + 1)
        for tag, c in zip(fg["basis_tags"], fg["cF"]):
            if c == 0:
                continue
            if tag[0] == "e4":
                for m in range(M_bez + 1):
                    F_dual[m] += c * (N ** 4) * e4N[m]
            elif tag[0] == "e4N":
                for m in range(M_bez + 1):
                    F_dual[m] += c * e4[m]
            else:
                wi = dual_map[tag[1]][0]
                wj = dual_map[tag[2]][0]
                prod = mul_ser(thetas[wi], thetas[wj], M_bez)
                for m in range(M_bez + 1):
                    F_dual[m] += c * (N ** 2) * prod[m]
        U_tags, U_sers = build_weight_basis(data, 8, M_bez)
        V_tags, V_sers = U_tags, U_sers
        partner_ser = F_dual
    else:
        FT2 = hecke_prod_two_series(fg["F_ser"], M_bez)
        U_tags, U_sers = build_weight_basis(data, 10, M_bez)
        V_tags, V_sers = build_weight_basis(data, 6, M_bez)
        partner_ser = FT2

    # Build linear system: sum u_i (U_i * F) + sum v_j (V_j * partner) = E0
    cols = [mul_ser(u, F_ser, M_bez) for u in U_sers] + [mul_ser(v, partner_ser, M_bez) for v in V_sers]
    rows = [[cols[c][m] for c in range(len(cols))] for m in range(M_bez + 1)]
    sol = solve_exact_lin(rows, E0)
    assert sol is not None, f"Weight-12 Bezout FAILED for {spec.label}!"
    D_bez, vec = sol
    nU = len(U_tags)
    cU = vec[:nU]
    cV = vec[nU:]
    # Check exact identity
    U_ser = [sum(cU[i] * U_sers[i][m] for i in range(nU) if cU[i]) for m in range(M_bez + 1)]
    V_ser = [sum(cV[j] * V_sers[j][m] for j in range(len(V_tags)) if cV[j]) for m in range(M_bez + 1)]
    lhs = add_ser(mul_ser(U_ser, F_ser, M_bez), mul_ser(V_ser, partner_ser, M_bez))
    assert lhs == scale_ser(E0, D_bez)

    if verbose:
        nzU = sum(1 for x in cU if x != 0)
        nzV = sum(1 for x in cV if x != 0)
        print(f"  Weight-12 Bezout ({spec.chart_kind}): D_bez={D_bez} ({D_bez.bit_length()} bits), nzU={nzU}, nzV={nzV}")

    return {
        "D_bez": D_bez,
        "U_tags": U_tags,
        "V_tags": V_tags,
        "cU": cU,
        "cV": cV,
        "partner_ser": partner_ser,
        "E0_ser": E0,
    }


# ---------------------------------------------------------------------------
# Weight-14 CM ideal solver and CM base-point data
# ---------------------------------------------------------------------------

def cm_field_params(cm_field: str) -> Dict:
    """Return quadratic field parameters for Kneg2 or Kneg7."""
    if cm_field == "Kneg2":
        # omega = sqrt(-2), omega^2 = -2 + 0*omega, D = -8, j0 = 8000, tau0 = i*sqrt(2)
        return {"D": -8, "d_K": -2, "t_K": 0, "j0": 8000}
    elif cm_field == "Kneg7":
        # omega = (1 + sqrt(-7))/2, omega^2 = -2 + 1*omega, D = -7, j0 = -3375, tau0 = (1 + i*sqrt(7))/2
        return {"D": -7, "d_K": -2, "t_K": 1, "j0": -3375}
    raise ValueError(cm_field)


def quad_mul(x: Tuple[Fraction, Fraction], y: Tuple[Fraction, Fraction], d_K: int, t_K: int) -> Tuple[Fraction, Fraction]:
    return (x[0] * y[0] + d_K * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + t_K * x[1] * y[1])


def quad_pow(x: Tuple[Fraction, Fraction], n: int, d_K: int, t_K: int) -> Tuple[Fraction, Fraction]:
    res = (Fraction(1), Fraction(0))
    for _ in range(n):
        res = quad_mul(res, x, d_K, t_K)
    return res


def quad_inv(x: Tuple[Fraction, Fraction], d_K: int, t_K: int) -> Tuple[Fraction, Fraction]:
    # (a + b w) * ((a + t_K b) - b w) = a^2 + t_K a b - d_K b^2
    a, b = x
    nm = a * a + t_K * a * b - d_K * b * b
    assert nm != 0
    return ((a + t_K * b) / nm, -b / nm)


def find_split_prime_and_b(N: int, cm_field: str) -> Tuple[Tuple[int, int], int]:
    """Find a split representation `pi = (a, b)` of prime `N` in `O_K` and conductor-1 `b_cm`."""
    if cm_field == "Kneg2":
        # Solve a^2 + 2 b^2 = N
        for b in range(1, math.isqrt(N // 2) + 1):
            a2 = N - 2 * b * b
            a = math.isqrt(a2)
            if a * a == a2:
                # Choose even b_cm in (0, 2N) with (b_cm/2)^2 ≡ -2 (mod N)
                hb = (a * pow(b, -1, N)) % N
                return (a, b), 2 * hb
        raise ValueError(f"Prime N={N} does not split in Kneg2 (Q(sqrt(-2)))")
    elif cm_field == "Kneg7":
        # Solve a^2 + a*b + 2*b^2 = N  <=>  (2a + b)^2 + 7 b^2 = 4 N
        for b in range(1, math.isqrt(4 * N // 7) + 1):
            u2 = 4 * N - 7 * b * b
            u = math.isqrt(u2)
            if u * u == u2 and (u - b) % 2 == 0:
                a = (u - b) // 2
                # Choose odd b_cm in (0, 2N) with b_cm^2 ≡ -7 (mod 4N)
                r = (u * pow(b, -1, N)) % N
                b_cm = r if r % 2 == 1 else r + N
                assert (b_cm * b_cm + 7) % (4 * N) == 0
                return (a, b), b_cm
        raise ValueError(f"Prime N={N} does not split in Kneg7 (Q(sqrt(-7)))")
    raise ValueError(f"Unsupported CM field: {cm_field}")


def find_cm_matrices(spec: CurveSpec) -> Dict:
    """Compute exact tau1, gamma1, gamma_N, gamma_J, pi, pi^4, pi^6, and lattice matrices."""
    N = spec.N
    fp = cm_field_params(spec.cm_field)
    D, d_K, t_K, j0 = fp["D"], fp["d_K"], fp["t_K"], fp["j0"]
    pa, pb = spec.cm_pi
    b_cm = spec.cm_b

    # Verify norm(pi) = N
    if spec.cm_field == "Kneg2":
        assert pa * pa + 2 * pb * pb == N
        # tau1 = (-b_cm + sqrt(-8)) / (2N) = (-b_cm/2 + sqrt(-2)) / N
        assert b_cm % 2 == 0
        # We want pi = pa + pb*w (or its conjugate) such that:
        #   tau1 = gamma1 * tau0,  N * tau1 = gamma_N * tau0,  denom(gamma1, tau0) = pi_C * denom(gamma_N, tau0)
        #   and (N * tau1) lattice = O_K,  (N * tau1_pair) = n' = (pi')!
        # Let's construct gamma_N = [[1, -b_cm//2], [0, 1]] (since N*tau1 = -b_cm/2 + tau0!).
        # Then denom(gamma_N, tau0) = 1!
        # We need gamma1 = [[u, v], [c, d]] in SL(2, Z) with gamma1 * tau0 = tau1 AND c*tau0 + d = pi_C!
        # Wait: tau1 = (-b_cm/2 + tau0) / N, and c*tau0 + d = pi_C = a_g + b_g * tau0,
        # so d = a_g, c = b_g, and tau1 * (c*tau0 + d) = u*tau0 + v!
        # Check: tau1 * (pb*tau0 + pa) = ((-b_cm/2 + tau0) * (pa + pb*tau0)) / N
        #      = ((-b_cm/2 * pa - 2*pb) + (pa - b_cm/2 * pb)*tau0) / N!
        # For this to be integer u*tau0 + v, we need N | (pa - (b_cm//2)*pb) and N | (-b_cm//2 * pa - 2*pb)!
        hb = b_cm // 2
        # Check sign of pb (or -pb):
        for sgn in (1, -1):
            a_t, b_t = pa, sgn * pb
            if (a_t - hb * b_t) % N == 0 and (-hb * a_t - 2 * b_t) % N == 0:
                u = (a_t - hb * b_t) // N
                v = (-hb * a_t - 2 * b_t) // N
                c, d = b_t, a_t
                if u * d - v * c == 1:
                    gamma1 = [[u, v], [c, d]]
                    gamma_N = [[1, -hb], [0, 1]]
                    pi_used = (a_t, b_t)
                    break
        else:
            # Try negating (a_t, b_t) to flip det from -1 to +1? No, det((-M)) = det(M)!
            # Try changing sign of b_cm? No, check det = u*d - v*c = ((a-hb*b)*a - (-hb*a-2*b)*b)/N = (a^2 + 2b^2)/N = +1!
            raise AssertionError(f"Could not find gamma1 for {spec.label}: pa={pa}, pb={pb}, hb={hb}")
    else:
        # Kneg7: omega = (1 + sqrt(-7))/2 = tau0, tau1 = (-b_cm + sqrt(-7)) / (2N)
        # Note N * tau1 = (-b_cm + sqrt(-7)) / 2 = (-(b_cm + 1)//2) + tau0!
        assert b_cm % 2 == 1
        shift = (b_cm + 1) // 2  # N * tau1 = tau0 - shift
        # Check norm: pa^2 + pa*pb + 2*pb^2 = N
        assert pa * pa + pa * pb + 2 * pb * pb == N
        # Conjugates: (pa, pb) and (pa + pb, -pb). Also try negatives (-a, -b).
        cands = [(pa, pb), (pa + pb, -pb), (-pa, -pb), (-(pa + pb), pb)]
        found = False
        for a_t, b_t in cands:
            # (tau0 - shift) * (a_t + b_t * tau0) = (-2*b_t - shift*a_t) + (a_t + b_t - shift*b_t) * tau0
            num_u = a_t + b_t - shift * b_t
            num_v = -2 * b_t - shift * a_t
            if num_u % N == 0 and num_v % N == 0:
                u = num_u // N
                v = num_v // N
                c, d = b_t, a_t
                if u * d - v * c == 1:
                    gamma1 = [[u, v], [c, d]]
                    gamma_N = [[1, -shift], [0, 1]]
                    pi_used = (a_t, b_t)
                    found = True
                    break
        assert found, f"Could not find gamma1 for {spec.label} (Kneg7)!"

    # Also find gamma_J in Gamma0(N) with fricke N (gamma_J * tau1) = J * tau1 = -conj(tau1)!
    # Note: J * tau1 = (b_cm + sqrt(D)) / (2N).
    # We want -1 / (N * gamma_J * tau1) = J * tau1 <=> gamma_J * tau1 = -1 / (N * J * tau1)
    # = -2 / (b_cm + sqrt(D)) = -2*(b_cm - sqrt(D)) / (b_cm^2 - D) = (-b_cm + sqrt(D)) / (2 * c_cm)
    # where c_cm = (b_cm^2 - D) // (4*N)!
    assert (b_cm * b_cm - D) % (4 * N) == 0
    c_cm = (b_cm * b_cm - D) // (4 * N)
    # Need [[p, q], [N*r, s]] in SL(2, Z) sending (-b_cm + sD)/(2N) to (-b_cm + sD)/(2*c_cm):
    # Note: tau1 satisfies N * tau1^2 + b_cm * tau1 + c_cm = 0.
    # Try linear combinations: (p * tau1 + q) / (N*r * tau1 + s) = (N / c_cm) * tau1
    # <=> p * tau1 + q = (N / c_cm) * (N*r * tau1^2 + s * tau1)
    #                  = (N / c_cm) * (r * (-b_cm * tau1 - c_cm) + s * tau1)
    #                  = -N*r + (N * (s - r*b_cm) / c_cm) * tau1
    # Wait: just search small r, s with c_cm | (s - r*b_cm), p = N*(s - r*b_cm)//c_cm, q = -N*r?
    # Wait: then det = p*s - q*N*r = (N/c_cm) * (s^2 - r*b_cm*s + N*c_cm*r^2) ... no, q = -N*r => det divisible by N! Impossible!
    # Wait: what about tau1 = (-b + sD)/(2N) and w_N(gamma_J tau1) = J tau1 = (b + sD)/(2N)?
    # Check BasePoint109: N=109, b=159, c_cm = (159^2 + 7)/(4*109) = 25288/436 = 58.
    # gammaJ109 = [[-4, -3], [327, 245]] => r = 3, s = 245, p = -4, q = -3!
    # Check: -1/(109 * gammaJ * tau1) = -(327*tau1 + 245) / (109*(-4*tau1 - 3)) = (b + sD)/(2N)!
    # Let's solve directly: -(N*r*tau1 + s) = (N * J*tau1) * (p*tau1 + q)
    # Wait: N*tau1 * (N*J*tau1) = ((-b + sD)/2) * ((b + sD)/2) = (D - b^2)/4 = -N*c_cm!
    # So J*tau1 * tau1 = -c_cm / N!
    # Plugging into -(N*r*tau1 + s) = N * p * (J*tau1 * tau1) + N * q * J*tau1:
    # LHS = -N*r*tau1 - s = (-N*r*(-b + sD)/(2N) - s) = (r*b/2 - s) - (r/2) sD
    # RHS = -p*c_cm + q*(b + sD)/2 = (-p*c_cm + q*b/2) + (q/2) sD!
    # Equating sD-parts: q = -r!
    # Equating rational parts: r*b/2 - s = -p*c_cm - r*b/2  =>  s = p*c_cm + r*b!
    # Plug into det = p*s - q*(N*r) = p*(p*c_cm + r*b) + N*r^2 = c_cm*p^2 + b*p*r + N*r^2 = 1!!
    # HAHAHA!! THAT'S LITERALLY THE QUADRATIC FORM c_cm*p^2 + b*p*r + N*r^2 = 1 (which represents 1 because the form has disc D and class number 1)!!
    Qf = pari_mat([[2 * c_cm, b_cm], [b_cm, 2 * N]])
    sols = pari.qfminim(Qf, 2, 10)
    # sols[2] is matrix of minimal vectors (each col is [p, r])
    nvec = int(pari.matsize(sols[2])[1])
    assert nvec >= 1
    p_j, r_j = int(sols[2][0][0]), int(sols[2][0][1])
    q_j = -r_j
    s_j = p_j * c_cm + r_j * b_cm
    assert p_j * s_j - q_j * (N * r_j) == 1
    gamma_J = [[p_j, q_j], [N * r_j, s_j]]

    # Verify numerically that fricke(N, gamma_J * tau1) == J * tau1!
    sD = complex(0, math.sqrt(-D))
    tau1_c = (-b_cm + sD) / (2 * N)
    gj_tau1 = (p_j * tau1_c + q_j) / (N * r_j * tau1_c + s_j)
    w_gj_tau1 = -1 / (N * gj_tau1)
    J_tau1 = (b_cm + sD) / (2 * N)
    assert abs(w_gj_tau1 - J_tau1) < 1e-12, f"gamma_J mismatch: {w_gj_tau1} vs {J_tau1}"

    # Verify tau1 = gamma1 * tau0 and N*tau1 = gamma_N * tau0
    tau0_c = sD / 2 if spec.cm_field == "Kneg2" else (1 + sD) / 2
    g1_tau0 = (gamma1[0][0] * tau0_c + gamma1[0][1]) / (gamma1[1][0] * tau0_c + gamma1[1][1])
    gN_tau0 = (gamma_N[0][0] * tau0_c + gamma_N[0][1]) / (gamma_N[1][0] * tau0_c + gamma_N[1][1])
    assert abs(g1_tau0 - tau1_c) < 1e-12
    assert abs(gN_tau0 - N * tau1_c) < 1e-12

    pi_q = (Fraction(pi_used[0]), Fraction(pi_used[1]))
    pi4 = quad_pow(pi_q, 4, d_K, t_K)
    pi6 = quad_pow(pi_q, 6, d_K, t_K)
    assert all(x.denominator == 1 for x in pi4 + pi6)

    # Also determine which ideal H.n' matches (N * tau1_pair) = Z * (N * tau1) + Z * N!
    # Note: N * tau1 = tau0 - shift (Kneg7) or tau0 - hb (Kneg2).
    # In Kneg2: (N * tau1_pair) = Z * (-hb + w) + Z * N.
    # For pi_used = a_t + b_t * w, check which of (a_t, b_t) or (a_t, -b_t) divides (-hb + w):
    # Remember (a_t - hb * b_t) = N * u => (-hb + w) * (a_t + b_t * w) = (-hb*a_t - 2*b_t) + (a_t - hb*b_t)*w = N*(v + u*w)!
    # Therefore (-hb + w) = (a_t - b_t * w) * (v + u*w) ∈ (a_t - b_t * w) = (pi_used')!!
    # Check Kneg7: (tau0 - shift) * (a_t + b_t * tau0) = N*(v + u*tau0)
    # => (tau0 - shift) = conj(pi_used) * (v + u*tau0) ∈ (conj(pi_used)) = H.n'!!
    # SO WITH H = heegnerPrime_of_split(pi_used[0], pi_used[1]), H.n' ALWAYS MATCHES hlat_bot DIRECTLY!!
    return {
        "field": spec.cm_field,
        "D": D,
        "d_K": d_K,
        "t_K": t_K,
        "j0": j0,
        "b_cm": b_cm,
        "c_cm": c_cm,
        "pi": pi_used,
        "pi4": (int(pi4[0]), int(pi4[1])),
        "pi6": (int(pi6[0]), int(pi6[1])),
        "gamma1": gamma1,
        "gamma_N": gamma_N,
        "gamma_J": gamma_J,
        "tau0_c": tau0_c,
        "tau1_c": tau1_c,
    }


def solve_cm_ideal_14(data: Dict, fg: Dict, cm: Dict, verbose: bool = False) -> Dict:
    """Solve the 4 weight-14 CM ideal decompositions for F, G, phi, h at tau1.

    For each target M in M_14(Gamma0(N), Z), solves over Q:
      D * M = c0 * (E4^2 E6) + (A10 E4 - (p40 A10 + d_K p41 A11) E4_N)
            + (A20 E6 - (p60 A20 + d_K p61 A21) E6_N) + A30 (E4^3 - j0 Delta)
      0     = c1 * (E4^2 E6) + (A11 E4 - (p41 A10 + (p40 + t_K p41) A11) E4_N)
            + (A21 E6 - (p61 A20 + (p60 + t_K p61) A21) E6_N) + A31 (E4^3 - j0 Delta)
    and verifies the resulting exact K-rational point y_K lies on W(K)!
    """
    spec: CurveSpec = data["spec"]
    N = data["N"]
    M_cm = data["M_cm"]
    d_K, t_K, j0 = cm["d_K"], cm["t_K"], cm["j0"]
    p40, p41 = cm["pi4"]
    p60, p61 = cm["pi6"]

    e4 = e4_series(M_cm)
    e4N = expand_ser(e4, N, M_cm)
    e6 = e6_series(M_cm)
    e6N = expand_ser(e6, N, M_cm)
    delta = delta_series(M_cm)

    e4_2 = mul_ser(e4, e4, M_cm)
    e4_3 = mul_ser(e4_2, e4, M_cm)
    e42e6 = mul_ser(e4_2, e6, M_cm)
    e4e6 = mul_ser(e4, e6, M_cm)
    z_delta = [e4_3[m] - j0 * delta[m] for m in range(M_cm + 1)]

    # Build bases of M10, M8, M2
    b10_tags, b10_sers = build_weight_basis(data, 10, M_cm)
    b8_tags, b8_sers = build_weight_basis(data, 8, M_cm)
    b2_tags, b2_sers = build_weight_basis(data, 2, M_cm)

    # Precompute column blocks for the 2*(M_cm+1) equations!
    # Unknown order: [c0, c1, A10 (len b10), A11 (len b10), A20 (len b8), A21 (len b8), A30 (len b2), A31 (len b2)]
    # Each column is a pair (re_ser, im_ser) of length M_cm + 1!
    col_meta = []
    col_re = []
    col_im = []
    zero_s = [0] * (M_cm + 1)

    # c0, c1
    col_meta.append(("c0",))
    col_re.append(e42e6)
    col_im.append(zero_s)

    col_meta.append(("c1",))
    col_re.append(zero_s)
    col_im.append(e42e6)

    # A10, A11
    for i, s in enumerate(b10_sers):
        s_e4 = mul_ser(s, e4, M_cm)
        s_e4N = mul_ser(s, e4N, M_cm)
        col_meta.append(("A10", i))
        col_re.append([s_e4[m] - p40 * s_e4N[m] for m in range(M_cm + 1)])
        col_im.append([-p41 * s_e4N[m] for m in range(M_cm + 1)])

        col_meta.append(("A11", i))
        col_re.append([-d_K * p41 * s_e4N[m] for m in range(M_cm + 1)])
        col_im.append([s_e4[m] - (p40 + t_K * p41) * s_e4N[m] for m in range(M_cm + 1)])

    # A20, A21
    for i, s in enumerate(b8_sers):
        s_e6 = mul_ser(s, e6, M_cm)
        s_e6N = mul_ser(s, e6N, M_cm)
        col_meta.append(("A20", i))
        col_re.append([s_e6[m] - p60 * s_e6N[m] for m in range(M_cm + 1)])
        col_im.append([-p61 * s_e6N[m] for m in range(M_cm + 1)])

        col_meta.append(("A21", i))
        col_re.append([-d_K * p61 * s_e6N[m] for m in range(M_cm + 1)])
        col_im.append([s_e6[m] - (p60 + t_K * p61) * s_e6N[m] for m in range(M_cm + 1)])

    # A30, A31
    for i, s in enumerate(b2_sers):
        s_zd = mul_ser(s, z_delta, M_cm)
        col_meta.append(("A30", i))
        col_re.append(s_zd)
        col_im.append(zero_s)

        col_meta.append(("A31", i))
        col_re.append(zero_s)
        col_im.append(s_zd)

    ncols = len(col_meta)
    nrows = 2 * (M_cm + 1)
    # Build full matrix rows (re rows 0..M_cm, im rows M_cm+1..2*M_cm+1)
    mat_rows = [[col_re[c][m] for c in range(ncols)] for m in range(M_cm + 1)] + [
        [col_im[c][m] for c in range(ncols)] for m in range(M_cm + 1)
    ]

    # Select maximal independent (r_idx, c_idx) ONCE and reuse the inverse / PARI matsolve for ALL 4 targets!
    r_idx, c_idx = matindexrank_modp(mat_rows)
    assert len(r_idx) == len(c_idx)
    if verbose:
        print(f"  Weight-14 CM system: {nrows}x{ncols}, rank={len(r_idx)} (c0,c1 in pivot: {0 in c_idx}, {1 in c_idx})")

    sub = pari_mat([[mat_rows[r][c] for c in c_idx] for r in r_idx])
    # Compute sub^{-1} once? Better: pass 4-column RHS matrix to pari.matsolve!
    F_s = fg["F_ser"][: M_cm + 1]
    G_s = fg["G_ser"][: M_cm + 1]
    phi_s = fg["phi_ser"][: M_cm + 1]
    H_s = fg["H_ser"][: M_cm + 1]

    if fg["wt"] == 4:
        targets = {
            "F": mul_ser(F_s, e4e6, M_cm),
            "G": mul_ser(G_s, e4e6, M_cm),
            "phi": mul_ser(phi_s, e4_3, M_cm),
            "H": mul_ser(H_s, e4, M_cm),
        }
    else:
        targets = {
            "F": mul_ser(F_s, e4_3, M_cm),
            "G": mul_ser(G_s, e4_3, M_cm),
            "phi": mul_ser(phi_s, e4_3, M_cm),
            "H": mul_ser(H_s, e4_2, M_cm),
        }

    t_names = ["F", "G", "phi", "H"]
    rhs_full = {k: targets[k] + zero_s for k in t_names}
    rhs_mat = pari_mat([[rhs_full[k][r] for k in t_names] for r in r_idx])
    sol_mat = pari.matsolve(sub, rhs_mat)

    decomps = {}
    vals_K = {}
    for col_t, k in enumerate(t_names):
        sol_col = [sol_mat[col_t][j] for j in range(len(c_idx))]
        den = 1
        for v in sol_col:
            d = int(pari.denominator(v))
            den = den * d // math.gcd(den, d)
        x_int = [0] * ncols
        for j, c in enumerate(c_idx):
            x_int[c] = int(sol_col[j] * den)
        g = den
        for v in x_int:
            g = math.gcd(g, abs(v))
        den //= g
        x_int = [v // g for v in x_int]
        # Verify on ALL 2*(M_cm+1) rows!
        for r in range(nrows):
            lhs = sum(mat_rows[r][c] * x_int[c] for c in range(ncols) if x_int[c] != 0)
            assert lhs == den * rhs_full[k][r], f"Weight-14 CM verification failed on {k} row {r}"
        # Extract structured pieces
        c0, c1 = x_int[0], x_int[1]
        A10, A11, A20, A21, A30, A31 = [], [], [], [], [], []
        for idx_col, meta in enumerate(col_meta):
            v = x_int[idx_col]
            if v == 0:
                continue
            if meta[0] == "A10":
                A10.append((meta[1], v))
            elif meta[0] == "A11":
                A11.append((meta[1], v))
            elif meta[0] == "A20":
                A20.append((meta[1], v))
            elif meta[0] == "A21":
                A21.append((meta[1], v))
            elif meta[0] == "A30":
                A30.append((meta[1], v))
            elif meta[0] == "A31":
                A31.append((meta[1], v))
        decomps[k] = {
            "D": den,
            "c0": c0,
            "c1": c1,
            "A10": A10,
            "A11": A11,
            "A20": A20,
            "A21": A21,
            "A30": A30,
            "A31": A31,
        }
        vals_K[k] = (Fraction(c0, den), Fraction(c1, den))

    # Extract x_K, y_K in K and verify exact Weierstrass equation on work_ainvs!
    f0 = vals_K["F"]
    g0 = vals_K["G"]
    phi0 = vals_K["phi"]
    h0 = vals_K["H"]
    assert f0 != (0, 0), f"f0 = 0 at tau1 for {spec.label}!"
    assert phi0 != (0, 0), f"phi0 = 0 at tau1 for {spec.label}!"

    xK = quad_mul(g0, quad_inv(f0, d_K, t_K), d_K, t_K)
    f0_2 = quad_mul(f0, f0, d_K, t_K)
    f0_2_phi0 = quad_mul(f0_2, phi0, d_K, t_K)
    # 2 yK + a1 xK + a3 = 2 h0 / (f0^2 phi0) * (1 if wt==4 else j0/(j0-1728))
    rhs_y = quad_mul((Fraction(2) * h0[0], Fraction(2) * h0[1]), quad_inv(f0_2_phi0, d_K, t_K), d_K, t_K)
    if fg["wt"] == 2:
        fac = Fraction(j0, j0 - 1728)
        rhs_y = (rhs_y[0] * fac, rhs_y[1] * fac)
    a1, a2, a3, a4, a6 = spec.work_ainvs
    yK = (
        (rhs_y[0] - a1 * xK[0] - a3) / 2,
        (rhs_y[1] - a1 * xK[1]) / 2,
    )
    # Assert yK^2 + a1 xK yK + a3 yK == xK^3 + a2 xK^2 + a4 xK + a6 in K!
    y2 = quad_mul(yK, yK, d_K, t_K)
    xy = quad_mul(xK, yK, d_K, t_K)
    x2 = quad_mul(xK, xK, d_K, t_K)
    x3 = quad_mul(x2, xK, d_K, t_K)
    lhs_w = (y2[0] + a1 * xy[0] + a3 * yK[0], y2[1] + a1 * xy[1] + a3 * yK[1])
    rhs_w = (x3[0] + a2 * x2[0] + a4 * xK[0] + a6, x3[1] + a2 * x2[1] + a4 * xK[1])
    assert lhs_w == rhs_w, f"CM point yK = ({xK}, {yK}) NOT on curve {spec.work_ainvs}!"

    if verbose:
        print(f"  CM yK on {spec.label} ({spec.work_ainvs}): x={xK}, y={yK}")
        for k in t_names:
            d = decomps[k]
            print(f"    {k}: D={d['D']} ({d['D'].bit_length()}b), nz=({len(d['A10'])},{len(d['A11'])},{len(d['A20'])},{len(d['A21'])},{len(d['A30'])},{len(d['A31'])})")

    return {
        "b10_tags": b10_tags,
        "b8_tags": b8_tags,
        "b2_tags": b2_tags,
        "decomps": decomps,
        "vals_K": vals_K,
        "xK": xK,
        "yK": yK,
    }


# ---------------------------------------------------------------------------
# Twist, DupBounds, and Quadratic-Residue Sieve (for SaturationN.lean)
# ---------------------------------------------------------------------------

def _polymul(P: List[int], Q: List[int]) -> List[int]:
    out = [0] * (len(P) + len(Q) - 1)
    for i, x in enumerate(P):
        for j, y in enumerate(Q):
            out[i + j] += x * y
    return out


def _sub_neg(Q: List[int]) -> List[int]:
    return [Q[i] * ((-1) ** (4 - i)) for i in range(5)]


def _sub_shift(Q: List[int], sp: int) -> List[int]:
    out = [0] * 5
    for i in range(5):
        for k in range(5 - i):
            out[i + k] += Q[i] * math.comb(4 - i, k) * (sp ** k)
    return out


def _sub_mid(Q: List[int], sp: int) -> List[int]:
    # a = s, sp*b = s + t, multiplied by sp^4
    out = [0] * 5
    for i in range(5):
        for k in range(i + 1):
            out[k] += Q[i] * math.comb(i, k) * (sp ** (4 - i))
    return out


def compute_dup_bounds(ainvs: Tuple[int, int, int, int, int]) -> Dict:
    """Compute exact DupBounds (eps, n0, K, sp, cofactors, Bernstein forms) for an integral model."""
    b2, b4, b6, b8 = binv(ainvs)
    F = [1, 0, -b4, -2 * b6, -b8]
    G = [0, 4, b2, 2 * b4, b6]
    # Cofactors: A F + B G = eps a^7, A' F + B' G = eps b^7
    unit = lambda i: [1 if j == i else 0 for j in range(4)]
    cols = [_polymul(unit(i), F) for i in range(4)] + [_polymul(unit(i), G) for i in range(4)]
    M = [[cols[c][r] for c in range(8)] for r in range(8)]
    sa = solve_exact_lin(M, [1, 0, 0, 0, 0, 0, 0, 0])
    sb = solve_exact_lin(M, [0, 0, 0, 0, 0, 0, 0, 1])
    assert sa is not None and sb is not None
    eps = sa[0] * sb[0] // math.gcd(sa[0], sb[0])
    mul_a = eps // sa[0]
    mul_b = eps // sb[0]
    va = [x * mul_a for x in sa[1]]
    vb = [x * mul_b for x in sb[1]]
    A1, B1 = va[:4], va[4:]
    A2, B2 = vb[:4], vb[4:]
    assert [x + y for x, y in zip(_polymul(A1, F), _polymul(B1, G))] == [eps] + [0] * 7
    assert [x + y for x, y in zip(_polymul(A2, F), _polymul(B2, G))] == [0] * 7 + [eps]

    K = max(sum(abs(x) for x in F), sum(abs(x) for x in G))

    # Find split point sp >= 1 and smallest integer n0 >= 2 such that:
    # For a <= 0 (a = -s): n0 * F - (a^4 + b^4) has >=0 coeffs (OR n0 * (-G) - (a^4 + b^4) >= 0 on some subinterval)
    # Wait: follow height_bound_11a1_fields.py! Try intervals:
    #   Case 1 (standard, like M_D): sp1 <= 0 <= sp2:
    #     a <= sp1 * b: n0 * F - a^4 - b^4 >= 0  (a = sp1*b - s)
    #     sp1 * b <= a <= sp2 * b: n0 * (-G or +G) - a^4 - b^4 >= 0
    #     a >= sp2 * b: n0 * F - a^4 - b^4 >= 0  (a = sp2*b + s)
    # Wait: even simpler! Check multiple breakpoints (e.g., cover R by k intervals where on each interval
    # either n0 * F >= a^4 + b^4, n0 * (-F) >= a^4 + b^4, n0 * G >= a^4 + b^4, or n0 * (-G) >= a^4 + b^4!).
    # Because F(a, b) and G(a, b) have NO common real root, max(|F|, |G|) > 0 on the compact circle a^2+b^2=1!
    # Check standard 3-interval split (-inf, p1], [p1, p2], [p2, +inf) with integer p1 <= p2,
    # or general rational/integer breakpoints!
    ab4 = [1, 0, 0, 0, 1]

    def poly_in_s_t(Q: List[int], p: Fraction, q: Fraction) -> List[Fraction]:
        # Substitute a = p * s + q * t, b = s + t (with s, t >= 0 => a/b in [p, q])!
        # Homogeneous degree 4 in (s, t)!
        # Q(p s + q t, s + t) = sum_{i=0}^4 Q[i] (p s + q t)^{4-i} (s + t)^i
        def pm(A, B):
            res = [Fraction(0)] * (len(A) + len(B) - 1)
            for ia, va in enumerate(A):
                for ib, vb in enumerate(B):
                    res[ia + ib] += va * vb
            return res

        def pp(A, e):
            res = [Fraction(1)]
            for _ in range(e):
                res = pm(res, A)
            return res

        out = [Fraction(0)] * 5
        for i in range(5):
            term = pm(pp([p, q], 4 - i), pp([Fraction(1), Fraction(1)], i))
            for k in range(5):
                out[k] += Q[i] * term[k]
        return out

    def poly_ray_hi(Q: List[int], p: Fraction) -> List[Fraction]:
        # a = s + p * b (s >= 0, b >= 0 => a >= p * b)
        out = [Fraction(0)] * 5
        for i in range(5):
            for k in range(5 - i):
                out[i + k] += Q[i] * math.comb(4 - i, k) * (p ** k)
        return out

    def poly_ray_lo(Q: List[int], p: Fraction) -> List[Fraction]:
        # a = p * b - s (s >= 0, b >= 0 => a <= p * b)
        out = [Fraction(0)] * 5
        for i in range(5):
            for k in range(5 - i):
                out[i + k] += Q[i] * math.comb(4 - i, k) * (p ** k) * ((-1) ** (4 - i - k))
        return out

    def min_n_for(Q_coeffs: List[Fraction], ab4_coeffs: List[Fraction]) -> Optional[int]:
        # Need n * Q_coeffs[k] >= ab4_coeffs[k] for all k=0..4
        n_req = 1
        for qc, rc in zip(Q_coeffs, ab4_coeffs):
            if qc < 0:
                return None
            if qc == 0:
                if rc > 0:
                    return None
            else:
                if rc > 0:
                    val = rc / qc
                    c_int = int(val)
                    if c_int < val:
                        c_int += 1
                    n_req = max(n_req, c_int)
        return n_req

    # Find real roots of F(t, 1) and G(t, 1) to place breakpoints cleanly!
    polyF = pari(f"t^4 + ({F[2]})*t^2 + ({F[3]})*t + ({F[4]})")
    polyG = pari(f"4*t^3 + ({G[2]})*t^2 + ({G[3]})*t + ({G[4]})")
    roots = []
    for pr in list(pari.polroots(polyF)) + list(pari.polroots(polyG)):
        if abs(float(pr.imag())) < 1e-8:
            roots.append(float(pr.real()))
    # Build candidate breakpoint grid around roots (integers / half-integers)
    r_lo = math.floor(min(roots)) - 2 if roots else -2
    r_hi = math.ceil(max(roots)) + 2 if roots else 2

    # Build a small sorted partition of [r_lo, r_hi] using adaptive bisection until every subinterval
    # has a sign-definite choice among (+F, -F, +G, -G) with positive Bernstein coeffs!
    def best_choice_interval(p: Fraction, q: Fraction) -> Optional[Tuple[str, int, List[Fraction]]]:
        ab = poly_in_s_t(ab4, p, q)
        best = None
        for tag, Q in [("F", F), ("-F", [-x for x in F]), ("G", G), ("-G", [-x for x in G])]:
            qc = poly_in_s_t(Q, p, q)
            n = min_n_for(qc, ab)
            if n is not None and (best is None or n < best[1]):
                best = (tag, n, [n * qc[k] - ab[k] for k in range(5)])
        return best

    def best_choice_ray(p: Fraction, hi: bool) -> Optional[Tuple[str, int, List[Fraction]]]:
        fn = poly_ray_hi if hi else poly_ray_lo
        ab = fn(ab4, p)
        qc = fn(F, p)
        n = min_n_for(qc, ab)
        if n is None:
            return None
        return ("F", n, [n * qc[k] - ab[k] for k in range(5)])

    # Expand outer rays until both rays succeed with small n
    lo_pt = Fraction(r_lo)
    while best_choice_ray(lo_pt, False) is None:
        lo_pt -= 2
    hi_pt = Fraction(r_hi)
    while best_choice_ray(hi_pt, True) is None:
        hi_pt += 2
    # Also tighten lo_pt/hi_pt slightly to keep n small
    ray_lo = best_choice_ray(lo_pt, False)
    ray_hi = best_choice_ray(hi_pt, True)
    assert ray_lo is not None and ray_hi is not None

    # Recursively bisect [lo_pt, hi_pt]
    pieces = []

    def cover(p: Fraction, q: Fraction, depth: int = 0):
        ch = best_choice_interval(p, q)
        if ch is not None and (ch[1] <= 50000 or depth >= 8):
            pieces.append((p, q, ch[0], ch[1]))
            return
        mid = (p + q) / 2
        cover(p, mid, depth + 1)
        cover(mid, q, depth + 1)

    cover(lo_pt, hi_pt)
    n0 = max([ray_lo[1], ray_hi[1]] + [pc[3] for pc in pieces])

    # Recompute exact nonnegative Bernstein coeffs at n0 for every piece (and verify!)
    cert_pieces = []
    # Ray lo: a <= lo_pt * b
    ab_lo = poly_ray_lo(ab4, lo_pt)
    q_lo = poly_ray_lo(F, lo_pt)
    c_lo = [n0 * q_lo[k] - ab_lo[k] for k in range(5)]
    assert all(x >= 0 for x in c_lo)
    cert_pieces.append(("ray_lo", lo_pt, lo_pt, "F", c_lo))

    for p, q, tag, _ in pieces:
        Q = {"F": F, "-F": [-x for x in F], "G": G, "-G": [-x for x in G]}[tag]
        ab = poly_in_s_t(ab4, p, q)
        qc = poly_in_s_t(Q, p, q)
        cc = [n0 * qc[k] - ab[k] for k in range(5)]
        assert all(x >= 0 for x in cc)
        cert_pieces.append(("seg", p, q, tag, cc))

    ab_hi = poly_ray_hi(ab4, hi_pt)
    q_hi = poly_ray_hi(F, hi_pt)
    c_hi = [n0 * q_hi[k] - ab_hi[k] for k in range(5)]
    assert all(x >= 0 for x in c_hi)
    cert_pieces.append(("ray_hi", hi_pt, hi_pt, "F", c_hi))

    return {
        "F": F,
        "G": G,
        "eps": eps,
        "n0": n0,
        "K": K,
        "A1": A1,
        "B1": B1,
        "A2": A2,
        "B2": B2,
        "pieces": cert_pieces,
    }


def ell_add_Q(ainvs: Tuple[int, int, int, int, int], P, Q):
    a1, a2, a3, a4, a6 = ainvs
    if P is None:
        return Q, None
    if Q is None:
        return P, None
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None, None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam * (x3 - x1) + y1) - a1 * x3 - a3
    return (x3, y3), lam


def ell_neg_Q(ainvs: Tuple[int, int, int, int, int], P):
    if P is None:
        return None
    a1, _, a3, _, _ = ainvs
    return (P[0], -P[1] - a1 * P[0] - a3)


def pt_height_Q(P) -> int:
    if P is None:
        return 1
    x = P[0]
    return max(abs(x.numerator), x.denominator)


def is_square_mod(v: int, m: int) -> bool:
    v %= m
    return any((x * x) % m == v for x in range(m))


def qr_sieve_survivors(cubic_coeffs: Tuple[int, int, int, int], lo: int, hi: int) -> List[int]:
    """Return all integers x in [lo, hi] where c3 x^3 + c2 x^2 + c1 x + c0 is a square mod all SIEVE_MODS."""
    c3, c2, c1, c0 = cubic_coeffs
    sq_sets = {m: {(x * x) % m for x in range(m)} for m in SIEVE_MODS}
    out = []
    for x in range(lo, hi + 1):
        val = ((c3 * x + c2) * x + c1) * x + c0
        if val < 0:
            continue
        ok = True
        for m in SIEVE_MODS:
            if (val % m) not in sq_sets[m]:
                ok = False
                break
        if ok:
            out.append(x)
    return out


def solve_saturation_data(spec: CurveSpec, cm: Dict, cm14: Dict, verbose: bool = False) -> Dict:
    """Compute minimal twist Et, VariableChange from quadTwist(W, D_twist), minus-part relation,
    DupBounds, height bound B, and quadratic-residue sieve survivors!
    """
    # quadTwist(W, d_tw) in TauTrack/HeegnerBridge/BaseOne/QuadTwist.lean:
    # Let's match the EXACT definition of quadTwist W d:
    #   quadTwist W d := ⟨0, d * W.b₂, 0, 8 * d^2 * W.b₄, 16 * d^3 * W.b₆⟩  (y^2 = x^3 + d b2 x^2 + 8 d^2 b4 x + 16 d^3 b6)!
    # With quadTwistEquiv: (x, y) on W(K) maps to (4 * d * x, 4 * d * sqrt(d) * (2 y + a1 x + a3)) on quadTwist W d(K)!
    d_tw = -2 if spec.cm_field == "Kneg2" else -7
    b2, b4, b6, _ = binv(spec.work_ainvs)
    a1, a2, a3, a4, a6 = spec.work_ainvs
    qt_ainvs = (0, d_tw * b2, 0, 8 * d_tw * d_tw * b4, 16 * (d_tw ** 3) * b6)

    # Compute minus part yK - conj(yK) on W(K)!
    d_K, t_K = cm["d_K"], cm["t_K"]
    xK, yK = cm14["xK"], cm14["yK"]
    # conj(a + b w): for Kneg2 (a, -b); for Kneg7 (a + b, -b)
    xKc = (xK[0] + t_K * xK[1], -xK[1])
    yKc = (yK[0] + t_K * yK[1], -yK[1])
    # Negate conj(yK): (xKc, -yKc - a1 xKc - a3)
    yKc_neg = (-yKc[0] - a1 * xKc[0] - a3, -yKc[1] - a1 * xKc[1])

    def add_K(P, Q):
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if y1[0] + y2[0] + a1 * x2[0] + a3 == 0 and y1[1] + y2[1] + a1 * x2[1] == 0:
                return None
            x1_2 = quad_mul(x1, x1, d_K, t_K)
            num = (3 * x1_2[0] + 2 * a2 * x1[0] + a4 - a1 * y1[0], 3 * x1_2[1] + 2 * a2 * x1[1] - a1 * y1[1])
            den = (2 * y1[0] + a1 * x1[0] + a3, 2 * y1[1] + a1 * x1[1])
        else:
            num = (y2[0] - y1[0], y2[1] - y1[1])
            den = (x2[0] - x1[0], x2[1] - x1[1])
        lam = quad_mul(num, quad_inv(den, d_K, t_K), d_K, t_K)
        lam2 = quad_mul(lam, lam, d_K, t_K)
        x3 = (lam2[0] + a1 * lam[0] - a2 - x1[0] - x2[0], lam2[1] + a1 * lam[1] - x1[1] - x2[1])
        dx = (x3[0] - x1[0], x3[1] - x1[1])
        ldx = quad_mul(lam, dx, d_K, t_K)
        y3 = (-(ldx[0] + y1[0]) - a1 * x3[0] - a3, -(ldx[1] + y1[1]) - a1 * x3[1])
        return (x3, y3)

    minus_K = add_K((xK, yK), (xKc, yKc_neg))
    assert minus_K is not None
    xm, ym = minus_K
    # Check xm is rational and 2*ym + a1*xm + a3 is a rational multiple of sqrt(d_tw)!
    assert xm[1] == 0, f"Minus part x not rational: {xm}"
    # In Kneg2: sqrt(-2) = (0, 1). In Kneg7: sqrt(-7) = (-1, 2) = 2*w - 1!
    Y_minus = (2 * ym[0] + a1 * xm[0] + a3, 2 * ym[1] + a1 * xm[1])
    if spec.cm_field == "Kneg2":
        assert Y_minus[0] == 0
        s_coeff = Y_minus[1]
    else:
        assert Y_minus[1] == -2 * Y_minus[0]
        s_coeff = Y_minus[1] / 2
    # Image on quadTwist(W, d_tw)(Q): (4*d_tw*xm, 4*d_tw^2*s_coeff)!
    # Wait: check QuadTwist.lean sign! (x, y) -> (4*d*x, 4*d*sqrt(d)*(2y + a1 x + a3))
    # Since (2y + a1 x + a3) = s_coeff * sqrt(d), sqrt(d)*(2y + a1 x + a3) = d * s_coeff!
    # So P_qt = (4 * d_tw * xm[0], 4 * d_tw * d_tw * s_coeff)
    P_qt = (4 * d_tw * xm[0], 4 * d_tw * d_tw * s_coeff)
    assert P_qt[1] ** 2 == P_qt[0] ** 3 + qt_ainvs[1] * P_qt[0] ** 2 + qt_ainvs[3] * P_qt[0] + qt_ainvs[4]

    # Compute minimal integral model Emin of qt_ainvs using PARI ellminimalmodel!
    E_qt = pari.ellinit(list(qt_ainvs))
    E_min_raw = pari.ellminimalmodel(E_qt)
    Emin_ainvs = tuple(int(E_min_raw[i]) for i in range(5))
    # Find VariableChange C = (u, r, s, t) with C • qt_ainvs = Emin_ainvs (using PARI ellisisom)!
    isom = pari.ellisisom(E_qt, E_min_raw)
    # In PARI, ellisisom(E1, E2) returns [u, r, s, t] such that x1 = u^2 x2 + r, y1 = u^3 y2 + s u^2 x2 + t
    # which matches Mathlib's C • E1 = E2! Verify!
    vc_u = Fraction(str(isom[0]))
    vc_r = Fraction(str(isom[1]))
    vc_s = Fraction(str(isom[2]))
    vc_t = Fraction(str(isom[3]))
    # Map P_qt to Emin via inverse of (x2 -> u^2 x2 + r, y2 -> u^3 y2 + s u^2 x2 + t):
    P_min_x = (P_qt[0] - vc_r) / (vc_u ** 2)
    P_min_y = (P_qt[1] - vc_s * (vc_u ** 2) * P_min_x - vc_t) / (vc_u ** 3)
    P_min = (P_min_x, P_min_y)
    # Verify on Emin
    ma1, ma2, ma3, ma4, ma6 = Emin_ainvs
    assert (
        P_min_y ** 2 + ma1 * P_min_x * P_min_y + ma3 * P_min_y
        == P_min_x ** 3 + ma2 * P_min_x ** 2 + ma4 * P_min_x + ma6
    )

    # Find generator G_min on Emin via PARI ellheegner!
    E_min = pari.ellinit(list(Emin_ainvs))
    G_pari = pari.ellheegner(E_min)
    G_min = (Fraction(str(G_pari[0])), Fraction(str(G_pari[1])))

    # Find exact torsion subgroup of Emin(Q)
    tors = pari.elltors(E_min)
    tors_ord = int(tors[0])
    tors_pts = [None]
    if tors_ord == 2:
        tgen = tors[2][0]
        T2 = (Fraction(str(tgen[0])), Fraction(str(tgen[1])))
        tors_pts.append(T2)
    else:
        assert tors_ord == 1, f"Unexpected twist torsion order {tors_ord} on {spec.label}"
        T2 = None

    # Express P_min = k_mult * G_min + eps_T * T2 (with k_mult in {-2, -1, 1, 2})
    rel_found = None
    for k_mult in (1, -1, 2, -2):
        # Compute k_mult * G_min
        if abs(k_mult) == 1:
            kG = G_min if k_mult == 1 else ell_neg_Q(Emin_ainvs, G_min)
        else:
            twoG, _ = ell_add_Q(Emin_ainvs, G_min, G_min)
            kG = twoG if k_mult == 2 else ell_neg_Q(Emin_ainvs, twoG)
        for has_t2, tp in enumerate(tors_pts):
            cand, _ = ell_add_Q(Emin_ainvs, kG, tp)
            if cand == P_min:
                rel_found = (k_mult, has_t2)
                break
        if rel_found is not None:
            break
    assert rel_found is not None, f"Could not relate P_min={P_min} to G_min={G_min} on {spec.label}"
    k_mult, has_t2 = rel_found
    if k_mult < 0:
        G_min = ell_neg_Q(Emin_ainvs, G_min)
        k_mult = -k_mult

    # Compute 2 * G_min and DupBounds on Emin_ainvs
    twoG_min, lam_2G = ell_add_Q(Emin_ainvs, G_min, G_min)
    H_2G = pt_height_Q(twoG_min)
    dup = compute_dup_bounds(Emin_ainvs)
    # Height bound for n >= 3: ptHeight(R)^(12*9) <= H(2G)^3 * K * (n0 * eps)^(4*9)
    # i.e. ptHeight(R)^108 <= H(2G)^3 * K * (n0 * eps)^36
    rhs_108 = (H_2G ** 3) * dup["K"] * ((dup["n0"] * dup["eps"]) ** 36)
    B_height, _ = integer_nthroot(rhs_108, 108)
    assert (B_height + 1) ** 108 > rhs_108

    # Check if G_min is integral or has denominator q^2 (like 89b1 with q = 3)!
    gx_den = G_min[0].denominator
    q_den = math.isqrt(gx_den)
    assert q_den * q_den == gx_den

    # Cubic for sieve: 4 x^3 + mb2 x^2 + 2 mb4 x + mb6 = (2 y + ma1 x + ma3)^2
    mb2, mb4, mb6, _ = binv(Emin_ainvs)
    if ma1 == 0 and ma3 == 0:
        cub_int = (1, ma2, ma4, ma6)
    else:
        cub_int = (4, mb2, 2 * mb4, mb6)
    # Lower real root of cubic
    c3, c2, c1, c0 = cub_int
    r_cub = pari.polroots(pari(f"{c3}*x^3 + ({c2})*x^2 + ({c1})*x + ({c0})"))
    min_r = min(float(r.real()) for r in r_cub if abs(float(r.imag())) < 1e-8)
    sieve_lo = max(-B_height, math.floor(min_r))
    surv_int = qr_sieve_survivors(cub_int, sieve_lo, B_height)

    surv_scaled = None
    if q_den > 1:
        assert ma1 == 0 and ma3 == 0, "ScaledIntegralDescent expects short model a1=a3=0"
        cub_sc = (1, (q_den ** 2) * ma2, (q_den ** 4) * ma4, (q_den ** 6) * ma6)
        r_sc = pari.polroots(pari(f"x^3 + ({cub_sc[1]})*x^2 + ({cub_sc[2]})*x + ({cub_sc[3]})"))
        min_r_sc = min(float(r.real()) for r in r_sc if abs(float(r.imag())) < 1e-8)
        sc_lo = max(-B_height, math.floor(min_r_sc))
        surv_scaled = [x for x in qr_sieve_survivors(cub_sc, sc_lo, B_height) if x % q_den != 0]
    else:
        sc_lo = None

    # Find good primes for torsion bound on Emin
    disc_min = curve_invariants(Emin_ainvs)["disc"]
    tors_primes = []
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        if disc_min % p == 0:
            continue
        cnt = 1 + sum(
            1
            for x in range(p)
            for y in range(p)
            if (y * y + ma1 * x * y + ma3 * y - (x ** 3 + ma2 * x * x + ma4 * x + ma6)) % p == 0
        )
        tors_primes.append((p, cnt))

    if verbose:
        print(
            f"  Twist Emin={Emin_ainvs}, tors={tors_ord}, P_min={k_mult}*G + {has_t2}*T2, "
            f"G={G_min}, q_den={q_den}, B_height={B_height}, "
            f"surv_int={surv_int}, surv_scaled={surv_scaled}"
        )

    return {
        "d_tw": d_tw,
        "qt_ainvs": qt_ainvs,
        "Emin_ainvs": Emin_ainvs,
        "vc": (vc_u, vc_r, vc_s, vc_t),
        "P_qt": P_qt,
        "P_min": P_min,
        "G_min": G_min,
        "twoG_min": twoG_min,
        "lam_2G": lam_2G,
        "T2": T2,
        "tors_ord": tors_ord,
        "k_mult": k_mult,
        "has_t2": has_t2,
        "q_den": q_den,
        "dup": dup,
        "B_height": B_height,
        "cub_int": cub_int,
        "sieve_lo": sieve_lo,
        "surv_int": surv_int,
        "sc_lo": sc_lo,
        "surv_scaled": surv_scaled,
        "tors_primes": tors_primes,
    }


# ---------------------------------------------------------------------------
# Lean formatting helpers
# ---------------------------------------------------------------------------

def fmt_list_nat(xs: Sequence[int], per_line: int = 18, indent: str = "    ") -> str:
    lines = []
    for i in range(0, len(xs), per_line):
        lines.append(indent + ", ".join(str(x) for x in xs[i : i + per_line]))
    return "[\n" + ",\n".join(lines) + "]"


def fmt_list_int(xs: Sequence[int], per_line: int = 16, indent: str = "    ") -> str:
    lines = []
    for i in range(0, len(xs), per_line):
        lines.append(indent + ", ".join(str(x) for x in xs[i : i + per_line]))
    return "[\n" + ",\n".join(lines) + "]"


def fmt_rat_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator})" if q.numerator < 0 else str(q.numerator)
    return f"({q.numerator} / {q.denominator})"
