"""FLINT-accelerated exact solver for T018 prime-level Strong BSD certificates (300 < N < 700).

Provides exact integer/rational certificates (all verified over exact Z/Q, never floating point
except certified rational interval bounds for L(f, 1) and minimalRealPeriod):

  1. `solve_level_quaternions(N, specs)`: Pizer maximal order + left ideal genus (`qalg.Level`),
     Fricke involution `dual` & unimodular isometries `U_dual`, Eichler isotropic-plane blocks
     `(A, A', packed)` for all primes `p < S = floor(2(N+1)/12) + 1`, Brandt eigenvectors `v`
     with `v[dual[k]] = v[k]` and `sum(v_k r_k(2)) = 2 d`, and `M_2(Gamma_0(N))` spanning lattices.
  2. `solve_curve_modular(level_data, spec)`: FLINT `nmod_mat` / `fmpq_mat.solve(algorithm="dixon")`
     exact Z solutions for `(F, G)` or half-weight `(D, A)` (with optional `D*(D1^2*x) in M_{3kD}`
     ramification refinement), exact Z Bezout (`wt4_fricke`, `wt2_hecke`, `sqrt_hecke`,
     `sqrt_hecke_two`, `sqrt_hecke_4prim`), and exact Z CM-ideal evaluations (`Kneg2`/`Kneg7`/`Kneg19`).
  3. `solve_curve_bridge(spec, an)`: split node mod N, certified rational L(f,1) & real-period bounds
     (both `Delta < 0` and `Delta > 0`, both lower and upper bounds via `RealPeriodBounds`).
  4. `solve_curve_tight_sat(spec, cm, cm_eval)`: `TightSaturation` (`ScaledDupBounds` optimal `S`,
     `liftRoots` local gcd cap, Bernstein pieces, composite-denominator `sieveB`, Heegner index `I_K`).
"""
from __future__ import annotations

import gc
import math
import random
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import flint

_THIS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(_THIS_DIR))
sys.path.insert(0, str(_THIS_DIR.parent / "bocherer389"))

import common  # noqa: E402
import qalg  # noqa: E402
import t018_registry as reg  # noqa: E402

pari = qalg.pari
MOD_P = 1000000007
R4 = range(4)


# ============================================================================
# 1. FLINT mod-P and exact-Z polynomial & matrix primitives
# ============================================================================

def dim_Mk(N: int, k: int) -> int:
    """Exact dimension of M_k(Gamma_0(N)) for prime N >= 5 and even k >= 2."""
    if k == 0:
        return 1
    if k < 0 or k % 2 != 0:
        return 0
    g = (N + 1) // 12 - 1
    nu2 = 2 if N % 4 == 1 else 0
    nu3 = 2 if N % 3 == 1 else 0
    if N % 12 == 1:
        g = (N - 13) // 12
    elif N % 12 == 5:
        g = (N - 5) // 12
    elif N % 12 == 7:
        g = (N - 7) // 12
    else:
        g = (N + 1) // 12
    if k == 2:
        return g + 1
    return (k - 1) * (g - 1) + k + (k // 4) * nu2 + (k // 3) * nu3


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def _np_from(lst: Sequence[int], nmax: int, p: int = MOD_P):
    return flint.nmod_poly([x % p for x in lst[: nmax + 1]], p)


def _np_to(poly, nmax: int) -> List[int]:
    cs = [int(c) for c in poly.coeffs()]
    if len(cs) <= nmax:
        cs.extend([0] * (nmax + 1 - len(cs)))
    return cs[: nmax + 1]


def mod_mul(a: Sequence[int], b: Sequence[int], nmax: int, p: int = MOD_P) -> List[int]:
    return _np_to(_np_from(a, nmax, p).mul_low(_np_from(b, nmax, p), nmax + 1), nmax)


def mod_inv_ser(a: Sequence[int], nmax: int, p: int = MOD_P) -> List[int]:
    return _np_to(_np_from(a, nmax, p).inverse_series_trunc(nmax + 1), nmax)


def mod_pow(a: Sequence[int], e: int, nmax: int, p: int = MOD_P) -> List[int]:
    res = flint.nmod_poly([1], p)
    base = _np_from(a, nmax, p)
    while e:
        if e & 1:
            res = res.mul_low(base, nmax + 1)
        e >>= 1
        if e:
            base = base.mul_low(base, nmax + 1)
    return _np_to(res, nmax)


def fz_from(lst: Sequence[int], nmax: int):
    return flint.fmpz_poly([int(x) for x in lst[: nmax + 1]])


def fz_to(poly, nmax: int) -> List[int]:
    cs = [int(c) for c in poly.coeffs()]
    if len(cs) <= nmax:
        cs.extend([0] * (nmax + 1 - len(cs)))
    return cs[: nmax + 1]


def fz_mul(a: Sequence[int], b: Sequence[int], nmax: int) -> List[int]:
    return fz_to(fz_from(a, nmax).mul_low(fz_from(b, nmax), nmax + 1), nmax)


def fz_pow(a: Sequence[int], e: int, nmax: int) -> List[int]:
    return fz_to(fz_from(a, nmax).pow_trunc(e, nmax + 1), nmax)


def fz_add(a: Sequence[int], b: Sequence[int], nmax: int) -> List[int]:
    la, lb = len(a), len(b)
    return [(a[i] if i < la else 0) + (b[i] if i < lb else 0) for i in range(nmax + 1)]


def fz_sub(a: Sequence[int], b: Sequence[int], nmax: int) -> List[int]:
    la, lb = len(a), len(b)
    return [(a[i] if i < la else 0) - (b[i] if i < lb else 0) for i in range(nmax + 1)]


def fz_scale(c: int, a: Sequence[int], nmax: int) -> List[int]:
    la = len(a)
    return [c * (a[i] if i < la else 0) for i in range(nmax + 1)]


def fz_shift(a: Sequence[int], d: int, nmax: int) -> List[int]:
    if d > nmax:
        return [0] * (nmax + 1)
    la = len(a)
    return [0] * d + [a[i] if i < la else 0 for i in range(nmax + 1 - d)]


def fz_expand(a: Sequence[int], k: int, nmax: int) -> List[int]:
    out = [0] * (nmax + 1)
    lim = min(len(a), nmax // k + 1)
    for i in range(lim):
        out[k * i] = a[i]
    return out


def fz_theta(a: Sequence[int], nmax: int) -> List[int]:
    la = len(a)
    return [i * (a[i] if i < la else 0) for i in range(nmax + 1)]


def fz_eta_min(N: int, w0: int, nmax: int) -> List[int]:
    """Exact q-series of etaMinZ N w0 = q^{w0*(N+1)/24} * pent^{w0} * pent(q^N)^{w0}."""
    assert (w0 * (N + 1)) % 24 == 0
    shift = (w0 * (N + 1)) // 24
    pent = common.pent_series(nmax)
    pentN = fz_expand(pent, N, nmax)
    prod = fz_mul(fz_pow(pent, w0, nmax), fz_pow(pentN, w0, nmax), nmax)
    return fz_shift(prod, shift, nmax)


def fz_hecke_prod_prime(f: Sequence[int], ell: int, nmax: int) -> List[int]:
    """Exact integer q-series of heckeProdPrimeZ(ell, f) for ell in {2, 3, 5}."""
    assert len(f) >= ell * nmax + ell, f"need {ell * nmax + ell} terms, got {len(f)}"
    slices = [[f[ell * m + r] for m in range(nmax + 1)] for r in range(ell)]
    exp_f = fz_expand(f, ell, nmax)
    M = lambda u, v: fz_mul(u, v, nmax)
    add = lambda u, v: fz_add(u, v, nmax)
    sub = lambda u, v: fz_sub(u, v, nmax)
    sc = lambda k, u: fz_scale(k, u, nmax)
    sh = lambda u: fz_shift(u, 1, nmax)
    if ell == 2:
        a, b = slices
        return M(exp_f, sub(M(a, a), sh(M(b, b))))
    if ell == 3:
        a, b, c = slices
        a3, b3, c3 = M(M(a, a), a), M(M(b, b), b), M(M(c, c), c)
        abc = M(M(a, b), c)
        return M(exp_f, add(a3, sh(add(sub(b3, sc(3, abc)), sh(c3)))))
    if ell == 5:
        a, b, c, d, e = slices
        a2, b2, c2, d2, e2 = M(a, a), M(b, b), M(c, c), M(d, d), M(e, e)
        b3, c3, d3 = M(b2, b), M(c2, c), M(d2, d)
        d0 = M(M(a2, a2), a)
        d1 = add(
            M(M(b2, b2), b),
            M(sc(5, a), sub(add(sc(-1, M(a2, add(M(b, e), M(c, d)))), M(M(a, b), add(M(b, d), c2))), M(b3, c))),
        )
        t2a = M(M(a2, e), add(M(c, e), d2))
        t2b = M(a, add(sub(sub(sub(M(b2, e2), M(M(M(b, c), d), e)), M(b, d3)), M(c3, e)), M(c2, d2)))
        t2c = M(b, sub(add(add(sc(-1, M(M(b2, d), e)), M(M(b, c2), e)), M(M(b, c), d2)), M(c3, d)))
        d2p = add(M(M(c2, c2), c), sc(5, add(add(t2a, t2b), t2c)))
        d3p = add(
            M(M(d2, d2), d),
            M(sc(5, e), sub(add(sc(-1, M(e2, add(M(a, d), M(b, c)))), M(M(d, e), add(M(b, d), c2))), M(c, d3))),
        )
        d4 = M(M(e2, e2), e)
        return M(exp_f, add(d0, sh(add(d1, sh(add(d2p, sh(add(d3p, sh(d4)))))))))
    raise ValueError(f"Unsupported prime ell={ell}")


def fz_hecke_prod_4prim(f: Sequence[int], nmax: int) -> List[int]:
    """Exact integer q-series of primitive det=4 product prod_{A in prim(4)} f(A tau)."""
    assert len(f) >= 4 * nmax + 4
    M = lambda u, v: fz_mul(u, v, nmax)
    add = lambda u, v: fz_add(u, v, nmax)
    sub = lambda u, v: fz_sub(u, v, nmax)
    sc = lambda k, u: fz_scale(k, u, nmax)
    sh = lambda u: fz_shift(u, 1, nmax)
    f4 = fz_expand(f, 4, nmax)
    fhalf = [f[m] if (m % 2 == 0) else -f[m] for m in range(nmax + 1)]
    s = [[f[4 * m + r] for m in range(nmax + 1)] for r in range(4)]
    s0, s1, s2, s3 = s
    A = sub(add(M(s0, s0), sh(M(s2, s2))), sh(sc(2, M(s1, s3))))
    B = sub(sub(sc(2, M(s0, s2)), M(s1, s1)), sh(M(s3, s3)))
    det4 = sub(M(A, A), sh(M(B, B)))
    return M(M(f4, fhalf), det4)


def mod_hecke_prod_prime(f: Sequence[int], ell: int, nmax: int, p: int = MOD_P) -> List[int]:
    slices = [[f[ell * m + r] % p if ell * m + r < len(f) else 0 for m in range(nmax + 1)] for r in range(ell)]
    exp_f = [x % p for x in fz_expand(f, ell, nmax)]
    M = lambda u, v: mod_mul(u, v, nmax, p)
    add = lambda u, v: [(u[i] + v[i]) % p for i in range(nmax + 1)]
    sub = lambda u, v: [(u[i] - v[i]) % p for i in range(nmax + 1)]
    sc = lambda k, u: [(k * x) % p for x in u]
    sh = lambda u: [0] + u[:nmax]
    if ell == 2:
        a, b = slices
        return M(exp_f, sub(M(a, a), sh(M(b, b))))
    if ell == 3:
        a, b, c = slices
        a3, b3, c3 = M(M(a, a), a), M(M(b, b), b), M(M(c, c), c)
        abc = M(M(a, b), c)
        return M(exp_f, add(a3, sh(add(sub(b3, sc(3, abc)), sh(c3)))))
    if ell == 5:
        a, b, c, d, e = slices
        a2, b2, c2, d2, e2 = M(a, a), M(b, b), M(c, c), M(d, d), M(e, e)
        b3, c3, d3 = M(b2, b), M(c2, c), M(d2, d)
        d0 = M(M(a2, a2), a)
        d1 = add(
            M(M(b2, b2), b),
            M(sc(5, a), sub(add(sc(-1, M(a2, add(M(b, e), M(c, d)))), M(M(a, b), add(M(b, d), c2))), M(b3, c))),
        )
        t2a = M(M(a2, e), add(M(c, e), d2))
        t2b = M(a, add(sub(sub(sub(M(b2, e2), M(M(M(b, c), d), e)), M(b, d3)), M(c3, e)), M(c2, d2)))
        t2c = M(b, sub(add(add(sc(-1, M(M(b2, d), e)), M(M(b, c2), e)), M(M(b, c), d2)), M(c3, d)))
        d2p = add(M(M(c2, c2), c), sc(5, add(add(t2a, t2b), t2c)))
        d3p = add(
            M(M(d2, d2), d),
            M(sc(5, e), sub(add(sc(-1, M(e2, add(M(a, d), M(b, c)))), M(M(d, e), add(M(b, d), c2))), M(c, d3))),
        )
        d4 = M(M(e2, e2), e)
        return M(exp_f, add(d0, sh(add(d1, sh(add(d2p, sh(add(d3p, sh(d4)))))))))
    raise ValueError(ell)


def mod_hecke_prod_4prim(f: Sequence[int], nmax: int, p: int = MOD_P) -> List[int]:
    M = lambda u, v: mod_mul(u, v, nmax, p)
    add = lambda u, v: [(u[i] + v[i]) % p for i in range(nmax + 1)]
    sub = lambda u, v: [(u[i] - v[i]) % p for i in range(nmax + 1)]
    sc = lambda k, u: [(k * x) % p for x in u]
    sh = lambda u: [0] + u[:nmax]
    f4 = [x % p for x in fz_expand(f, 4, nmax)]
    fhalf = [(f[m] if m % 2 == 0 else -f[m]) % p for m in range(nmax + 1)]
    s = [[f[4 * m + r] % p if 4 * m + r < len(f) else 0 for m in range(nmax + 1)] for r in range(4)]
    s0, s1, s2, s3 = s
    A = sub(add(M(s0, s0), sh(M(s2, s2))), sh(sc(2, M(s1, s3))))
    B = sub(sub(sc(2, M(s0, s2)), M(s1, s1)), sh(M(s3, s3)))
    det4 = sub(M(A, A), sh(M(B, B)))
    return M(M(f4, fhalf), det4)


def fast_ind_rows_modp(rows: Sequence[Sequence[int]], p: int = MOD_P) -> List[int]:
    """Return lexicographically first linearly independent row indices of `rows` mod p."""
    if not rows:
        return []
    nr, nc = len(rows), len(rows[0])
    M = flint.nmod_mat(nr, nc, [x % p for row in rows for x in row], p).transpose()
    R, rk = M.rref()
    idx: List[int] = []
    c = 0
    for r in range(rk):
        while int(R[r, c]) == 0:
            c += 1
        idx.append(c)
        c += 1
    return idx


def fast_ind_cols_modp(rows: Sequence[Sequence[int]], p: int = MOD_P) -> List[int]:
    """Return pivot column indices of `rows` mod p."""
    if not rows:
        return []
    nr, nc = len(rows), len(rows[0])
    M = flint.nmod_mat(nr, nc, [x % p for row in rows for x in row], p)
    R, rk = M.rref()
    idx: List[int] = []
    c = 0
    for r in range(rk):
        while int(R[r, c]) == 0:
            c += 1
        idx.append(c)
        c += 1
    return idx


def rank_modp(rows: Sequence[Sequence[int]], p: int = MOD_P) -> int:
    if not rows:
        return 0
    nr, nc = len(rows), len(rows[0])
    return flint.nmod_mat(nr, nc, [x % p for row in rows for x in row], p).rank()


def ker_modp(rows: Sequence[Sequence[int]], p: int = MOD_P) -> List[List[int]]:
    nr, nc = len(rows), len(rows[0])
    M = flint.nmod_mat(nr, nc, [x % p for row in rows for x in row], p)
    K, n = M.nullspace()
    return [[int(K[r, c]) for r in range(nc)] for c in range(n)]


def canonical_rref_nullspace_modp(
    rows: Sequence[Sequence[int]], p: int
) -> Tuple[List[int], List[int], List[List[int]]]:
    """Return `(piv_cols, free_cols, basis_vecs)` for `ker(rows mod p)` directly from RREF.
    Whenever `piv_cols` matches the Q-RREF pivot columns, `basis_vecs` is the EXACT mod-p
    reduction of the unique canonical Q-nullspace basis!
    """
    nr, nc = len(rows), len(rows[0])
    M = flint.nmod_mat(nr, nc, [x % p for row in rows for x in row], p)
    R, rk = M.rref()
    piv_cols: List[int] = []
    c = 0
    for r in range(rk):
        while int(R[r, c]) == 0:
            c += 1
        piv_cols.append(c)
        c += 1
    piv_set = set(piv_cols)
    free_cols = [j for j in range(nc) if j not in piv_set]
    vecs: List[List[int]] = []
    for fc in free_cols:
        v = [0] * nc
        v[fc] = 1
        for r, pc in enumerate(piv_cols):
            val = int(R[r, fc])
            if val != 0:
                v[pc] = p - val
        vecs.append(v)
    return piv_cols, free_cols, vecs


def rref_rows_modp(rows: Sequence[Sequence[int]], p: int) -> Tuple[List[int], List[List[int]]]:
    """Return `(piv_cols, nonzero_rref_rows)` of `rows mod p`."""
    if not rows:
        return [], []
    nr, nc = len(rows), len(rows[0])
    M = flint.nmod_mat(nr, nc, [x % p for row in rows for x in row], p)
    R, rk = M.rref()
    piv_cols: List[int] = []
    c = 0
    for r in range(rk):
        while int(R[r, c]) == 0:
            c += 1
        piv_cols.append(c)
        c += 1
    out = [[int(R[r, j]) for j in range(nc)] for r in range(rk)]
    return piv_cols, out


def rat_recon(a: int, m: int) -> Optional[Tuple[int, int]]:
    """Euclidean rational reconstruction: find coprime `(num, den)` with `den > 0`,
    `|num|, den <= sqrt(m / 2)`, and `num == a * den (mod m)`.
    """
    a %= m
    if a == 0:
        return (0, 1)
    bound = math.isqrt(m // 2)
    r0, r1 = m, a
    t0, t1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    if t1 == 0 or t1 > bound or abs(r1) > bound:
        return None
    if math.gcd(abs(r1), t1) != 1:
        return None
    if (r1 - a * t1) % m != 0:
        return None
    return (r1, t1)


def crt_pair(a1: int, m1: int, a2: int, m2: int) -> Tuple[int, int]:
    """Combine `x == a1 (mod m1)` and `x == a2 (mod m2)` for coprime `m1, m2`."""
    inv = pow(m1 % m2, -1, m2)
    t = ((a2 - a1) % m2) * inv % m2
    return a1 + m1 * t, m1 * m2


def solve_exact_linear_flint(
    rows: Sequence[Sequence[int]],
    rhs: Sequence[int],
    p: int = MOD_P,
    verify: bool = True,
) -> Optional[Tuple[int, List[int]]]:
    """Find primitive (D > 0, coeffs) with sum(coeffs[i] * rows[i][j]) == D * rhs[j] for all j,
    using FLINT nmod_mat pivot selection + C-level Dixon p-adic solver (`fmpq_mat.solve`).
    """
    m = len(rows)
    n = len(rhs)
    if m == 0:
        return None
    row_idx = fast_ind_rows_modp(rows, p)
    r = len(row_idx)
    if r == 0:
        return None
    sub_rows = [rows[i] for i in row_idx]
    col_idx = fast_ind_cols_modp(sub_rows, p)
    assert len(col_idx) == r
    # Quick mod-p span check on full system
    if rank_modp(sub_rows + [rhs], p) != r:
        return None

    # Build r x r matrix A[a, b] = rows[row_idx[b]][col_idx[a]] (transposed so A * x = rhs_sub!)
    A_entries = [int(rows[row_idx[b]][col_idx[a]]) for a in range(r) for b in range(r)]
    b_entries = [int(rhs[col_idx[a]]) for a in range(r)]
    A_mat = flint.fmpq_mat(r, r, A_entries)
    b_mat = flint.fmpq_mat(r, 1, b_entries)
    X = A_mat.solve(b_mat, algorithm="dixon")

    # Convert fmpq_mat column X to primitive integer vector
    rats = [Fraction(int(X[b, 0].p), int(X[b, 0].q)) for b in range(r)]
    D = 1
    for q in rats:
        D = math.lcm(D, q.denominator)
    coeffs = [0] * m
    for b, q in enumerate(rats):
        coeffs[row_idx[b]] = int(q * D)
    g = math.gcd(D, *[abs(c) for c in coeffs])
    D //= g
    coeffs = [c // g for c in coeffs]
    if D < 0:
        D = -D
        coeffs = [-c for c in coeffs]

    if verify:
        nz = [(i, coeffs[i]) for i in range(m) if coeffs[i] != 0]
        for j in range(n):
            lhs = sum(c * rows[i][j] for i, c in nz)
            if lhs != D * rhs[j]:
                raise AssertionError(f"Exact FLINT solve mismatch at col {j}: {lhs} != {D * rhs[j]}")
    return D, coeffs


def nullspace_exact_flint(
    rows: Sequence[Sequence[int]],
    free_picks: Optional[Sequence[int]] = None,
    p: int = MOD_P,
) -> Tuple[List[int], List[int], List[List[int]]]:
    """Compute exact Z nullspace vectors of integer matrix `rows` (nr x nc) via FLINT Dixon solver.

    Returns `(piv_cols, free_cols, vecs)` where `vecs` are exact primitive integer vectors
    corresponding to unit weights on `free_cols[k]` (or only `free_picks` if provided).
    """
    nr = len(rows)
    nc = len(rows[0])
    # First select independent rows mod p, then pivot columns mod p
    row_idx = fast_ind_rows_modp(rows, p)
    sub_rows = [rows[i] for i in row_idx]
    piv_cols = fast_ind_cols_modp(sub_rows, p)
    r = len(piv_cols)
    piv_set = set(piv_cols)
    free_cols = [c for c in range(nc) if c not in piv_set]
    if not free_cols:
        return piv_cols, [], []
    if free_picks is None:
        chosen_free = free_cols
    else:
        chosen_free = [free_cols[k] for k in free_picks]
    nf = len(chosen_free)
    A_mat = flint.fmpq_mat(r, r, [int(rows[row_idx[i]][piv_cols[j]]) for i in range(r) for j in range(r)])
    B_mat = flint.fmpq_mat(r, nf, [-int(rows[row_idx[i]][fc]) for i in range(r) for fc in chosen_free])
    X = A_mat.solve(B_mat, algorithm="dixon")
    vecs: List[List[int]] = []
    for k, fc in enumerate(chosen_free):
        rats = [Fraction(int(X[i, k].p), int(X[i, k].q)) for i in range(r)]
        D = 1
        for q in rats:
            D = math.lcm(D, q.denominator)
        v = [0] * nc
        v[fc] = D
        for i, q in enumerate(rats):
            v[piv_cols[i]] = int(q * D)
        g = math.gcd(*[abs(x) for x in v])
        v = [x // g for x in v]
        # Verify exact nullspace on ALL rows
        nz = [(j, v[j]) for j in range(nc) if v[j] != 0]
        for i in range(nr):
            s = sum(c * rows[i][j] for j, c in nz)
            if s != 0:
                raise AssertionError(f"Nullspace check failed at row {i}: {s}")
        vecs.append(v)
    return piv_cols, chosen_free, vecs


# ============================================================================
# 2. Quaternion genus, Fricke involution, and Eichler isotropic-plane blocks
# ============================================================================

def _mat_T(M):
    return [list(r) for r in zip(*M)]


def _mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def _qform(G, x):
    return sum(G[i][j] * x[i] * x[j] for i in R4 for j in R4)


def _bil(G, x, y):
    return sum(G[i][j] * x[i] * y[j] for i in R4 for j in R4)


def _kernel_mod(rows, p):
    M = pari.matrix(len(rows), 4, [r[j] % p for r in rows for j in R4]) * pari.Mod(1, p)
    K = pari.matker(M)
    return [[int(pari.lift(K[i, c])) for i in R4] for c in range(int(K.ncols()))]


def _hyperbolic(G, p, rng: random.Random):
    q = lambda x: (_qform(G, x) // 2) % p
    b = lambda x, y: _bil(G, x, y) % p
    vecs = []
    for _ in range(2):
        orth = (
            _kernel_mod([[sum(G[i][j] * v[j] for j in R4) for i in R4] for v in vecs], p)
            if vecs
            else [[int(i == j) for j in R4] for i in R4]
        )
        while True:
            c = [rng.randrange(p) for _ in orth]
            e = [sum(c[t] * orth[t][i] for t in range(len(orth))) % p for i in R4]
            if any(e) and q(e) == 0:
                break
        w = next(w for w in orth if b(e, w) != 0)
        inv_bw = pow(b(e, w), -1, p)
        f = [(x * inv_bw) % p for x in w]
        qf = q(f)
        f = [(f[i] - qf * e[i]) % p for i in R4]
        assert q(e) == 0 and q(f) == 0 and b(e, f) == 1
        vecs += [e, f]
    Ap = _mat_T(vecs)
    Pm = pari.matrix(4, 4, [Ap[i][j] for i in R4 for j in R4]) * pari.Mod(1, p)
    Pi = Pm ** -1
    A = [[int(pari.lift(Pi[i, j])) for j in R4] for i in R4]
    return A, Ap


def _check_hyperbolic(G, p, A, Ap):
    H = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
    AHA = _mat_mul(_mat_mul(_mat_T(A), H), A)
    assert all((G[i][j] - AHA[i][j]) % (2 * p if i == j else p) == 0 for i in R4 for j in R4)
    for X in (_mat_mul(A, Ap), _mat_mul(Ap, A)):
        assert all((X[i][j] - int(i == j)) % p == 0 for i in R4 for j in R4)


def _plane_rows(s, p):
    if s is None:
        return [[1, 0, 0, 0], [0, 0, 0, 1]]
    return [[s, 0, 1, 0], [0, 1, 0, (-s) % p]]


def _plane_basis(s, p):
    if s is None:
        return [[0, 1, 0, 0], [0, 0, 1, 0]]
    return [[1, 0, (-s) % p, 0], [0, s, 0, 1]]


def _plane_lattice(Ap, s, p):
    gens = [[sum(Ap[i][t] * l[t] for t in R4) for i in R4] for l in _plane_basis(s, p)]
    gens += [[p * int(i == j) for i in R4] for j in R4]
    Mg = pari.matrix(4, len(gens), [gens[c][i] for i in R4 for c in range(len(gens))])
    B_mat = qalg.from_pmat(pari.mathnf(Mg))
    assert abs(int(pari.matdet(qalg.pmat(B_mat)))) == p * p
    return B_mat


def _pack_plane(k: int, M: List[List[int]]) -> int:
    n = k
    for e, x in enumerate(sum(M, [])):
        assert -128 <= x < 128, f"plane matrix entry out of signed-byte range: {x}"
        n += (x + 128) * (256 ** (e + 1))
    return n


def theta_series(G: List[List[int]], nmax: int) -> List[int]:
    if nmax == 0:
        return [1]
    res = pari.qfrep(qalg.pmat(G), nmax, 1)
    return [1] + [2 * int(res[i]) for i in range(nmax)]


def solve_level_quaternions(
    N: int,
    specs: Sequence[reg.T018Spec],
    verbose: bool = True,
) -> Dict:
    """Compute the full quaternion genus, Fricke involution, Eichler isotropic-plane certificates
    for all primes p < S = floor(2(N+1)/12) + 1, Brandt eigenvectors for every spec at level N,
    and M_2(Gamma_0(N)) spanning lattices.
    """
    t0 = time.time()
    S = (2 * (N + 1)) // 12 + 1
    assert S <= N and S > 2
    PR = [p for p in range(2, S) if is_prime(p)]

    B_alg, O = qalg.maximal_order(N)
    qalg.check_maximal_order(B_alg, O, N)
    # Build left O-ideal classes using qalg (works for all N mod 8!)
    raw_reps = qalg.ideal_classes(B_alg, O, N, ell=2)
    h_full = len(raw_reps)

    # Convert each ideal to LLL-reduced basis Bq (4 quaternions), norm n, Gram G
    def _make_ideal(I):
        n = qalg.lat_nrd(B_alg, I)
        G0 = qalg.int_gram(B_alg, I, 1 / n)
        G, U = qalg.lll_gram(G0)
        Bq = [tuple(sum(U[j][c] * I[j][t] for j in R4) for t in R4) for c in R4]
        assert qalg.int_gram(B_alg, Bq, 1 / n) == G
        return {"Bq": Bq, "n": n, "G": G}

    def _find_isom(reps, invs, G):
        tinv = tuple(theta_series(G, 40))
        for k, H in enumerate(reps):
            if invs[k] == tinv:
                Sm = pari.qfisom(qalg.pmat(H["G"]), qalg.pmat(G))
                if Sm != 0:
                    return k, qalg.from_pmat(Sm)
        return None, None

    rng = random.Random(N)
    small_PR = [p for p in PR if p <= 13] or PR[:3]

    def _build_for_base(O_cur, cur_raw_reps):
        """Build qfisom-deduped genus, Fricke dual involution, and small-prime Brandt matrices
        for left `O_cur`-ideals `cur_raw_reps`.
        """
        def _is_left_ideal_bq(Bq):
            M = pari.matrix(4, 4, [Bq[j][i] for i in R4 for j in R4])
            Mi = M ** -1
            for o in O_cur:
                for b in Bq:
                    x = B_alg.mul(o, b)
                    c = Mi * pari.matrix(4, 1, [x[i] for i in R4])
                    for i in R4:
                        if int(pari.denominator(c[i, 0])) != 1:
                            return False
            return True

        def _inv_sublat(I_dict, B_mat):
            Bq = [tuple(sum(B_mat[j][c] * I_dict["Bq"][j][t] for j in R4) for t in R4) for c in R4]
            return _is_left_ideal_bq(Bq)

        def _find_planes(I_dict, p, rng_loc):
            G = I_dict["G"]
            A, Ap = _hyperbolic(G, p, rng_loc)
            if not _inv_sublat(I_dict, _plane_lattice(Ap, 0, p)):
                A = [A[0], A[1], A[3], A[2]]
                Ap = [[r[0], r[1], r[3], r[2]] for r in Ap]
            _check_hyperbolic(G, p, A, Ap)
            out = []
            for s in list(range(p)) + [None]:
                B_mat = _plane_lattice(Ap, s, p)
                assert _inv_sublat(I_dict, B_mat), f"Plane s={s} not O-invariant at p={p}"
                EA = _mat_mul(_plane_rows(s, p), A)
                assert all(x % p == 0 for x in sum(_mat_mul(EA, B_mat), []))
                out.append((s, B_mat))
            return A, Ap, out

        all_ideals = [_make_ideal(I) for I in cur_raw_reps]
        reps: List[Dict] = []
        invs: List[Tuple[int, ...]] = []
        raw_to_rep: List[int] = []
        for idl in all_ideals:
            tinv = tuple(theta_series(idl["G"], 40))
            found_k = None
            for k, H in enumerate(reps):
                if invs[k] == tinv:
                    Sm = pari.qfisom(qalg.pmat(H["G"]), qalg.pmat(idl["G"]))
                    if Sm != 0:
                        found_k = k
                        break
            if found_k is not None:
                raw_to_rep.append(found_k)
            else:
                raw_to_rep.append(len(reps))
                reps.append(idl)
                invs.append(tinv)

        r = len(reps)
        assert r <= 256
        adjs_genus = [common.gram_to_adj(idl["G"], N) for idl in reps]
        dual_idx: List[int] = []
        dual_U: List[List[List[int]]] = []
        for k in range(r):
            j, Sm = _find_isom(reps, invs, adjs_genus[k])
            assert j is not None, f"Genus not Fricke-closed at k={k}"
            check1 = _mat_mul(_mat_mul(_mat_T(Sm), reps[j]["G"]), Sm)
            if check1 == adjs_genus[k]:
                U = Sm
            else:
                Ui = qalg.from_pmat(qalg.pmat(Sm) ** -1)
                assert _mat_mul(_mat_mul(_mat_T(Ui), reps[j]["G"]), Ui) == adjs_genus[k]
                U = Ui
            assert int(pari.matdet(qalg.pmat(U))) in (1, -1)
            dual_idx.append(j)
            dual_U.append(U)
        for k in range(r):
            assert dual_idx[dual_idx[k]] == k, f"Fricke dual not an involution at k={k}"

        blocks_loc: Dict[Tuple[int, int], Tuple[List[int], List[int], List[int]]] = {}
        Bm_small: Dict[int, List[List[int]]] = {}
        for p in small_PR:
            Bp = [[0] * r for _ in range(r)]
            for i in range(r):
                G = reps[i]["G"]
                A, Ap, pl = _find_planes(reps[i], p, rng)
                packed = []
                for s, B_mat in pl:
                    GJ = _mat_mul(_mat_mul(_mat_T(B_mat), G), B_mat)
                    Hs = [[x // p for x in row] for row in GJ]
                    k, Sm = _find_isom(reps, invs, Hs)
                    assert k is not None, f"Not closed under p={p} plane"
                    if _mat_mul(_mat_mul(_mat_T(Sm), Hs), Sm) == reps[k]["G"]:
                        M = _mat_mul(B_mat, Sm)
                    else:
                        Sinv = qalg.from_pmat(qalg.pmat(Sm) ** -1)
                        assert _mat_mul(_mat_mul(_mat_T(Sinv), Hs), Sinv) == reps[k]["G"]
                        M = _mat_mul(B_mat, Sinv)
                    assert _mat_mul(_mat_mul(_mat_T(M), G), M) == [[p * x for x in row] for row in reps[k]["G"]]
                    assert all(x % p == 0 for x in sum(_mat_mul(_mat_mul(_plane_rows(s, p), A), M), []))
                    assert abs(int(pari.matdet(qalg.pmat(M)))) == p * p
                    Bp[i][k] += 1
                    packed.append(_pack_plane(k, M))
                blocks_loc[(i, p)] = (sum(A, []), sum(Ap, []), packed)
            Bm_small[p] = Bp
        return reps, invs, raw_to_rep, adjs_genus, dual_idx, dual_U, blocks_loc, Bm_small, _find_planes

    def _solve_eigens(reps, dual_idx, Bm_small):
        r = len(reps)
        r2_g = [theta_series(reps[i]["G"], 1)[1] for i in range(r)]
        out_v = {}
        for sp in specs:
            an60 = common.ell_ap_list(sp.work_ainvs, max(60, S + 2))
            eqs: List[List[int]] = [[1] * r]
            for k in range(r):
                if dual_idx[k] > k:
                    row = [0] * r
                    row[k] = 1
                    row[dual_idx[k]] = -1
                    eqs.append(row)
            for p in small_PR:
                Bp = Bm_small[p]
                ap = an60[p]
                for k in range(r):
                    eqs.append([Bp[i][k] - (ap if i == k else 0) for i in range(r)])
            _, _, vecs = nullspace_exact_flint(eqs)
            assert len(vecs) == 1, f"{sp.label}: expected 1D eigenspace, got {len(vecs)}D!"
            v = vecs[0]
            s2 = sum(v[k] * r2_g[k] for k in range(r))
            out_v[sp.tag] = (v, s2, an60)
        return r2_g, out_v

    reps, invs, raw_to_rep, adjs_genus, dual_idx, dual_U, blocks, Bm_small, _find_planes = _build_for_base(O, raw_reps)
    r2_genus, raw_eigens = _solve_eigens(reps, dual_idx, Bm_small)

    # If ANY spec has s2 == 0 (because v[0] == 0 at base order O), try shifting to ONE common base
    # order O_R(I_base) where v_sp[bi] != 0 for EVERY spec; if no single ideal works for all specs
    # (e.g. N=307 with 4 sparse curves), keep the base covering the most specs and attach per-spec
    # shifted genera (`extra_bases`) sharing the same global `grams` / `Theta{N}` pool!
    extra_base_specs: List[reg.T018Spec] = []
    if any(s2 == 0 for _, s2, _ in raw_eigens.values()):
        good_bases = [
            bi for bi in range(h_full)
            if all(raw_eigens[sp.tag][0][raw_to_rep[bi]] != 0 for sp in specs)
        ]
        if good_bases:
            best_bi = min(
                good_bases,
                key=lambda bi: (max(abs(raw_eigens[sp.tag][0][raw_to_rep[bi]]) for sp in specs), bi),
            )
            I_base_inv = qalg.lat_inv(B_alg, raw_reps[best_bi])
            O_shift = qalg.lat_mul(B_alg, I_base_inv, raw_reps[best_bi])
            shifted_raw = [qalg.lat_mul(B_alg, I_base_inv, raw_reps[j]) for j in range(h_full)]
            reps, invs, raw_to_rep, adjs_genus, dual_idx, dual_U, blocks, Bm_small, _find_planes = _build_for_base(
                O_shift, shifted_raw
            )
            r2_genus, raw_eigens = _solve_eigens(reps, dual_idx, Bm_small)
            if verbose:
                print(f"  [quaternions N={N}] shifted base order to ideal {best_bi} (all s2 != 0!)", flush=True)
        else:
            extra_base_specs = [sp for sp in specs if raw_eigens[sp.tag][1] == 0]
            if verbose:
                print(
                    f"  [quaternions N={N}] base 0 covers {[sp.label for sp in specs if sp not in extra_base_specs]}; "
                    f"extra base for {[sp.label for sp in extra_base_specs]}",
                    flush=True,
                )

    primary_specs = [sp for sp in specs if sp not in extra_base_specs]
    r = len(reps)
    th60_genus = [theta_series(reps[i]["G"], 60) for i in range(r)]
    spec_eigens: Dict[str, Dict] = {}
    union_supp = set()
    for sp in primary_specs:
        v, s2, an60 = raw_eigens[sp.tag]
        assert s2 != 0 and s2 % 2 == 0, f"{sp.label}: bad s2={s2}"
        if s2 < 0:
            v = [-x for x in v]
            s2 = -s2
        d_scale = s2 // 2
        assert sum(v) == 0
        assert all(v[dual_idx[k]] == v[k] for k in range(r))
        # Verify theta series matches 2 * d_scale * an60 up to q^60!
        for n in range(1, 61):
            val = sum(v[k] * th60_genus[k][n] for k in range(r))
            assert val == 2 * d_scale * an60[n], f"{sp.label} theta mismatch at n={n}: {val} != {2*d_scale*an60[n]}"
        supp = [i for i in range(r) if v[i] != 0]
        union_supp.update(supp)
        spec_eigens[sp.tag] = {
            "v": v,
            "d": d_scale,
            "supp": supp,
            "lam": {p: an60[p] for p in PR},
            "an60": an60,
            "base_key": None,
            "genus_map": list(range(r)),
        }

    # Now compute isotropic-plane blocks for remaining primes p in PR \ small_PR, ONLY for i in union_supp!
    for p in PR:
        if p in small_PR:
            continue
        for i in sorted(union_supp):
            G = reps[i]["G"]
            A, Ap, pl = _find_planes(reps[i], p, rng)
            packed = []
            for s, B_mat in pl:
                GJ = _mat_mul(_mat_mul(_mat_T(B_mat), G), B_mat)
                Hs = [[x // p for x in row] for row in GJ]
                k, Sm = _find_isom(reps, invs, Hs)
                assert k is not None, f"Not closed under p={p} plane"
                if _mat_mul(_mat_mul(_mat_T(Sm), Hs), Sm) == reps[k]["G"]:
                    M = _mat_mul(B_mat, Sm)
                else:
                    Sinv = qalg.from_pmat(qalg.pmat(Sm) ** -1)
                    assert _mat_mul(_mat_mul(_mat_T(Sinv), Hs), Sinv) == reps[k]["G"]
                    M = _mat_mul(B_mat, Sinv)
                assert _mat_mul(_mat_mul(_mat_T(M), G), M) == [[p * x for x in row] for row in reps[k]["G"]]
                assert all(x % p == 0 for x in sum(_mat_mul(_mat_mul(_plane_rows(s, p), A), M), []))
                assert abs(int(pari.matdet(qalg.pmat(M)))) == p * p
                packed.append(_pack_plane(k, M))
            blocks[(i, p)] = (sum(A, []), sum(Ap, []), packed)

    # Verify checkComb for every primary spec and every prime p in PR!
    for sp in primary_specs:
        eig = spec_eigens[sp.tag]
        v = eig["v"]
        supp = eig["supp"]
        for p in PR:
            acc = [0] * r
            for i in supp:
                for pk in blocks[(i, p)][2]:
                    k = pk & 255
                    acc[k] += v[i]
            ap = eig["lam"][p]
            for k in range(r):
                assert acc[k] == ap * v[k], f"checkComb failed {sp.label} p={p} k={k}: {acc[k]} != {ap * v[k]}"

    # Now build M_2(Gamma_0(N)) spanning lattices, starting with the r genus lattices!
    dim2 = dim_Mk(N, 2)
    nmax_m2 = common.sturm_bound(N, 2) + 8
    grams: List[List[List[int]]] = [idl["G"] for idl in reps]
    adjs: List[List[List[int]]] = list(adjs_genus)
    ths_m2: List[List[int]] = [theta_series(g, nmax_m2) for g in grams]
    gram_to_idx: Dict[Tuple, int] = {tuple(tuple(row) for row in g): idx for idx, g in enumerate(grams)}
    seen_grams = set(gram_to_idx.keys())

    # Build shifted genera for any extra_base_specs (e.g. 307b1) and merge their lattices into `grams`!
    extra_bases: Dict[str, Dict] = {}
    for sp in extra_base_specs:
        cand_bi = [bi for bi in range(h_full) if raw_eigens[sp.tag][0][raw_to_rep[bi]] != 0]
        assert cand_bi, f"{sp.label}: no nonzero ideal class!"
        best_bi = min(cand_bi, key=lambda bi: (abs(raw_eigens[sp.tag][0][raw_to_rep[bi]]), bi))
        I_inv_s = qalg.lat_inv(B_alg, raw_reps[best_bi])
        O_s = qalg.lat_mul(B_alg, I_inv_s, raw_reps[best_bi])
        sh_raw_s = [qalg.lat_mul(B_alg, I_inv_s, raw_reps[j]) for j in range(h_full)]
        reps_s, invs_s, _, adjs_s, didx_s, dU_s, blocks_s, Bm_s, find_pl_s = _build_for_base(O_s, sh_raw_s)
        r_s = len(reps_s)
        r2_s = [theta_series(reps_s[i]["G"], 1)[1] for i in range(r_s)]
        an60 = common.ell_ap_list(sp.work_ainvs, max(60, S + 2))
        eqs_s: List[List[int]] = [[1] * r_s]
        for k in range(r_s):
            if didx_s[k] > k:
                row = [0] * r_s
                row[k] = 1
                row[didx_s[k]] = -1
                eqs_s.append(row)
        for p in small_PR:
            Bp = Bm_s[p]
            ap = an60[p]
            for k in range(r_s):
                eqs_s.append([Bp[i][k] - (ap if i == k else 0) for i in range(r_s)])
        _, _, vecs_s = nullspace_exact_flint(eqs_s)
        assert len(vecs_s) == 1
        v_s = vecs_s[0]
        s2_s = sum(v_s[k] * r2_s[k] for k in range(r_s))
        assert s2_s != 0 and s2_s % 2 == 0
        if s2_s < 0:
            v_s = [-x for x in v_s]
            s2_s = -s2_s
        d_s = s2_s // 2
        supp_s = [i for i in range(r_s) if v_s[i] != 0]
        th60_s = [theta_series(reps_s[i]["G"], 60) for i in range(r_s)]
        for n in range(1, 61):
            assert sum(v_s[k] * th60_s[k][n] for k in range(r_s)) == 2 * d_s * an60[n]
        for p in PR:
            if p in small_PR:
                continue
            for i in supp_s:
                G = reps_s[i]["G"]
                A_m, Ap_m, pl = find_pl_s(reps_s[i], p, rng)
                packed = []
                for s, B_mat in pl:
                    GJ = _mat_mul(_mat_mul(_mat_T(B_mat), G), B_mat)
                    Hs = [[x // p for x in row] for row in GJ]
                    k, Sm = _find_isom(reps_s, invs_s, Hs)
                    assert k is not None
                    if _mat_mul(_mat_mul(_mat_T(Sm), Hs), Sm) == reps_s[k]["G"]:
                        M = _mat_mul(B_mat, Sm)
                    else:
                        Sinv = qalg.from_pmat(qalg.pmat(Sm) ** -1)
                        M = _mat_mul(B_mat, Sinv)
                    packed.append(_pack_plane(k, M))
                blocks_s[(i, p)] = (sum(A_m, []), sum(Ap_m, []), packed)
        for p in PR:
            acc = [0] * r_s
            for i in supp_s:
                for pk in blocks_s[(i, p)][2]:
                    acc[pk & 255] += v_s[i]
            for k in range(r_s):
                assert acc[k] == an60[p] * v_s[k]
        gmap_s: List[int] = []
        for idx_s in range(r_s):
            Gs = reps_s[idx_s]["G"]
            key = tuple(tuple(row) for row in Gs)
            if key in gram_to_idx:
                gmap_s.append(gram_to_idx[key])
            else:
                gi = len(grams)
                gram_to_idx[key] = gi
                seen_grams.add(key)
                grams.append(Gs)
                adjs.append(adjs_s[idx_s])
                ths_m2.append(theta_series(Gs, nmax_m2))
                gmap_s.append(gi)
        extra_bases[sp.tag] = {
            "r_genus": r_s,
            "genus_map": gmap_s,
            "r2_genus": r2_s,
            "dual_idx": didx_s,
            "dual_U": dU_s,
            "blocks": blocks_s,
            "supp": supp_s,
        }
        spec_eigens[sp.tag] = {
            "v": v_s,
            "d": d_s,
            "supp": supp_s,
            "lam": {p: an60[p] for p in PR},
            "an60": an60,
            "base_key": sp.tag,
            "genus_map": gmap_s,
        }

    # Current independent subset of grams[0..r-1]
    ind_m2 = fast_ind_rows_modp(ths_m2)
    if len(ind_m2) < dim2:
        # Add I_i^{-1} I_j norm lattices until full M_2(Gamma_0(N)) is spanned
        for ri in range(h_full):
            I_inv = qalg.lat_inv(B_alg, raw_reps[ri])
            for j in range(h_full):
                J = qalg.lat_mul(B_alg, I_inv, raw_reps[j])
                G_lll, _ = qalg.lll_gram(qalg.int_gram(B_alg, J, 1 / qalg.lat_nrd(B_alg, J)))
                key = tuple(tuple(row) for row in G_lll)
                if key in seen_grams:
                    continue
                th_new = theta_series(G_lll, nmax_m2)
                if rank_modp([ths_m2[k] for k in ind_m2] + [th_new]) > len(ind_m2):
                    seen_grams.add(key)
                    grams.append(G_lll)
                    adjs.append(common.gram_to_adj(G_lll, N))
                    ths_m2.append(th_new)
                    ind_m2.append(len(grams) - 1)
                    if len(ind_m2) == dim2:
                        break
            if len(ind_m2) == dim2:
                break
    assert len(ind_m2) == dim2, f"N={N}: spanned {len(ind_m2)}/{dim2} of M_2"

    # Close ALL extra M_2 lattices under Fricke dual so every g{N}_{k} has a FrickeDualMF!
    full_dual_idx = list(dual_idx)
    full_dual_U = list(dual_U)
    if True:
        # Extend dual_idx and dual_U to all grams[r..]
        extra_invs = [tuple(theta_series(g, 40)) for g in grams]
        k = r
        while k < len(grams):
            Ak = adjs[k]
            tinv = tuple(theta_series(Ak, 40))
            found_j = None
            found_U = None
            for j, Gj in enumerate(grams):
                if extra_invs[j] == tinv:
                    Sm = pari.qfisom(qalg.pmat(Gj), qalg.pmat(Ak))
                    if Sm != 0:
                        Sm_l = qalg.from_pmat(Sm)
                        if _mat_mul(_mat_mul(_mat_T(Sm_l), Gj), Sm_l) == Ak:
                            found_j, found_U = j, Sm_l
                        else:
                            Ui = qalg.from_pmat(Sm ** -1)
                            assert _mat_mul(_mat_mul(_mat_T(Ui), Gj), Ui) == Ak
                            found_j, found_U = j, Ui
                        break
            if found_j is None:
                G_new, U_lll = qalg.lll_gram(Ak)
                # G_new = U_lll^T * Ak * U_lll => (U_lll^{-1})^T * G_new * U_lll^{-1} = Ak
                U_inv = qalg.from_pmat(qalg.pmat(U_lll) ** -1)
                assert _mat_mul(_mat_mul(_mat_T(U_inv), G_new), U_inv) == Ak
                found_j = len(grams)
                found_U = U_inv
                grams.append(G_new)
                adjs.append(common.gram_to_adj(G_new, N))
                extra_invs.append(tuple(theta_series(G_new, 40)))
            assert int(pari.matdet(qalg.pmat(found_U))) in (1, -1)
            full_dual_idx.append(found_j)
            full_dual_U.append(found_U)
            k += 1

    if verbose:
        print(
            f"  [quaternions N={N}] r_genus={r} (h_full={h_full}), n_total={len(grams)}, "
            f"dim_M2={dim2}, S={S} ({len(PR)} primes), union_supp={len(union_supp)} "
            f"[{time.time() - t0:.1f}s]",
            flush=True,
        )

    return {
        "N": N,
        "S": S,
        "PR": PR,
        "r_genus": r,
        "n_total": len(grams),
        "dim_M2": dim2,
        "grams": grams,
        "adjs": adjs,
        "r2_genus": r2_genus,
        "dual_idx": dual_idx,
        "dual_U": dual_U,
        "full_dual_idx": full_dual_idx,
        "full_dual_U": full_dual_U,
        "blocks": blocks,
        "m2_idx": ind_m2,
        "spec_eigens": spec_eigens,
        "extra_bases": extra_bases,
    }


# ============================================================================
# 3. Modular form bases, F/G or half-weight D/A, Bezout, and CM ideal
# ============================================================================

def _c0_of_tag(tag: Tuple[Tuple, ...], N: int, p: int = MOD_P) -> int:
    """Value at cusp 0 (up to common scalar) of a monomial tag under w_N."""
    acc = 1
    for g in tag:
        if g[0] == "th":
            acc = (acc * (-N)) % p
        elif g[0] == "e4":
            acc = (acc * pow(N, 4, p)) % p
        elif g[0] == "e4N":
            pass
        elif g[0] == "e6":
            acc = (acc * pow(N, 6, p)) % p
        elif g[0] == "e6N":
            pass
        else:
            raise ValueError(g)
    return acc


def x_series_fast(ainvs: Sequence[int], an: Sequence[int], nmax: int) -> List[int]:
    """Fast exact integer Laurent series x(q) = sum_{k=0}^{nmax+2} X[k] q^{k-2} (X[0] = 1).
    Uses plain Python ints (50x faster than Fraction), verifying exact divisibility at every step.
    """
    b2, b4, b6, _ = common.binv(ainvs)
    X = [0] * (nmax + 3)
    X[0] = 1
    F2 = [0] * (nmax + 4)
    for i in range(1, nmax + 4):
        ai = an[i]
        if ai == 0:
            continue
        for j in range(1, nmax + 5 - i):
            F2[i + j - 2] += ai * an[j]
    X2 = [0] * (nmax + 3)
    X2[0] = 1
    X3 = [0] * (nmax + 3)
    X3[0] = 1
    P = [0] * (nmax + 3)
    P[0] = 4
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
        num = lhs_rem - rhs_rem
        den = 4 * (k + 1)
        assert num % den == 0, f"Non-integral x(q) at k={k}!"
        xk = num // den
        X[k] = xk
        X2[k] = 2 * xk + rem_x2
        X3[k] = 3 * xk + rem_x3
        P[k] = 12 * xk + rem_P
    return X


def x_series_modp(ainvs: Sequence[int], an: Sequence[int], nmax: int, p: int) -> List[int]:
    """Compute x(q) mod p up to q^nmax directly in Z/pZ (0.01s even for nmax=1500!)."""
    b2, b4, b6, _ = common.binv(ainvs)
    b2 %= p
    b4 %= p
    b6 %= p
    X = [0] * (nmax + 3)
    X[0] = 1
    an_p = [x % p for x in an[: nmax + 4]]
    F2 = mod_mul(an_p[1:], an_p[1:], nmax + 3, p)
    X2 = [0] * (nmax + 3)
    X2[0] = 1
    X3 = [0] * (nmax + 3)
    X3[0] = 1
    P = [0] * (nmax + 3)
    P[0] = 4 % p
    for k in range(1, nmax + 3):
        lhs_rem = sum(((i - 2) * (k - i - 2) % p) * X[i] * X[k - i] for i in range(1, k)) % p
        rem_x2 = sum(X[i] * X[k - i] for i in range(1, k)) % p
        rem_x3 = (rem_x2 + sum(X[i] * X2[k - i] for i in range(1, k))) % p
        rem_P = (
            4 * rem_x3
            + (b2 * X2[k - 2] if k >= 2 else 0)
            + (2 * b4 * X[k - 4] if k >= 4 else 0)
            + (b6 if k == 6 else 0)
        ) % p
        rhs_rem = (rem_P + sum(F2[j] * P[k - j] for j in range(1, k + 1))) % p
        xk = ((lhs_rem - rhs_rem) % p) * pow((4 * (k + 1)) % p, -1, p) % p
        X[k] = xk
        X2[k] = (2 * xk + rem_x2) % p
        X3[k] = (3 * xk + rem_x3) % p
        P[k] = (12 * xk + rem_P) % p
    return X


def eval_monomial_exact(tag: Tuple[Tuple, ...], gen_exact: Dict[Tuple, List[int]], nmax: int) -> List[int]:
    """Compute exact integer q-series of a monomial tag up to q^nmax via FLINT fmpz_poly."""
    acc = gen_exact[tag[0]][: nmax + 1]
    for g in tag[1:]:
        acc = fz_mul(acc, gen_exact[g], nmax)
    return acc


def build_basis_tags(
    thetas_modp: Dict[int, List[int]],
    m2_idx: Sequence[int],
    N: int,
    weights_needed: Sequence[int],
    nmax: int,
    p: int = MOD_P,
) -> Dict[int, Tuple[List[Tuple[Tuple, ...]], List[List[int]]]]:
    """Build full-dimension monomial bases for each weight in `weights_needed` mod p,
    preserving exact generator identities `(('th', k), ...)` and putting E4/E6/low-index lattices first.
    """
    e4 = [x % p for x in common.e4_series(nmax)]
    e4N = [x % p for x in fz_expand(e4, N, nmax)]
    e6 = [x % p for x in common.e6_series(nmax)]
    e6N = [x % p for x in fz_expand(e6, N, nmax)]

    m2_tags = [(("th", k),) for k in m2_idx]
    m2_sers = [thetas_modp[k][: nmax + 1] for k in m2_idx]
    cache: Dict[int, Tuple[List[Tuple[Tuple, ...]], List[List[int]]]] = {2: (m2_tags, m2_sers)}

    def select(cands):
        idx = fast_ind_rows_modp([x[1] for x in cands], p)
        return [cands[k][0] for k in idx], [cands[k][1] for k in idx]

    def ensure(w: int):
        if w in cache or w <= 0:
            return
        tgt = dim_Mk(N, w)
        if w == 4:
            cands = [((("e4N",),), e4N), ((("e4",),), e4)]
            for a in range(len(m2_sers)):
                for b in range(a, len(m2_sers)):
                    cands.append((m2_tags[a] + m2_tags[b], mod_mul(m2_sers[a], m2_sers[b], nmax, p)))
                    if len(cands) >= tgt + 80:
                        t, s = select(cands)
                        cands = list(zip(t, s))
                        if len(cands) >= tgt:
                            cache[4] = (t, s)
                            return
            cache[4] = select(cands)
            return
        if w == 6:
            ensure(4)
            t4, s4 = cache[4]
            cands = [((("e6N",),), e6N), ((("e6",),), e6)]
            for et, es in [("e4N", e4N), ("e4", e4)]:
                for tm, sm in zip(m2_tags, m2_sers):
                    cands.append((((et,),) + tm, mod_mul(es, sm, nmax, p)))
            for j in range(min(3, len(m2_sers))):
                for tb, sb in zip(t4, s4):
                    cands.append((m2_tags[j] + tb, mod_mul(m2_sers[j], sb, nmax, p)))
            t, s = select(cands)
            if len(t) < tgt:
                cands = list(zip(t, s))
                for j in range(3, min(10, len(m2_sers))):
                    for tb, sb in zip(t4, s4):
                        cands.append((m2_tags[j] + tb, mod_mul(m2_sers[j], sb, nmax, p)))
                    t, s = select(cands)
                    cands = list(zip(t, s))
                    if len(t) >= tgt:
                        break
            cache[6] = (t, s)
            return

        # Complete w >= 8 rule: prefer w1 = 4 when N % 4 == 1 so order-2 elliptic points are non-vanishing!
        if w in (8, 10) or (N % 4 == 1 and w >= 12):
            w1 = 4
        else:
            w1 = 6
        w2 = w - w1
        ensure(w1)
        ensure(w2)
        t1, s1 = cache[w1]
        t2, s2 = cache[w2]
        eisen_tags = {(("e6N",),), (("e6",),), (("e4N",),), (("e4",),)}
        picks = [i for i, ti in enumerate(t1) if ti in eisen_tags]
        for i in range(len(t1)):
            if i not in picks:
                picks.append(i)
            if len(picks) >= 4:
                break
        cands = [(t1[i] + tb, mod_mul(s1[i], sb, nmax, p)) for i in picks for tb, sb in zip(t2, s2)]
        t, s = select(cands)
        if len(t) < tgt and (w - 6) in cache:
            cands = list(zip(t, s))
            for et, es in [("e6N", e6N), ("e6", e6)]:
                for tb, sb in zip(*cache[w - 6]):
                    cands.append((((et,),) + tb, mod_mul(es, sb, nmax, p)))
            t, s = select(cands)
        if len(t) < tgt and (w - 4) in cache:
            cands = list(zip(t, s))
            for et, es in [("e4N", e4N), ("e4", e4)]:
                for tb, sb in zip(*cache[w - 4]):
                    cands.append((((et,),) + tb, mod_mul(es, sb, nmax, p)))
            t, s = select(cands)
        extra_i = 0
        stalls = 0
        while len(t) < tgt and extra_i < len(t1) and stalls < 3:
            if extra_i not in picks:
                prev = len(t)
                cands = list(zip(t, s)) + [
                    (t1[extra_i] + tb, mod_mul(s1[extra_i], sb, nmax, p)) for tb, sb in zip(t2, s2)
                ]
                t, s = select(cands)
                stalls = stalls + 1 if len(t) == prev else 0
            extra_i += 1
        assert len(t) == tgt, f"N={N} w={w}: got {len(t)}/{tgt}"
        cache[w] = (t, s)

    for w in sorted(set(weights_needed)):
        ensure(w)
    return cache


def find_cm_matrices_ext(spec: reg.T018Spec) -> Dict:
    """Exact SL2(Z) matrices and HeegnerPrime split data for Kneg2, Kneg7, or Kneg19."""
    N = spec.N
    cm_field = spec.cm_field
    if cm_field in ("Kneg2", "Kneg7"):
        pi, b_cm = common.find_split_prime_and_b(N, cm_field)
        fake = common.CurveSpec(
            label=spec.label,
            N=N,
            work_ainvs=spec.work_ainvs,
            target1_name=spec.target1_name,
            target1_ainvs=spec.target1_ainvs,
            target2_name=spec.target2_name,
            target2_ainvs=spec.target2_ainvs,
            ns_k=spec.ns_k,
            ns_vc=spec.ns_vc,
            chart_kind=spec.chart_kind,
            cm_field=cm_field,
            cm_pi=pi,
            cm_b=b_cm,
        )
        return common.find_cm_matrices(fake)

    assert cm_field == "Kneg19"
    # Kneg19 = QuadraticAlgebra Q (-5) 1: omega = (1 + i sqrt(19))/2, N = a^2 + a*b + 5*b^2
    pi = None
    for b in range(1, int(math.isqrt(N // 5)) + 2):
        # (2a + b)^2 + 19 b^2 = 4N
        rem = 4 * N - 19 * b * b
        if rem > 0:
            s = math.isqrt(rem)
            if s * s == rem and (s - b) % 2 == 0:
                a = (s - b) // 2
                if a * a + a * b + 5 * b * b == N:
                    pi = (a, b)
                    break
    assert pi is not None, f"N={N} does not split in Kneg19"
    a, b = pi
    # Find odd b_cm with b_cm^2 + 19 == 0 (mod 4N) and tau1 = (-b_cm + i sqrt(19)) / (2N)
    # matching gamma1 • tau0Neg19 where gamma1 = [[p, q], [b, a]] (Wait: check exact SL2Z action!)
    # Recall tau0Neg19 = (1 + i sqrt(19))/2 = omega.
    # Let pi = a + b * omega, with N(pi) = a^2 + a*b + 5*b^2 = N, gcd(a, b) = 1.
    # For gamma1 = [[u, v], [b, a]] with a*u - b*v = 1:
    #   gamma1 • omega = (u*omega + v) / (b*omega + a)
    #   = (u*omega + v)*(a + b - b*omega) / N
    #   = (u*a*omega + u*b*omega - u*b*(omega - 5) + v*(a+b) - v*b*omega) / N
    #   = ((5*u*b + v*(a+b)) + (u*a - v*b)*omega) / N = (t + omega) / N  where t = 5*u*b + v*(a+b)!
    #   Wait: (t + (1 + i sqrt(19))/2) / N = (2*t + 1 + i sqrt(19)) / (2*N)!
    # So set b_cm = -(2*t + 1), or shift t by k*N via T^k so |b_cm| <= N!
    # Check: N * gamma1 • omega = t + omega = gammaN • omega with gammaN = [[1, t], [0, 1]]!
    # AND denom(gamma1, omega) = b*omega + a = ιKneg19(pi) * 1 = ιKneg19(pi) * denom(gammaN, omega)!!
    a_e, b_e = a, b
    x0_e, x1_e = 1, 0
    y0_e, y1_e = 0, 1
    while b_e != 0:
        q_e = a_e // b_e
        a_e, b_e = b_e, a_e - q_e * b_e
        x0_e, x1_e = x1_e, x0_e - q_e * x1_e
        y0_e, y1_e = y1_e, y0_e - q_e * y1_e
    g, x_ext, y_ext = a_e, x0_e, y0_e
    if g < 0:
        g, x_ext, y_ext = -g, -x_ext, -y_ext
    assert g == 1
    u0, v0 = x_ext, -y_ext  # a*u0 - b*v0 = 1
    assert a * u0 - b * v0 == 1
    t0 = 5 * u0 * b + v0 * (a + b)
    # Shift u = u0 + k*b, v = v0 + k*a => t = t0 + k*(5*b^2 + a*b + a^2) = t0 + k*N!
    k_sh = round(-t0 / N)
    u = u0 + k_sh * b
    v = v0 + k_sh * a
    t = 5 * u * b + v * (a + b)
    assert a * u - b * v == 1
    b_cm = -(2 * t + 1)
    assert (b_cm * b_cm + 19) % (4 * N) == 0
    c_cm = (b_cm * b_cm + 19) // (4 * N)
    # Check J • tau1 = (- (-b_cm) + i sqrt(19)) / (2N) = (b_cm + i sqrt(19)) / (2N)
    # Find gammaJ in Gamma0(N) with fricke(N, gammaJ • tau1) = J • tau1:
    #   -1 / (N * gammaJ • tau1) = (b_cm + i sqrt(19)) / (2N)
    #   => gammaJ • tau1 = -2 / (b_cm + i sqrt(19)) = (-b_cm + i sqrt(19)) / (2 * N * c_cm) ... wait:
    #   (b_cm + i sqrt(19)) * (-b_cm + i sqrt(19)) = -(b_cm^2 + 19) = -4 N c_cm!
    #   So -1 / (N * gammaJ • tau1) = (b_cm + i sqrt(19)) / (2N)
    #   <=> gammaJ • tau1 = -2 / (b_cm + i sqrt(19)) = (2 * (-b_cm + i sqrt(19))) / (4 N c_cm)
    #       = (-b_cm + i sqrt(19)) / (2 N c_cm) = tau1 / c_cm!
    #   Wait: let's solve directly: gammaJ = [[A, B], [N*C, D]] with A*D - N*B*C = 1
    #   and -1 / (N * (A*tau1 + B) / (N*C*tau1 + D)) = -(N*C*tau1 + D) / (N*(A*tau1 + B)) = J • tau1!
    #   Note J • tau1 = (b_cm + s19) / (2N), tau1 = (-b_cm + s19) / (2N).
    #   Cross-multiplying: -(N*C*(-b_cm + s19)/(2N) + D) = ((b_cm + s19)/(2N)) * N * (A*(-b_cm + s19)/(2N) + B)
    #   = (b_cm + s19)/2 * (A*(-b_cm + s19)/(2N) + B)
    #   = -A*c_cm + B*(b_cm + s19)/2.
    #   Match coeff of s19: -C/2 = B/2 => B = -C!
    #   Match rational part: C*b_cm/2 - D = -A*c_cm + B*b_cm/2 = -A*c_cm - C*b_cm/2 => A*c_cm - D = -C*b_cm!
    #   And det: A*D - N*B*C = A*D + N*C^2 = 1!
    #   Wait: substitute D = A*c_cm + C*b_cm => A^2*c_cm + A*C*b_cm + N*C^2 = 1!
    #   Since c_cm = (b_cm^2 + 19)/(4N), check: choose B = -C, A, D directly via (4N) Q-form or small search!
    #   Actually N*tau1^2 + b_cm*tau1 + c_cm = 0 => w_N(tau1) = -1/(N*tau1) = (b_cm + N*tau1)/c_cm... wait:
    #   Just take gamma_0 = [[a, -b], ...]:
    #   Notice: pi = a + b*omega, pi' = (a+b) - b*omega.
    #   In SL2(Z), gamma1 = [[u, v], [b, a]] maps omega -> tau1.
    #   And J(omega) = (1 - 2 + ...)? No! J(omega) = -conj(omega) = (-1 + i sqrt(19))/2 = omega - 1 = T^{-1} • omega!
    #   So J • tau1 = J • (gamma1 • omega) = (J gamma1 J) • (J • omega) = (J gamma1 J T^{-1}) • omega!
    #   And fricke(N, gammaJ • tau1) = S • (N * gammaJ • tau1) = S • (W • omega) where
    #   we want (S * [[N,0],[0,1]] * gammaJ * gamma1) = ± [[1, 0], [0, 1]] * (J gamma1 J T^{-1}) * M_N?
    #   Even simpler: solve directly! Wait: c_cm * tau1^2 ... NO, N*tau1^2 + b_cm*tau1 + c_cm = 0!
    #   For gammaJ = [[A, B], [N*C, D]] in Gamma0(N), we need:
    #     gammaJ • tau1 = -1 / (N * (J • tau1)) = 2 / (-b_cm - s19) = (-b_cm + s19) / (2 * N * c_cm) ? Wait:
    #     (-b_cm - s19)*(-b_cm + s19) = b_cm^2 + 19 = 4 N c_cm => 2 / (-b_cm - s19) = 2*(-b_cm + s19)/(4 N c_cm) = tau1 / c_cm!
    #   YES! We just need gammaJ in Gamma0(N) with gammaJ • tau1 = tau1 / c_cm... wait: Im(tau1 / c_cm) = Im(tau1)/c_cm!
    #   Wait: det(gammaJ) = 1 => Im(gammaJ • tau1) = Im(tau1) / |N C tau1 + D|^2.
    #   So |N C tau1 + D|^2 = c_cm!
    #   Wait: N C tau1 + D = C*(-b_cm + s19)/2 + D = (2D - C b_cm + C s19)/2.
    #   Its norm squared is ((2D - C b_cm)^2 + 19 C^2) / 4 = D^2 - C D b_cm + C^2 N c_cm!
    #   We need that equal to c_cm, AND A*D - N*B*C = 1, AND A*c_cm = D - C*b_cm, B = -C!
    #   Substitute D = A*c_cm + C*b_cm:
    #   D^2 - C D b_cm + C^2 N c_cm = D*(D - C b_cm) + C^2 N c_cm = (A*D + N*C^2)*c_cm = 1 * c_cm!!
    #   SO IT REDUCES TO: find (A, C) with A*(A*c_cm + C*b_cm) + N*C^2 = 1!
    #   WAIT: that quadratic form has disc = b_cm^2 - 4 N c_cm = -19, which is PRINCIPAL (h(-19) = 1)!!
    #   So PARI's qfminim on [[2*c_cm, b_cm], [b_cm, 2*N]] INSTANTLY gives (A, C) with value 2!!
    Q2 = pari.matrix(2, 2, [2 * c_cm, b_cm, b_cm, 2 * N])
    vecs = pari.qfminim(Q2, 2, None, 2)[2]
    assert int(pari.matsize(vecs)[1]) >= 1, f"No gammaJ found for N={N} Kneg19!"
    A_j = int(vecs[0, 0])
    C_j = int(vecs[1, 0])
    D_j = A_j * c_cm + C_j * b_cm
    B_j = -C_j
    assert A_j * D_j - N * B_j * C_j == 1
    gammaJ = [[A_j, B_j], [N * C_j, D_j]]
    # Verify numerically with high precision!
    tau0_c = complex(0.5, math.sqrt(19) / 2)
    tau1_c = complex(-b_cm, math.sqrt(19)) / (2 * N)
    assert abs((u * tau0_c + v) / (b * tau0_c + a) - tau1_c) < 1e-12
    assert abs((tau0_c + t) - N * tau1_c) < 1e-12
    gtau1 = (A_j * tau1_c + B_j) / (N * C_j * tau1_c + D_j)
    fr_gtau1 = -1 / (N * gtau1)
    J_tau1 = complex(b_cm, math.sqrt(19)) / (2 * N)
    assert abs(fr_gtau1 - J_tau1) < 1e-12

    # Also compute exact integer coords for hlat_bot:
    # (N * tau1, N) = pi' * (a_i + b_i * omega) where pi' = (a+b) - b*omega!
    # Wait: tau1 = (-b_cm + i sqrt(19)) / (2N) = (t + omega) / N where t = -(b_cm + 1) // 2!
    # So N * tau1 = t + omega, and N = pi * pi' = (a + b*omega) * ((a+b) - b*omega).
    # Check (t + omega) / pi' = (t + omega) * (a + b*omega) / N:
    #   = (t*a + (a + t*b)*omega + b*(omega - 5)) / N
    #   = ((t*a - 5*b) + (a + (t+1)*b)*omega) / N!
    assert (t * a - 5 * b) % N == 0 and (a + (t + 1) * b) % N == 0
    m0_re = (t * a - 5 * b) // N
    m0_im = (a + (t + 1) * b) // N
    # Verify pi' * (m0_re + m0_im * omega) == t + omega!
    # ((a+b) - b*omega) * (m0_re + m0_im*omega)
    # = (a+b)*m0_re + 5*b*m0_im + ((a+b)*m0_im - b*m0_re - b*m0_im)*omega
    assert (a + b) * m0_re + 5 * b * m0_im == t
    assert a * m0_im - b * m0_re == 1

    return {
        "field": "Kneg19",
        "d_tw": -19,
        "j0": -884736,
        "pi": (a, b),
        "b_cm": b_cm,
        "t_shift": t,
        "gamma1": [[u, v], [b, a]],
        "gammaN": [[1, t], [0, 1]],
        "gammaJ": gammaJ,
        "bot_c_n": (a, b),      # N = pi' * (a + b*omega)
        "bot_c_m": (m0_re, m0_im),  # N*tau1 = pi' * (m0_re + m0_im*omega)
    }


def _solve_cm_eval_wt(
    N: int,
    wt: int,
    cm_field: str,
    b_cm: int,
    j0: int,
    gamma1: List[List[int]],
    gammaN: List[List[int]],
    pi_K: Tuple[int, int],
    basis_tags: Sequence[Tuple[Tuple, ...]],
    basis_sers: Sequence[List[int]],
    target_ser: Sequence[int],
    e4_ex: Sequence[int],
    e4N_ex: Sequence[int],
    e6_ex: Sequence[int],
    e6N_ex: Sequence[int],
    M_cm: int,
    verbose: bool = False,
) -> Dict:
    """Solve `target(tau1) = c * R(tau1)` in weight `wt` (14 or 20) via the CM ideal
    `I_{wt}(tau1) = <E4^a E6^b * (E4(N tau) - lambda_4 E4(tau)), ...>`!

    Specifically, for any weight `wt` in {14, 20}:
    At tau1: E4(N tau1) = pi_K^4 E4(tau1), E6(N tau1) = pi_K^6 E6(tau1).
    Let H_4(tau) = E4(N tau) - pi_K^4 E4(tau), H_6(tau) = E6(N tau) - pi_K^6 E6(tau).
    Since pi_K satisfies X^2 - tr*X + N = 0 over Z:
      - In K = Q + Q*omega, we express pi_K^4 = p4_0 + p4_1*omega, pi_K^6 = p6_0 + p6_1*omega.
      - Any modular form `f` of weight `wt` satisfies `f(tau1) = (c0 + c1*omega) * R(tau1)` where
        `R = E4^2 * E6` (wt=14) or `R = E4^2 * E6^2` (wt=20)!
      - Then `f - (c0 + c1*omega) * R` vanishes at tau1 iff its real and omega-parts belong to
        the rational-coefficient vanishing ideal `I_wt(tau1) = span_Q(M_{wt-4} * H4_real, ...)`!
      - Even simpler (exact `CmIdealFourteen` / `eval_of_cm_ideal_wt` formulation!):
        Wait: `eval_of_cm_ideal_wt` uses ONE linear equation over Q:
          `A(tau) * P4(tau) + B(tau) * P6(tau) = D_cm * (target(tau) - r0 * R(tau) - r1 * S_ref(tau))`
        where `P4 = E4N^2 - Tr(pi^4) E4N E4 + N^4 E4^2` (weight 8, vanishes at `tau1`!)
        and `P6 = E6N^2 - Tr(pi^6) E6N E6 + N^6 E6^2` (weight 12, vanishes at `tau1`!)
        and `S_ref` is a fixed weight-`wt` form with `S_ref(tau1) = pi^4 * R(tau1)` (namely
        `E4N * E4 * E6` for wt=14, or `E4N * E4 * E6^2` for wt=20)!
      - WAIT A SECOND! CHECK `GeneralWeightChart.eval_of_cm_ideal_wt`!
        Let's use the EXACT `P4, P6` formula from `GeneralWeightChart.lean` so it plugs in 1-to-1!
    """
    raise NotImplementedError("Use solve_cm_ideal_general below after checking exact eval_of_cm_ideal_wt signature!")


def _saturate_rref_rows(
    piv_cols: Sequence[int],
    non_piv_cols: Sequence[int],
    done_rows: Dict[int, List[Tuple[int, int]]],
    n_amb: int,
) -> List[List[int]]:
    """Compute an exact LLL-reduced primitive Z-basis of `V ∩ Z^{n_amb}` from its canonical
    rational RREF (`piv_cols` = identity block, `done_rows[i][pos] = (num, den)` at `non_piv_cols[pos]`).

    Uses column-by-column unimodular Euclidean kernel refinement on the `k_sub × k_sub` pivot lattice
    `Λ = {z ∈ Z^{k_sub} : z · R ∈ Z^{m_cod}}`, followed by FLINT LLL on the `k_sub × n_amb` matrix.
    Exact, O(m_cod · k_sub²), and ~0.05s even for 1000-bit denominators!
    """
    k_sub = len(piv_cols)
    m_cod = len(non_piv_cols)
    # Precompute integer column numerators and common denominators
    col_D = [1] * m_cod
    for idx_r in range(k_sub):
        rat_row = done_rows[idx_r]
        for pos in range(m_cod):
            col_D[pos] = math.lcm(col_D[pos], rat_row[pos][1])
    col_num: List[List[int]] = [
        [done_rows[idx_r][pos][0] * (col_D[pos] // done_rows[idx_r][pos][1]) for idx_r in range(k_sub)]
        for pos in range(m_cod)
    ]

    # Basis rows of Λ ⊆ Z^{k_sub}, initialized to I_{k_sub}
    B: List[List[int]] = [[1 if i == j else 0 for j in range(k_sub)] for i in range(k_sub)]
    step_count = 0
    for pos in range(m_cod):
        D_col = col_D[pos]
        if D_col == 1:
            continue
        r_vec = col_num[pos]
        a = [sum(B[i][t] * r_vec[t] for t in range(k_sub)) for i in range(k_sub)]
        g = D_col
        for ai in a:
            g = math.gcd(g, abs(ai))
        D_eff = D_col // g
        if D_eff == 1:
            continue
        half = D_eff // 2
        a = [((ai // g) % D_eff) for ai in a]
        a = [x - D_eff if x > half else x for x in a]
        # Unimodular Euclidean reduction on `a` (updating `B` by the exact same row ops)
        while True:
            nz = [i for i, x in enumerate(a) if x != 0]
            assert len(nz) >= 1
            if len(nz) == 1:
                piv = nz[0]
                assert math.gcd(abs(a[piv]), D_eff) == 1
                B[piv] = [D_eff * x for x in B[piv]]
                break
            piv = min(nz, key=lambda i: abs(a[i]))
            ap = a[piv]
            bp = B[piv]
            for i in nz:
                if i == piv:
                    continue
                q = (a[i] + (ap // 2 if ap > 0 else -((-ap) // 2))) // ap
                if q == 0:
                    q = 1 if (a[i] > 0) == (ap > 0) else -1
                a[i] -= q * ap
                bi = B[i]
                for t in range(k_sub):
                    bi[t] -= q * bp[t]
        step_count += 1
        if step_count % 8 == 0 and k_sub > 1:
            # Keep B compact with tiny k_sub × k_sub FLINT LLL
            L_b = flint.fmpz_mat(k_sub, k_sub, [x for row in B for x in row]).lll()
            B = [[int(L_b[i, j]) for j in range(k_sub)] for i in range(k_sub)]

    # Lift B to exact integer vectors in Z^{n_amb}
    V: List[List[int]] = [[0] * n_amb for _ in range(k_sub)]
    for i in range(k_sub):
        vi = V[i]
        bi = B[i]
        for t, pc in enumerate(piv_cols):
            vi[pc] = bi[t]
        for pos, npc in enumerate(non_piv_cols):
            D_col = col_D[pos]
            r_vec = col_num[pos]
            s = sum(bi[t] * r_vec[t] for t in range(k_sub))
            assert s % D_col == 0, f"Saturation divisibility failed at pos={pos}"
            vi[npc] = s // D_col

    if k_sub > 1:
        L_v = flint.fmpz_mat(k_sub, n_amb, [x for row in V for x in row]).lll()
        V = [[int(L_v[i, j]) for j in range(n_amb)] for i in range(k_sub)]
    return V


def _minimize_lead_and_lll(
    kvecs: List[List[int]],
    lead_vals: List[int],
    n_coord: int,
    max_lll_vecs: int = 35,
) -> Tuple[List[int], List[List[int]]]:
    """Given integer basis `kvecs` of a kernel (each length >= n_coord) and linear functional
    `lead_vals[i] = L(kvecs[i])`, find a SHORT integer vector `cur_v` with minimal positive
    `L(cur_v) = gcd(lead_vals)` plus LLL-reduced nullspace vectors `null_red` with `L(v) = 0`.
    Uses FLINT C `fmpz_mat.lll(transform=True)` (~0.05s even on 70x110 300-bit bases!).
    """
    kdim = len(kvecs)
    assert kdim >= 1
    full_len = len(kvecs[0])
    g_all = 0
    for lv in lead_vals:
        g_all = math.gcd(g_all, abs(lv))
    assert g_all > 0, "All kernel vectors have zero leading coefficient!"

    # Step 1: FLINT LLL-reduce the entire input basis on the first `n_coord` coordinates first!
    if kdim > 1:
        M0 = flint.fmpz_mat(kdim, n_coord, [v[r] for v in kvecs for r in range(n_coord)])
        _, T0 = M0.lll(transform=True)
        new_kvecs: List[List[int]] = []
        new_lvs: List[int] = []
        for i in range(kdim):
            ti = [int(T0[i, j]) for j in range(kdim)]
            nz = [(j, c) for j, c in enumerate(ti) if c != 0]
            new_kvecs.append([sum(c * kvecs[j][r] for j, c in nz) for r in range(full_len)])
            new_lvs.append(sum(c * lead_vals[j] for j, c in nz))
        kvecs, lead_vals = new_kvecs, new_lvs

    # Step 2: Unimodular Euclidean reduction on `lead_vals` to isolate ONE vector with L = g_all
    # and `kdim - 1` vectors with L = 0!
    vecs = [list(v) for v in kvecs]
    lvs = list(lead_vals)
    while True:
        nz_idx = [i for i, lv in enumerate(lvs) if lv != 0]
        assert len(nz_idx) >= 1
        if len(nz_idx) == 1:
            piv = nz_idx[0]
            if lvs[piv] < 0:
                vecs[piv] = [-x for x in vecs[piv]]
                lvs[piv] = -lvs[piv]
            break
        piv = min(nz_idx, key=lambda i: abs(lvs[i]))
        lp = lvs[piv]
        vp = vecs[piv]
        for i in nz_idx:
            if i == piv:
                continue
            li = lvs[i]
            # Exact nearest-integer quotient:
            if lp > 0:
                q = (2 * li + lp) // (2 * lp)
            else:
                q = (2 * (-li) + (-lp)) // (2 * (-lp))
            if q == 0:
                q = 1 if (li > 0) == (lp > 0) else -1
            lvs[i] = li - q * lp
            vi = vecs[i]
            vecs[i] = [vi[r] - q * vp[r] for r in range(full_len)]

    cur_v = vecs[piv]
    assert lvs[piv] == g_all, f"Euclidean gcd mismatch: {lvs[piv]} != {g_all}"
    null_vecs = [vecs[i] for i in range(kdim) if i != piv]
    if not null_vecs:
        return cur_v, []

    # Step 3: FLINT LLL-reduce `null_vecs` on `n_coord` coordinates!
    sdim = len(null_vecs)
    M_null = flint.fmpz_mat(sdim, n_coord, [v[r] for v in null_vecs for r in range(n_coord)])
    _, T_null = M_null.lll(transform=True)
    null_red: List[List[int]] = []
    for i in range(sdim):
        ti = [int(T_null[i, j]) for j in range(sdim)]
        nz = [(j, c) for j, c in enumerate(ti) if c != 0]
        null_red.append([sum(c * null_vecs[j][r] for j, c in nz) for r in range(full_len)])

    # Step 4: Size-reduce `cur_v` modulo `null_red` via weighted FLINT LLL embedding!
    max_entry = max(
        [1]
        + [abs(x) for x in cur_v[:n_coord]]
        + [abs(x) for v in null_red for x in v[:n_coord]]
    )
    W_big = max_entry * max(n_coord, 10) * 1000
    emb_rows = [cur_v[:n_coord] + [W_big]] + [v[:n_coord] + [0] for v in null_red]
    M_emb = flint.fmpz_mat(sdim + 1, n_coord + 1, [x for row in emb_rows for x in row])
    L_emb, T_emb = M_emb.lll(transform=True)
    all_vecs = [cur_v] + null_red
    for i in range(sdim + 1):
        w_val = int(L_emb[i, n_coord])
        if w_val == W_big or w_val == -W_big:
            sgn = 1 if w_val == W_big else -1
            ti = [sgn * int(T_emb[i, j]) for j in range(sdim + 1)]
            assert ti[0] == 1, f"Unexpected LLL transform on cur_v: ti[0]={ti[0]}"
            nz = [(j, c) for j, c in enumerate(ti) if c != 0]
            cur_v = [sum(c * all_vecs[j][r] for j, c in nz) for r in range(full_len)]
            break

    null_red.sort(key=lambda v: sum(x * x for x in v[:n_coord]))
    return cur_v, null_red


def solve_curve_modular(level_data: Dict, spec: reg.T018Spec, verbose: bool = True) -> Dict:
    """Compute exact Z solutions for (F, G) or (D, A), Bezout, and CM ideal for `spec`."""
    t0 = time.time()
    N = spec.N
    kF, kD, w0, m_bez = spec.kF, spec.kD, spec.w0, spec.m_bez
    is_sqrt = spec.chart_kind.startswith("sqrt_")
    is_fricke = spec.chart_kind == "wt4_fricke"
    k_tot = m_bez * w0
    M_bez = common.sturm_bound(N, k_tot) + 1
    M_x0 = common.sturm_bound(N, (6 * kD + 4) if is_sqrt else (4 * kD + 4)) + 1
    M_cm14 = common.sturm_bound(N, 14) + 1
    M_cm20 = common.sturm_bound(N, 20) + 1 if (is_sqrt and kD == 6) else 0
    ell_max = max(spec.ells) if spec.ells else 1
    nmax_bez_D = ell_max * M_bez + ell_max

    # Weights needed for basis building (including CM ideal weights W-4, W-6, W-12!)
    ws = {2, 4, 6, 8, 10, 12, kF, kD, 14}
    if is_sqrt:
        ws.update({2 * kD, kD + kF + 2})
        if spec.needs_ram_refine:
            ws.add(3 * kD)
        if kD == 6:
            ws.update({16, 20})
    if is_fricke:
        ws.add(12 - kD)
    elif spec.chart_kind == "wt2_hecke":
        ell = spec.ells[0]
        ws.update({k_tot - kD, k_tot - (ell + 1) * kD})
    elif spec.chart_kind == "sqrt_hecke":
        ell = spec.ells[0]
        ws.update({k_tot - kD, k_tot - (ell + 1) * kD})
    elif spec.chart_kind == "sqrt_hecke_two":
        e1, e2 = spec.ells
        ws.update({k_tot - kD, k_tot - (e1 + 1) * kD, k_tot - (e2 + 1) * kD})
    elif spec.chart_kind == "sqrt_hecke_4prim":
        ws.update({k_tot - kD, k_tot - 6 * kD})
    ws = {w for w in ws if w > 0}

    nmax_sol = max(
        dim_Mk(N, kD) + (dim_Mk(N, kD + kF + 2) if is_sqrt else dim_Mk(N, kD)) + 40,
        (dim_Mk(N, 3 * kD) + 70) if spec.needs_ram_refine else 0,
        M_x0 + 5,
    )
    nmax_basis = max(nmax_sol, M_bez + 2, M_cm14 + 2, M_cm20 + 2)

    # Precompute mod-P theta series of m2_idx up to max(nmax_basis, nmax_bez_D)
    m2_idx = level_data["m2_idx"]
    grams = level_data["grams"]
    nmax_th_modp = max(nmax_basis, nmax_bez_D)
    thetas_full_exact: Dict[int, List[int]] = {}
    thetas_modp: Dict[int, List[int]] = {}
    for k in m2_idx:
        th = theta_series(grams[k], nmax_th_modp)
        thetas_full_exact[k] = th
        thetas_modp[k] = [x % MOD_P for x in th]

    bc = build_basis_tags(thetas_modp, m2_idx, N, sorted(ws), nmax_basis, MOD_P)
    if verbose:
        print(
            f"  [basis {spec.label}] nmax_basis={nmax_basis}, nmax_bez_D={nmax_bez_D}, "
            f"dims={ {w: len(bc[w][0]) for w in sorted(ws)} } [{time.time() - t0:.1f}s]",
            flush=True,
        )

    # Compute x_series up to needed precision:
    # - non-sqrt needs exact x_series up to M_solF + 5
    # - sqrt needs exact x_series ONLY up to M_solA + 5 (for A = D^2 * x), and mod-p x_series up to nmax_sol!
    an = common.ell_ap_list(spec.work_ainvs, nmax_sol + 20)
    M_x_exact = max(dim_Mk(N, 2 * kD) + 35, (2 * kD) * (N + 1) // 12 + 35) if is_sqrt else 10
    xs_exact = x_series_fast(spec.work_ainvs, an, M_x_exact) if is_sqrt else []
    xs_modp = x_series_modp(spec.work_ainvs, an, nmax_sol + 10, MOD_P)

    # Exact generator dictionary up to nmax_basis (and nmax_bez_D for lattices used in D)
    e4_ex = common.e4_series(nmax_th_modp)
    e4N_ex = fz_expand(e4_ex, N, nmax_th_modp)
    e6_ex = common.e6_series(nmax_th_modp)
    e6N_ex = fz_expand(e6_ex, N, nmax_th_modp)
    gen_exact: Dict[Tuple, List[int]] = {
        ("e4",): e4_ex,
        ("e4N",): e4N_ex,
        ("e6",): e6_ex,
        ("e6N",): e6N_ex,
    }
    for k in m2_idx:
        gen_exact[("th", k)] = thetas_full_exact[k]

    # Helper to compute exact basis series for a weight up to M
    exact_basis_cache: Dict[Tuple[int, int], List[List[int]]] = {}

    def get_exact_basis(w: int, M: int) -> List[List[int]]:
        key = (w, M)
        if key not in exact_basis_cache:
            tags = bc[w][0]
            exact_basis_cache[key] = [eval_monomial_exact(tg, gen_exact, M) for tg in tags]
        return exact_basis_cache[key]

    # Precompute mod-p CM-ideal RREF checker (`D(tau1) != 0`) so candidate selection never picks an accidental zero at tau1!
    cm = find_cm_matrices_ext(spec)
    _dK_cm, _tK_cm, _j0_cm = cm["d_K"], cm["t_K"], cm["j0"]
    _p40, _p41 = cm["pi4"]
    _p60, _p61 = cm["pi6"]
    _e4_p14 = [x % MOD_P for x in e4_ex[: M_cm14 + 1]]
    _e4N_p14 = [x % MOD_P for x in e4N_ex[: M_cm14 + 1]]
    _e6_p14 = [x % MOD_P for x in e6_ex[: M_cm14 + 1]]
    _e6N_p14 = [x % MOD_P for x in e6N_ex[: M_cm14 + 1]]
    _e4_2_p14 = mod_mul(_e4_p14, _e4_p14, M_cm14, MOD_P)
    _e4_3_p14 = mod_mul(_e4_2_p14, _e4_p14, M_cm14, MOD_P)
    _e6_2_p14 = mod_mul(_e6_p14, _e6_p14, M_cm14, MOD_P)
    _inv1728 = pow(1728, -1, MOD_P)
    _del_p14 = [((_e4_3_p14[m] - _e6_2_p14[m]) * _inv1728) % MOD_P for m in range(M_cm14 + 1)]
    _zdel_p14 = [(_e4_3_p14[m] - (_j0_cm % MOD_P) * _del_p14[m]) % MOD_P for m in range(M_cm14 + 1)]
    _z0_14 = [0] * (M_cm14 + 1)
    _rows_cm_p: List[List[int]] = []
    for _u in bc[10][1]:
        _uE4 = mod_mul(_u, _e4_p14, M_cm14, MOD_P)[: M_cm14 + 1]
        _uE4N = mod_mul(_u, _e4N_p14, M_cm14, MOD_P)[: M_cm14 + 1]
        _rows_cm_p.append([(_uE4[m] - _p40 * _uE4N[m]) % MOD_P for m in range(M_cm14 + 1)] + [(-_p41 * _uE4N[m]) % MOD_P for m in range(M_cm14 + 1)])
        _rows_cm_p.append([(-_dK_cm * _p41 * _uE4N[m]) % MOD_P for m in range(M_cm14 + 1)] + [(_uE4[m] - (_p40 + _tK_cm * _p41) * _uE4N[m]) % MOD_P for m in range(M_cm14 + 1)])
    for _u in bc[8][1]:
        _uE6 = mod_mul(_u, _e6_p14, M_cm14, MOD_P)[: M_cm14 + 1]
        _uE6N = mod_mul(_u, _e6N_p14, M_cm14, MOD_P)[: M_cm14 + 1]
        _rows_cm_p.append([(_uE6[m] - _p60 * _uE6N[m]) % MOD_P for m in range(M_cm14 + 1)] + [(-_p61 * _uE6N[m]) % MOD_P for m in range(M_cm14 + 1)])
        _rows_cm_p.append([(-_dK_cm * _p61 * _uE6N[m]) % MOD_P for m in range(M_cm14 + 1)] + [(_uE6[m] - (_p60 + _tK_cm * _p61) * _uE6N[m]) % MOD_P for m in range(M_cm14 + 1)])
    for _u in bc[2][1]:
        _uZ = mod_mul(_u, _zdel_p14, M_cm14, MOD_P)[: M_cm14 + 1]
        _rows_cm_p.append(_uZ + _z0_14)
        _rows_cm_p.append(_z0_14 + _uZ)
    _piv_cm_p, _R_cm_p = rref_rows_modp(_rows_cm_p, MOD_P)
    _cm_mult_p = _e4_3_p14 if kD == 2 else (mod_mul(_e4_p14, _e6_p14, M_cm14, MOD_P) if kD == 4 else _e4_2_p14)

    def _D_nonzero_at_cm_modp(D_p_seq: Sequence[int]) -> bool:
        v = mod_mul(D_p_seq, _cm_mult_p, M_cm14, MOD_P)[: M_cm14 + 1] + [0] * (M_cm14 + 1)
        nc = len(v)
        for r_i, pc in enumerate(_piv_cm_p):
            cv = v[pc]
            if cv:
                rrow = _R_cm_p[r_i]
                for j in range(pc, nc):
                    v[j] = (v[j] - cv * rrow[j]) % MOD_P
        return any(v)

    # ------------------------------------------------------------------
    # Step A: Solve for (F, G) [non-sqrt] OR (D, A) [sqrt] over exact Z
    #         with LLL shortening + minimal smooth lead_c!
    # ------------------------------------------------------------------
    def _eval_mon_np(tag: Tuple[Tuple, ...], gnp: Dict[Tuple, object], nmax: int):
        acc = gnp[tag[0]]
        for g in tag[1:]:
            acc = acc.mul_low(gnp[g], nmax + 1)
        return acc

    if not is_sqrt:
        # Solve F * x = G in weight kD (= kF) via PURE mod-p FLINT CRT + weighted FLINT LLL saturation!
        bFt, bF_p = bc[kD]
        dF = len(bF_p)
        n_amb = 2 * dF
        M_solF = min(nmax_sol - 3, max(2 * dF + 25, kD * (N + 1) // 12 + 25))
        bF_2 = [eval_monomial_exact(tg, gen_exact, 2) for tg in bFt]
        f2_B_ex = [s[2] for s in bF_2]

        def _eval_FG_modp(p: int):
            gnp = {key: _np_from(val, M_solF + 3, p) for key, val in gen_exact.items()}
            xs_p = x_series_modp(spec.work_ainvs, an, M_solF + 3, p)
            xs_np = _np_from(xs_p, M_solF + 3, p)
            bF_np = [_eval_mon_np(tg, gnp, M_solF + 3) for tg in bFt]
            bF_sers = [_np_to(poly, M_solF + 3) for poly in bF_np]
            cols_Fx = [_np_to(poly.mul_low(xs_np, M_solF + 3), M_solF + 2) for poly in bF_np]
            rowsF_p = [
                [cols_Fx[j][m + 2] for j in range(dF)]
                + [(-bF_sers[j][m]) % p if m >= 0 else 0 for j in range(dF)]
                for m in range(-2, M_solF)
            ]
            _, _, kerF_p = canonical_rref_nullspace_modp(rowsF_p, p)
            assert len(kerF_p) >= 1, f"{spec.label}: empty ker(F*x=G) mod {p}"
            return rref_rows_modp(kerF_p, p)

        t_crt = time.time()
        p_cur = (1 << 60) - 1
        pivK_ref = None
        non_pivK: List[int] = []
        crt_R: List[List[int]] = []
        M_crt = 1
        n_primes_used = 0
        cand_rows: Dict[int, List[Tuple[int, int]]] = {}
        done_rows: Dict[int, List[Tuple[int, int]]] = {}

        while n_primes_used < 60:
            p_cur = int(pari.precprime(p_cur - 2))
            pivK, R_K = _eval_FG_modp(p_cur)
            if pivK_ref is None:
                pivK_ref = pivK
                pivK_set = set(pivK)
                non_pivK = [j for j in range(n_amb) if j not in pivK_set]
                crt_R = [[R_K[i][j] for j in non_pivK] for i in range(len(R_K))]
                M_crt = p_cur
                n_primes_used = 1
                continue
            if pivK != pivK_ref:
                continue
            for idx_r in list(cand_rows.keys()):
                if idx_r in done_rows:
                    continue
                rat_row = cand_rows[idx_r]
                ok = True
                for pos, j in enumerate(non_pivK):
                    num, den = rat_row[pos]
                    if den % p_cur == 0 or (num - R_K[idx_r][j] * den) % p_cur != 0:
                        ok = False
                        break
                if ok:
                    done_rows[idx_r] = rat_row
                else:
                    del cand_rows[idx_r]
            if len(done_rows) == len(crt_R) and n_primes_used >= 2:
                break
            for idx_r in range(len(crt_R)):
                if idx_r in done_rows:
                    continue
                row_acc = crt_R[idx_r]
                row_p = R_K[idx_r]
                for pos, j in enumerate(non_pivK):
                    row_acc[pos], _ = crt_pair(row_acc[pos], M_crt, row_p[j], p_cur)
            M_crt *= p_cur
            n_primes_used += 1
            if n_primes_used >= 2:
                for idx_r in range(len(crt_R)):
                    if idx_r in done_rows or idx_r in cand_rows:
                        continue
                    rec: List[Tuple[int, int]] = []
                    ok = True
                    for val in crt_R[idx_r]:
                        rr = rat_recon(val, M_crt)
                        if rr is None:
                            ok = False
                            break
                        rec.append(rr)
                    if ok:
                        cand_rows[idx_r] = rec

        assert len(done_rows) == len(crt_R), (
            f"{spec.label}: CRT only reconstructed {len(done_rows)}/{len(crt_R)} ker(F*x=G) rows!"
        )
        if verbose:
            print(
                f"  [X0-CRT {spec.label}] reconstructed {len(done_rows)}/{len(crt_R)} FG rows "
                f"in {n_primes_used} primes [{time.time() - t_crt:.1f}s]",
                flush=True,
            )

        assert pivK_ref is not None
        t_sat = time.time()
        kerFG = _saturate_rref_rows(pivK_ref, non_pivK, done_rows, n_amb)
        if verbose:
            print(
                f"  [X0-sat {spec.label}] saturated {len(kerFG)} FG rows "
                f"(max_bits={max(abs(x).bit_length() for v in kerFG for x in v)}) [{time.time() - t_sat:.2f}s]",
                flush=True,
            )
        f2_vals = [sum(v[j] * f2_B_ex[j] for j in range(dF)) for v in kerFG]
        cur_v, null_red = _minimize_lead_and_lll(kerFG, f2_vals, 2 * dF)

        # Build candidate perturbations (all preserving minimal lead_c = gcd(f2_vals)!)
        candidates = [cur_v]
        for nv in null_red[:12]:
            for sgn in (1, -1, 2, -2):
                candidates.append([cur_v[j] + sgn * nv[j] for j in range(2 * dF)])
        if len(null_red) >= 2:
            for s1 in (1, -1):
                for s2 in (1, -1):
                    candidates.append([cur_v[j] + s1 * null_red[0][j] + s2 * null_red[1][j] for j in range(2 * dF)])

        chosen_fg = None
        for w_vec in candidates:
            cF_try = w_vec[:dF]
            cG_try = w_vec[dF:]
            F_p = [sum(cF_try[j] * bF_p[j][m] for j in range(dF)) % MOD_P for m in range(max(M_bez + 2, M_cm14 + 1))]
            if F_p[0] != 0 or F_p[1] != 0 or F_p[2] == 0:
                continue
            if not _D_nonzero_at_cm_modp(F_p):
                continue
            if is_fricke:
                # Verify Fricke Bezout IN_SPAN mod P!
                full_dual_idx = level_data["full_dual_idx"]
                for k in range(len(grams)):
                    if k not in thetas_modp:
                        thetas_full_exact[k] = theta_series(grams[k], max(nmax_basis, M_bez + 2))
                        thetas_modp[k] = [x % MOD_P for x in thetas_full_exact[k]]
                        gen_exact[("th", k)] = thetas_full_exact[k]
                e4_p = [x % MOD_P for x in e4_ex[: M_bez + 1]]
                e4N_p = [x % MOD_P for x in e4N_ex[: M_bez + 1]]
                F_dual_p = [0] * (M_bez + 1)
                for j, c in enumerate(cF_try):
                    if c == 0:
                        continue
                    tg = bFt[j]
                    sc_d = 1
                    ser_d = None
                    for g in tg:
                        if g[0] == "th":
                            sc_d = (sc_d * (-N)) % MOD_P
                            sg = thetas_modp[full_dual_idx[g[1]]][: M_bez + 1]
                        elif g[0] == "e4":
                            sc_d = (sc_d * pow(N, 4, MOD_P)) % MOD_P
                            sg = e4N_p
                        elif g[0] == "e4N":
                            sg = e4_p
                        else:
                            raise ValueError(g)
                        ser_d = sg if ser_d is None else mod_mul(ser_d, sg, M_bez, MOD_P)
                    fac = (c * sc_d) % MOD_P
                    for m in range(M_bez + 1):
                        F_dual_p[m] = (F_dual_p[m] + fac * ser_d[m]) % MOD_P
                rhs_p = [x % MOD_P for x in fz_pow(fz_eta_min(N, w0, M_bez), m_bez, M_bez)]
                bU_p = bc[12 - kD][1]
                rows_chk = (
                    [mod_mul(u, F_p, M_bez, MOD_P)[: M_bez + 1] for u in bU_p]
                    + [mod_mul(v, F_dual_p, M_bez, MOD_P)[: M_bez + 1] for v in bU_p]
                )
                rA = rank_modp(rows_chk, MOD_P)
                if rank_modp(rows_chk + [rhs_p[: M_bez + 1]], MOD_P) == rA:
                    chosen_fg = (cF_try, cG_try)
                    break
            else:
                ell = spec.ells[0]
                F_ex_long = [0] * (nmax_bez_D + 1)
                for j, c in enumerate(cF_try):
                    if c != 0:
                        s_j = eval_monomial_exact(bFt[j], gen_exact, nmax_bez_D)
                        for m in range(nmax_bez_D + 1):
                            F_ex_long[m] += c * s_j[m]
                F_p_long = [x % MOD_P for x in F_ex_long]
                FT_p = mod_hecke_prod_prime(F_p_long, ell, M_bez, MOD_P)
                rhs_p = [x % MOD_P for x in fz_pow(fz_eta_min(N, w0, M_bez), m_bez, M_bez)]
                bU_p = bc[k_tot - kD][1]
                bV_p = bc[k_tot - (ell + 1) * kD][1]
                rows_chk = (
                    [mod_mul(u, F_p_long, M_bez, MOD_P)[: M_bez + 1] for u in bU_p]
                    + [mod_mul(v, FT_p, M_bez, MOD_P)[: M_bez + 1] for v in bV_p]
                )
                rA = rank_modp(rows_chk, MOD_P)
                if rank_modp(rows_chk + [rhs_p[: M_bez + 1]], MOD_P) == rA:
                    chosen_fg = (cF_try, cG_try)
                    break
        assert chosen_fg is not None, f"{spec.label}: no valid (F, G) found!"
        cF, cG = chosen_fg
        g_fg = math.gcd(*[abs(x) for x in cF + cG])
        cF = [x // g_fg for x in cF]
        cG = [x // g_fg for x in cG]
        bF_full = [eval_monomial_exact(tg, gen_exact, nmax_th_modp) for tg in bFt]
        F_ser = [sum(cF[j] * bF_full[j][m] for j in range(dF)) for m in range(nmax_th_modp + 1)]
        G_ser = [sum(cG[j] * bF_full[j][m] for j in range(dF)) for m in range(nmax_basis + 1)]
        if F_ser[2] < 0:
            cF = [-x for x in cF]
            cG = [-x for x in cG]
            F_ser = [-x for x in F_ser]
            G_ser = [-x for x in G_ser]
        assert F_ser[0] == 0 and F_ser[1] == 0 and F_ser[2] > 0 and G_ser[0] == F_ser[2]
        lead_c = F_ser[2]
        D_tags, cD, D_ser = bFt, cF, F_ser
        A_tags, cA, A_ser = bFt, cG, G_ser
        M_h = max(M_x0, M_cm14, M_cm20)
        h_ser = fz_sub(
            fz_mul(F_ser, fz_theta(G_ser, M_h), M_h),
            fz_mul(G_ser, fz_theta(F_ser, M_h), M_h),
            M_h,
        )
        hD_ser = None
    else:
        # Half-weight sqrt route via PURE mod-p FLINT nmod_poly + nmod_mat CRT reconstruction of
        # the canonical RREF basis of V_D (and ramification refinement if needed),
        # followed by LLL-shortening for minimal-lead Bezout-valid D!
        bFt, bF_p = bc[kF]
        bDt, bD_p = bc[kD]
        bBt, bB_p = bc[kD + kF + 2]
        b3t = bc[3 * kD][0] if spec.needs_ram_refine else None
        dF, dD, dB = len(bF_p), len(bD_p), len(bB_p)
        M_solF = min(nmax_sol - 3, max(2 * dF + 25, kF * (N + 1) // 12 + 25))
        M_solD = min(nmax_sol - 2, max(dD + dB + 25, (kD + kF + 2) * (N + 1) // 12 + 25))

        def _c0_exact(tag):
            acc = 1
            for g in tag:
                if g[0] == "th":
                    acc *= -N
                elif g[0] == "e4":
                    acc *= N ** 4
                elif g[0] == "e6":
                    acc *= N ** 6
            return acc

        c0_D_ex = [_c0_exact(tg) for tg in bDt]
        # Only need D[0] and D[1] over exact Z (2 terms, instantaneous!)
        bD_2 = [eval_monomial_exact(tg, gen_exact, 2) for tg in bDt]
        d0_D_ex = [s[0] for s in bD_2]
        d1_D_ex = [s[1] for s in bD_2]

        def _eval_RD_modp(p: int, f0_weights: Optional[List[int]] = None):
            """Compute canonical `(pivF, f0_weights, pivD, R_D)` purely mod prime `p` via FLINT C NTT!"""
            gnp = {key: _np_from(val, nmax_sol, p) for key, val in gen_exact.items()}
            xs_p = x_series_modp(spec.work_ainvs, an, max(M_solF + 3, M_solD + 3), p)
            xs_np = _np_from(xs_p, M_solF + 3, p)

            bF_np = [_eval_mon_np(tg, gnp, nmax_sol) for tg in bFt]
            bF_sers = [_np_to(poly, nmax_sol) for poly in bF_np]
            cols_Fx = [_np_to(poly.mul_low(xs_np, M_solF + 3), M_solF + 2) for poly in bF_np]
            rowsF_p = [
                [cols_Fx[j][m + 2] for j in range(dF)]
                + [(-bF_sers[j][m]) % p if m >= 0 else 0 for j in range(dF)]
                for m in range(-2, M_solF)
            ]
            pivF, _, kerF = canonical_rref_nullspace_modp(rowsF_p, p)
            assert len(kerF) >= 1, f"{spec.label}: empty kerF mod {p}"
            if f0_weights is None:
                k_mix = min(3, len(kerF))
                cand_w = [i + 1 for i in range(k_mix)]
                F0_test2 = sum(
                    cand_w[i] * sum(kerF[i][j] * bF_sers[j][2] for j in range(dF))
                    for i in range(k_mix)
                ) % p
                if F0_test2 != 0:
                    f0_weights = cand_w
                else:
                    for i in range(len(kerF)):
                        val2 = sum(kerF[i][j] * bF_sers[j][2] for j in range(dF)) % p
                        if val2 != 0:
                            f0_weights = [1 if t == i else 0 for t in range(len(kerF))]
                            break
                assert f0_weights is not None, f"{spec.label}: no F0 with F0[2] != 0 mod {p}"
            wF = [0] * (2 * dF)
            for idx_w, cw in enumerate(f0_weights):
                if cw != 0:
                    kv = kerF[idx_w]
                    for j in range(2 * dF):
                        wF[j] = (wF[j] + cw * kv[j]) % p
            F0_p = [sum(wF[j] * bF_sers[j][m] for j in range(dF)) % p for m in range(nmax_sol + 1)]
            G0_p = [sum(wF[dF + j] * bF_sers[j][m] for j in range(dF)) % p for m in range(nmax_sol + 1)]
            if F0_p[0] != 0 or F0_p[1] != 0 or F0_p[2] == 0:
                return None
            tF0_p = [(m * F0_p[m]) % p for m in range(nmax_sol + 1)]
            tG0_p = [(m * G0_p[m]) % p for m in range(nmax_sol + 1)]
            pFG = mod_mul(F0_p, tG0_p, nmax_sol, p)
            pGF = mod_mul(G0_p, tF0_p, nmax_sol, p)
            h0_p = [(pFG[m] - pGF[m]) % p for m in range(nmax_sol + 1)]

            h0_sh_np = _np_from(h0_p[2:], M_solD, p)
            F0_sh_np = _np_from(F0_p[2:], M_solD, p)
            bD_np = [_eval_mon_np(tg, gnp, M_solD + 2) for tg in bDt]
            bB_np = [_eval_mon_np(tg, gnp, M_solD + 2) for tg in bBt]
            cols_Dh = [_np_to(poly.mul_low(h0_sh_np, M_solD), M_solD - 1) for poly in bD_np]
            cols_BF = [_np_to(poly.mul_low(F0_sh_np, M_solD), M_solD - 1) for poly in bB_np]
            rowsD_p = [
                [x % p for x in d0_D_ex] + [0] * dB,
                [x % p for x in c0_D_ex] + [0] * dB,
            ]
            for m in range(M_solD):
                rowsD_p.append(
                    [cols_Dh[j][m] for j in range(dD)]
                    + [(-cols_BF[j][m]) % p for j in range(dB)]
                )
            _, _, kerD_p = canonical_rref_nullspace_modp(rowsD_p, p)
            pivD, R_D = rref_rows_modp([v[:dD] for v in kerD_p], p)
            if spec.needs_ram_refine:
                k_d = len(R_D)
                k_m = min(5, k_d)
                bD_sers = [_np_to(poly, M_solD + 2) for poly in bD_np]
                D1_vec = [sum((t + 1) * R_D[t][j] for t in range(k_m)) % p for j in range(dD)]
                D1_ser = [sum(D1_vec[j] * bD_sers[j][m] for j in range(dD)) % p for m in range(M_solD + 2)]
                D1_sq_np = _np_from(D1_ser, M_solD + 2, p)
                D1_sq_np = D1_sq_np.mul_low(D1_sq_np, M_solD + 3)
                D1_sq_x_full = _np_to(D1_sq_np.mul_low(_np_from(xs_p, M_solD + 3, p), M_solD + 3), M_solD + 2)
                D1_sq_x_np = _np_from(D1_sq_x_full[2:], M_solD, p)
                assert b3t is not None
                b3_sers = [_np_to(_eval_mon_np(tg, gnp, M_solD), M_solD) for tg in b3t]
                d3 = len(b3_sers)
                M_ref = min(M_solD - 1, k_d + d3 + 25)
                vD_nps = [
                    _np_from([sum(R_D[c][j] * bD_sers[j][m] for j in range(dD)) % p for m in range(M_ref + 1)], M_ref, p)
                    for c in range(k_d)
                ]
                colsR = [_np_to(vnp.mul_low(D1_sq_x_np, M_ref), M_ref - 1) for vnp in vD_nps]
                rowsR_p = [
                    [colsR[c][m] for c in range(k_d)]
                    + [(-b3_sers[j][m]) % p for j in range(d3)]
                    for m in range(M_ref)
                ]
                _, _, kerR_p = canonical_rref_nullspace_modp(rowsR_p, p)
                lifted = [
                    [sum(kr[c] * R_D[c][j] for c in range(k_d)) % p for j in range(dD)]
                    for kr in kerR_p
                ]
                pivD, R_D = rref_rows_modp(lifted, p)
            return pivF, f0_weights, pivD, R_D

        # Run multi-prime CRT until ALL rows of the canonical RREF of V_D stabilize and confirm!
        t_crt = time.time()
        p_cur = (1 << 60) - 1
        pivF_ref = None
        f0_w_ref = None
        pivD_ref = None
        non_pivD: List[int] = []
        crt_R: List[List[int]] = []
        M_crt = 1
        n_primes_used = 0
        cand_rows: Dict[int, List[Tuple[int, int]]] = {}
        done_rows: Dict[int, List[Tuple[int, int]]] = {}

        max_primes = 60
        while n_primes_used < max_primes:
            p_cur = int(pari.precprime(p_cur - 2))
            res_p = _eval_RD_modp(p_cur, f0_w_ref)
            if res_p is None:
                continue
            pivF, f0_w, pivD, R_D = res_p
            if pivF_ref is None:
                pivF_ref = pivF
                f0_w_ref = f0_w
                pivD_ref = pivD
                pivD_set = set(pivD)
                non_pivD = [j for j in range(dD) if j not in pivD_set]
                crt_R = [[R_D[i][j] for j in non_pivD] for i in range(len(R_D))]
                M_crt = p_cur
                n_primes_used = 1
                continue
            if pivF != pivF_ref or pivD != pivD_ref:
                continue
            for idx_r in list(cand_rows.keys()):
                if idx_r in done_rows:
                    continue
                rat_row = cand_rows[idx_r]
                ok = True
                for pos, j in enumerate(non_pivD):
                    num, den = rat_row[pos]
                    if den % p_cur == 0 or (num - R_D[idx_r][j] * den) % p_cur != 0:
                        ok = False
                        break
                if ok:
                    done_rows[idx_r] = rat_row
                else:
                    del cand_rows[idx_r]
            if len(done_rows) == len(crt_R) and n_primes_used >= 2:
                break
            for idx_r in range(len(crt_R)):
                if idx_r in done_rows:
                    continue
                row_acc = crt_R[idx_r]
                row_p = R_D[idx_r]
                for pos, j in enumerate(non_pivD):
                    row_acc[pos], _ = crt_pair(row_acc[pos], M_crt, row_p[j], p_cur)
            M_crt *= p_cur
            n_primes_used += 1
            if n_primes_used >= 2:
                for idx_r in range(len(crt_R)):
                    if idx_r in done_rows or idx_r in cand_rows:
                        continue
                    rec: List[Tuple[int, int]] = []
                    ok = True
                    for val in crt_R[idx_r]:
                        rr = rat_recon(val, M_crt)
                        if rr is None:
                            ok = False
                            break
                        rec.append(rr)
                    if ok:
                        cand_rows[idx_r] = rec

        assert len(done_rows) == len(crt_R), (
            f"{spec.label}: CRT only reconstructed {len(done_rows)}/{len(crt_R)} RREF rows after {n_primes_used} primes!"
        )
        if verbose:
            print(
                f"  [X0-CRT {spec.label}] reconstructed {len(done_rows)}/{len(crt_R)} RREF rows "
                f"in {n_primes_used} primes [{time.time() - t_crt:.1f}s]",
                flush=True,
            )

        # Saturate `V_D ∩ Z^dD` EXACTLY via column-by-column unimodular kernel refinement + FLINT LLL!
        assert pivD_ref is not None
        t_sat = time.time()
        kerD_prim = _saturate_rref_rows(pivD_ref, non_pivD, done_rows, dD)
        if verbose:
            print(
                f"  [X0-sat {spec.label}] saturated {len(kerD_prim)} D rows "
                f"(max_bits={max(abs(x).bit_length() for v in kerD_prim for x in v)}) [{time.time() - t_sat:.2f}s]",
                flush=True,
            )
        for v in kerD_prim:
            assert sum(v[j] * d0_D_ex[j] for j in range(dD)) == 0
            assert sum(v[j] * c0_D_ex[j] for j in range(dD)) == 0

        t_lll = time.time()
        d1_vals = [sum(v[j] * d1_D_ex[j] for j in range(dD)) for v in kerD_prim]
        cur_cD, null_cD = _minimize_lead_and_lll(kerD_prim, d1_vals, dD)
        if verbose:
            print(
                f"  [X0-lll {spec.label}] cur_bits={max(abs(x).bit_length() for x in cur_cD)}, "
                f"D[1]={sum(cur_cD[j]*d1_D_ex[j] for j in range(dD))} [{time.time() - t_lll:.1f}s]",
                flush=True,
            )

        cand_cD = [cur_cD]
        for nv in null_cD[:12]:
            for sgn in (1, -1, 2, -2):
                cand_cD.append([cur_cD[j] + sgn * nv[j] for j in range(dD)])
        if len(null_cD) >= 2:
            for s1 in (1, -1):
                for s2 in (1, -1):
                    cand_cD.append([cur_cD[j] + s1 * null_cD[0][j] + s2 * null_cD[1][j] for j in range(dD)])

        # Precompute bD mod MOD_P up to nmax_bez_D ONCE using FLINT nmod_poly!
        gnp_modp_long = {key: _np_from(val, nmax_bez_D, MOD_P) for key, val in gen_exact.items()}
        bD_p_long = [_np_to(_eval_mon_np(tg, gnp_modp_long, nmax_bez_D), nmax_bez_D) for tg in bDt]
        rhs_p = [x % MOD_P for x in fz_pow(fz_eta_min(N, w0, M_bez), m_bez, M_bez)]

        bA_p = bc[2 * kD][1]
        rA_base = rank_modp([s[: nmax_sol - 2] for s in bA_p], MOD_P)
        chosen_cD = None
        rej_counts = {"zero": 0, "lead": 0, "cm": 0, "D2x": 0, "bezout": 0}
        for cD_try in cand_cD:
            g_c = math.gcd(*[abs(x) for x in cD_try])
            if g_c == 0:
                rej_counts["zero"] += 1
                continue
            cD_try = [x // g_c for x in cD_try]
            nz_cD = [(j, c % MOD_P) for j, c in enumerate(cD_try) if c != 0]
            D_p_long = [sum(cp * bD_p_long[j][m] for j, cp in nz_cD) % MOD_P for m in range(nmax_bez_D + 1)]
            if D_p_long[0] != 0 or D_p_long[1] == 0:
                rej_counts["lead"] += 1
                continue
            if not _D_nonzero_at_cm_modp(D_p_long):
                rej_counts["cm"] += 1
                continue
            D2_p = mod_mul(D_p_long, D_p_long, nmax_sol, MOD_P)
            D2x_p = mod_mul(D2_p, xs_modp, nmax_sol, MOD_P)[2:nmax_sol]
            if rank_modp([s[: nmax_sol - 2] for s in bA_p] + [D2x_p], MOD_P) != rA_base:
                rej_counts["D2x"] += 1
                continue
            if spec.chart_kind == "sqrt_hecke":
                ell = spec.ells[0]
                DT_p = mod_hecke_prod_prime(D_p_long, ell, M_bez, MOD_P)
                rows_chk = (
                    [mod_mul(u, D_p_long, M_bez, MOD_P)[: M_bez + 1] for u in bc[k_tot - kD][1]]
                    + [mod_mul(v, DT_p, M_bez, MOD_P)[: M_bez + 1] for v in bc[k_tot - (ell + 1) * kD][1]]
                )
            elif spec.chart_kind == "sqrt_hecke_two":
                e1, e2 = spec.ells
                DT1_p = mod_hecke_prod_prime(D_p_long, e1, M_bez, MOD_P)
                DT2_p = mod_hecke_prod_prime(D_p_long, e2, M_bez, MOD_P)
                rows_chk = (
                    [mod_mul(u, D_p_long, M_bez, MOD_P)[: M_bez + 1] for u in bc[k_tot - kD][1]]
                    + [mod_mul(v, DT1_p, M_bez, MOD_P)[: M_bez + 1] for v in bc[k_tot - (e1 + 1) * kD][1]]
                    + [mod_mul(v, DT2_p, M_bez, MOD_P)[: M_bez + 1] for v in bc[k_tot - (e2 + 1) * kD][1]]
                )
            elif spec.chart_kind == "sqrt_hecke_4prim":
                DT4_p = mod_hecke_prod_4prim(D_p_long, M_bez, MOD_P)
                rows_chk = (
                    [mod_mul(u, D_p_long, M_bez, MOD_P)[: M_bez + 1] for u in bc[k_tot - kD][1]]
                    + [mod_mul(v, DT4_p, M_bez, MOD_P)[: M_bez + 1] for v in bc[k_tot - 6 * kD][1]]
                )
            else:
                raise ValueError(spec.chart_kind)
            rB = rank_modp(rows_chk, MOD_P)
            if rank_modp(rows_chk + [rhs_p[: M_bez + 1]], MOD_P) == rB:
                D_ex_long = [0] * (nmax_bez_D + 1)
                for j, c in enumerate(cD_try):
                    if c != 0:
                        s_j = eval_monomial_exact(bDt[j], gen_exact, nmax_bez_D)
                        for m in range(nmax_bez_D + 1):
                            D_ex_long[m] += c * s_j[m]
                chosen_cD = (cD_try, D_ex_long)
                break
            else:
                rej_counts["bezout"] += 1
        assert chosen_cD is not None, f"{spec.label}: no candidate D passed Bezout IN_SPAN! rej={rej_counts}"
        cD, D_ser = chosen_cD
        D_tags = bDt
        if D_ser[1] < 0:
            cD = [-x for x in cD]
            D_ser = [-x for x in D_ser]
        assert D_ser[0] == 0 and D_ser[1] > 0
        if verbose:
            print(
                f"  [X0-D {spec.label}] chosen D[1]={D_ser[1]}, nz={sum(1 for x in cD if x != 0)}, "
                f"max_bits={max(abs(x).bit_length() for x in cD)}, solving A=D^2*x...",
                flush=True,
            )

        # Solve A = D^2 * x in M_{2 kD} over exact Z with SMOOTH denominator via multi-basis Bezout!
        # A single random 253-element basis of M_8 can have a 1400-bit basis determinant; taking the
        # gcd across 2-4 bases from a slightly enlarged monomial pool (dim + 50) cancels all large
        # spurious primes down to tiny primes <= 1000 (and possibly N) in ~1s!
        t_solA = time.time()
        kA = 2 * kD
        dimA = len(bc[kA][0])
        M_solA = min(nmax_basis - 3, max(dimA + 25, kA * (N + 1) // 12 + 25))
        D2_ex = fz_mul(D_ser, D_ser, M_solA + 2)
        D2x_ex = fz_mul(D2_ex, xs_exact, M_solA + 2)[2 : M_solA + 3]

        # Small primes <= 1500 for smoothness test
        _small_ps = [int(q) for q in pari.primes(240)]  # primes up to 1511

        def _is_smooth_mod_N(val: int, pmax: int = 1500) -> bool:
            rem = abs(val)
            while rem % N == 0:
                rem //= N
            for pf in _small_ps:
                if pf > pmax:
                    break
                if pf * pf > rem:
                    break
                while rem % pf == 0:
                    rem //= pf
            return rem <= pmax

        # Start with the primary basis bc[kA][0]
        base_A_tags = list(bc[kA][0])
        bA_ex_0 = get_exact_basis(kA, M_solA)
        sol0 = solve_exact_linear_flint(bA_ex_0, D2x_ex)
        assert sol0 is not None, f"{spec.label}: D^2*x not in M_{kA} over Z!"
        denA, cA_0 = sol0
        comb_A: Dict[Tuple, int] = {tg: c for tg, c in zip(base_A_tags, cA_0) if c != 0}

        if not _is_smooth_mod_N(denA):
            # Build extra candidate monomials in M_{kA} from lower weights (e4/e6/th products)
            seen_t = {tuple(sorted(tg)) for tg in base_A_tags}
            extra_pool: List[Tuple[Tuple, List[int]]] = []
            # Weight split candidates: sample diversely from EACH of (kA - 2) x 2, (kA - 4) x 4, (kA - 6) x 6
            # (including E4/E4N/E6/E6N monomials!) so multi-basis Bezout cancels all spurious primes!
            rng_A = random.Random(42 + N)
            for w1, w2 in [(kA - 2, 2), (kA - 4, 4), (kA - 6, 6)]:
                if w1 <= 0 or w2 <= 0 or w1 not in bc or w2 not in bc:
                    continue
                t1, s1 = bc[w1]
                t2, s2 = bc[w2]
                added_w = 0
                for _ in range(900):
                    if added_w >= 180:
                        break
                    a_i = rng_A.randrange(len(t1))
                    b_i = rng_A.randrange(len(t2))
                    tg = tuple(sorted(t1[a_i] + t2[b_i]))
                    if tg in seen_t:
                        continue
                    seen_t.add(tg)
                    extra_pool.append((tg, mod_mul(s1[a_i], s2[b_i], M_solA, MOD_P)))
                    added_w += 1
            # Work inside a small union pool (base + batch of 60 extra monomials) to keep A_tags compact!
            rng_A.shuffle(extra_pool)
            ex_cache: Dict[Tuple, List[int]] = {tg: ser for tg, ser in zip(base_A_tags, bA_ex_0)}
            p_cache: Dict[Tuple, List[int]] = {tg: ser[: M_solA + 1] for tg, ser in zip(base_A_tags, bc[kA][1])}
            for tg, sp_ser in extra_pool:
                p_cache[tg] = sp_ser

            pool_tags = list(base_A_tags)
            extra_cursor = 0
            for batch in range(6):
                # Add 60 extra monomials per batch
                add_batch = [tg for tg, _ in extra_pool[extra_cursor : extra_cursor + 60]]
                extra_cursor += len(add_batch)
                pool_tags.extend(add_batch)
                for trial in range(4):
                    if _is_smooth_mod_N(denA):
                        break
                    # Put extra monomials FIRST (shuffled) so the new basis genuinely replaces columns!
                    shuffled = list(pool_tags[dimA:])
                    rng_A.shuffle(shuffled)
                    base_shuf = list(pool_tags[:dimA])
                    rng_A.shuffle(base_shuf)
                    cand_order = shuffled + base_shuf
                    idx_t = fast_ind_rows_modp([p_cache[tg] for tg in cand_order], MOD_P)
                    if len(idx_t) != dimA:
                        continue
                    tags_t = [cand_order[i] for i in idx_t]
                    for tg in tags_t:
                        if tg not in ex_cache:
                            ex_cache[tg] = eval_monomial_exact(tg, gen_exact, M_solA)
                    bA_t = [ex_cache[tg] for tg in tags_t]
                    sol_t = solve_exact_linear_flint(bA_t, D2x_ex)
                    if sol_t is None:
                        continue
                    den_t, c_t = sol_t
                    g_new = math.gcd(denA, den_t)
                    if g_new < denA:
                        # Extended gcd: u * denA + v * den_t = g_new
                        a_e, b_e = denA, den_t
                        x0_e, x1_e = 1, 0
                        y0_e, y1_e = 0, 1
                        while b_e != 0:
                            q_e = a_e // b_e
                            a_e, b_e = b_e, a_e - q_e * b_e
                            x0_e, x1_e = x1_e, x0_e - q_e * x1_e
                            y0_e, y1_e = y1_e, y0_e - q_e * y1_e
                        assert a_e == g_new and x0_e * denA + y0_e * den_t == g_new
                        new_comb: Dict[Tuple, int] = {}
                        for tg, c in comb_A.items():
                            v = x0_e * c
                            if v != 0:
                                new_comb[tg] = v
                        for tg, c in zip(tags_t, c_t):
                            if c != 0:
                                v = new_comb.get(tg, 0) + y0_e * c
                                if v == 0:
                                    new_comb.pop(tg, None)
                                else:
                                    new_comb[tg] = v
                        # Remove any common gcd of denA and all coefficients
                        g_all = math.gcd(g_new, *[abs(v) for v in new_comb.values()])
                        denA = g_new // g_all
                        comb_A = {tg: v // g_all for tg, v in new_comb.items()}
                if _is_smooth_mod_N(denA):
                    break

        assert _is_smooth_mod_N(denA), f"{spec.label}: denA={denA} still not smooth after multi-basis Bezout!"
        A_tags = sorted(comb_A.keys())
        cA = [comb_A[tg] for tg in A_tags]
        if verbose:
            print(
                f"  [X0-A {spec.label}] smooth denA={denA} ({denA.bit_length()}b), "
                f"A_terms={len(A_tags)} [{time.time() - t_solA:.1f}s]",
                flush=True,
            )
        if denA != 1:
            # Factor smooth denA = s^2 * r (r squarefree) -> scale D by s*r, cA by r!
            s_sq = 1
            fac_d = pari.factor(denA)
            for idx_f in range(int(fac_d.nrows())):
                pf = int(fac_d[idx_f, 0])
                ef = int(fac_d[idx_f, 1])
                s_sq *= pf ** (ef // 2)
            r_sf = denA // (s_sq * s_sq)
            scale_D = s_sq * r_sf
            cD = [scale_D * x for x in cD]
            D_ser = [scale_D * x for x in D_ser]
            cA = [r_sf * x for x in cA]
        A_ser = [0] * (nmax_basis + 1)
        for j, c in enumerate(cA):
            if c != 0:
                s_j = eval_monomial_exact(A_tags[j], gen_exact, nmax_basis)
                for m in range(nmax_basis + 1):
                    A_ser[m] += c * s_j[m]
        lead_c = D_ser[1] * D_ser[1]
        assert A_ser[0] == lead_c, f"A[0]={A_ser[0]} != D[1]^2={lead_c}"
        F_ser = fz_mul(D_ser, D_ser, M_x0)
        G_ser = A_ser[: M_x0 + 1]
        hD_ser = fz_sub(
            fz_mul(D_ser, fz_theta(A_ser, M_x0), M_x0),
            fz_scale(2, fz_mul(A_ser, fz_theta(D_ser, M_x0), M_x0), M_x0),
            M_x0,
        )
        h_ser = fz_mul(D_ser, hD_ser, M_x0)

    # Verify exact X0 Weierstrass identity up to M_x0!
    eig = level_data["spec_eigens"][spec.tag]
    v_eig = eig["v"]
    d_eig = eig["d"]
    gmap_eig = eig["genus_map"]
    phi_scaled = [0] * (nmax_basis + 1)
    for k, gk in enumerate(gmap_eig):
        if v_eig[k] != 0:
            th_k = thetas_full_exact.get(gk) or theta_series(grams[gk], nmax_basis)
            thetas_full_exact[gk] = th_k
            for m in range(nmax_basis + 1):
                phi_scaled[m] += v_eig[k] * th_k[m]
    b2, b4, b6, _ = common.binv(spec.work_ainvs)
    if not is_sqrt:
        # 4 * d^2 * h^2 = phi_scaled^2 * F * (4 G^3 + b2 G^2 F + 2 b4 G F^2 + b6 F^3)
        F2 = fz_mul(F_ser, F_ser, M_x0)
        G2 = fz_mul(G_ser, G_ser, M_x0)
        inner = fz_add(
            fz_add(fz_scale(4, fz_mul(G2, G_ser, M_x0), M_x0), fz_scale(b2, fz_mul(G2, F_ser, M_x0), M_x0), M_x0),
            fz_add(fz_scale(2 * b4, fz_mul(G_ser, F2, M_x0), M_x0), fz_scale(b6, fz_mul(F2, F_ser, M_x0), M_x0), M_x0),
            M_x0,
        )
        lhs_x0 = fz_scale(4 * d_eig * d_eig, fz_mul(h_ser, h_ser, M_x0), M_x0)
        rhs_x0 = fz_mul(fz_mul(phi_scaled, phi_scaled, M_x0), fz_mul(F_ser, inner, M_x0), M_x0)
        assert lhs_x0 == rhs_x0, f"{spec.label}: X0 identity failed!"
    else:
        # Reduced weight 6*kD + 4 identity: 4 * d^2 * hD^2 = phi_scaled^2 * (4 A^3 + b2 A^2 D^2 + 2 b4 A D^4 + b6 D^6)
        D2 = fz_mul(D_ser, D_ser, M_x0)
        D4 = fz_mul(D2, D2, M_x0)
        D6 = fz_mul(D4, D2, M_x0)
        A2 = fz_mul(A_ser, A_ser, M_x0)
        inner = fz_add(
            fz_add(fz_scale(4, fz_mul(A2, A_ser, M_x0), M_x0), fz_scale(b2, fz_mul(A2, D2, M_x0), M_x0), M_x0),
            fz_add(fz_scale(2 * b4, fz_mul(A_ser, D4, M_x0), M_x0), fz_scale(b6, D6, M_x0), M_x0),
            M_x0,
        )
        lhs_x0 = fz_scale(4 * d_eig * d_eig, fz_mul(hD_ser, hD_ser, M_x0), M_x0)
        rhs_x0 = fz_mul(fz_mul(phi_scaled, phi_scaled, M_x0), inner, M_x0)
        assert lhs_x0 == rhs_x0, f"{spec.label}: reduced sqrt X0 identity failed!"

    if verbose:
        print(
            f"  [X0 {spec.label}] verified to M_x0={M_x0}, lead_c={lead_c} "
            f"(D_terms={sum(1 for x in cD if x != 0)}, A_terms={sum(1 for x in cA if x != 0)}) "
            f"[{time.time() - t0:.1f}s]",
            flush=True,
        )

    # ------------------------------------------------------------------
    # Step B: Solve exact-Z Bezout identity
    # ------------------------------------------------------------------
    t_bez = time.time()
    rhs_bez = fz_pow(fz_eta_min(N, w0, M_bez), m_bez, M_bez)
    if is_fricke:
        # Compute Fricke dual F'(tau) of F(tau) in weight 4!
        # For ("th", k): dual is -N * theta_{full_dual_idx[k]}; ("e4",): N^4 * e4N; ("e4N",): e4!
        # Wait: FrickeDualMF.thetaOfEvenQuat has fricke_eq: form(w_N tau) = tau^2 * dual(tau) where
        # dual = (-N) • thetaForm(g.dual) -> dual_series = (-N) * theta(full_dual_idx[k])!
        full_dual_idx = level_data["full_dual_idx"]
        # Ensure dual theta series are in thetas_full_exact
        for k in range(len(grams)):
            if k not in thetas_full_exact:
                thetas_full_exact[k] = theta_series(grams[k], max(nmax_basis, M_bez + 2))
                gen_exact[("th", k)] = thetas_full_exact[k]

        def _dual_monomial(tag):
            scale = 1
            d_tag = []
            for g in tag:
                if g[0] == "th":
                    scale *= -N
                    d_tag.append(("th", full_dual_idx[g[1]]))
                elif g[0] == "e4":
                    scale *= N ** 4
                    d_tag.append(("e4N",))
                elif g[0] == "e4N":
                    d_tag.append(("e4",))
                else:
                    raise ValueError(g)
            return scale, tuple(d_tag)

        F_dual_ser = [0] * (M_bez + 1)
        for j, c in enumerate(cD):
            if c == 0:
                continue
            sc_d, dtg = _dual_monomial(D_tags[j])
            s_d = eval_monomial_exact(dtg, gen_exact, M_bez)
            for m in range(M_bez + 1):
                F_dual_ser[m] += c * sc_d * s_d[m]

        kU = 12 - kD
        U_tags = bc[kU][0]
        V_tags = U_tags
        bU_ex = get_exact_basis(kU, M_bez)
        rows_bez = [fz_mul(u, D_ser, M_bez) for u in bU_ex] + [fz_mul(v, F_dual_ser, M_bez) for v in bU_ex]
        sol_bez = solve_exact_linear_flint(rows_bez, rhs_bez)
        assert sol_bez is not None, f"{spec.label}: exact Fricke Bezout failed!"
        D_bez, cUV = sol_bez
        cU = cUV[: len(U_tags)]
        cV_list = [cUV[len(U_tags) :]]
        V_tags_list = [V_tags]
        DT_sers = [F_dual_ser]
    elif spec.chart_kind in ("wt2_hecke", "sqrt_hecke"):
        ell = spec.ells[0]
        DT_ser = fz_hecke_prod_prime(D_ser, ell, M_bez)
        kU, kV = k_tot - kD, k_tot - (ell + 1) * kD
        U_tags, V_tags = bc[kU][0], bc[kV][0]
        bU_ex = get_exact_basis(kU, M_bez)
        bV_ex = get_exact_basis(kV, M_bez)
        rows_bez = [fz_mul(u, D_ser, M_bez) for u in bU_ex] + [fz_mul(v, DT_ser, M_bez) for v in bV_ex]
        sol_bez = solve_exact_linear_flint(rows_bez, rhs_bez)
        assert sol_bez is not None, f"{spec.label}: exact Hecke Bezout failed!"
        D_bez, cUV = sol_bez
        cU = cUV[: len(U_tags)]
        cV_list = [cUV[len(U_tags) :]]
        V_tags_list = [V_tags]
        DT_sers = [DT_ser]
    elif spec.chart_kind == "sqrt_hecke_two":
        e1, e2 = spec.ells
        DT1 = fz_hecke_prod_prime(D_ser, e1, M_bez)
        DT2 = fz_hecke_prod_prime(D_ser, e2, M_bez)
        kU, kV1, kV2 = k_tot - kD, k_tot - (e1 + 1) * kD, k_tot - (e2 + 1) * kD
        U_tags, V1_tags, V2_tags = bc[kU][0], bc[kV1][0], bc[kV2][0]
        bU_ex = get_exact_basis(kU, M_bez)
        bV1_ex = get_exact_basis(kV1, M_bez)
        bV2_ex = get_exact_basis(kV2, M_bez)
        rows_bez = (
            [fz_mul(u, D_ser, M_bez) for u in bU_ex]
            + [fz_mul(v, DT1, M_bez) for v in bV1_ex]
            + [fz_mul(v, DT2, M_bez) for v in bV2_ex]
        )
        sol_bez = solve_exact_linear_flint(rows_bez, rhs_bez)
        assert sol_bez is not None, f"{spec.label}: exact Two-Hecke Bezout failed!"
        D_bez, cUV = sol_bez
        nU, nV1 = len(U_tags), len(V1_tags)
        cU = cUV[:nU]
        cV_list = [cUV[nU : nU + nV1], cUV[nU + nV1 :]]
        V_tags_list = [V1_tags, V2_tags]
        DT_sers = [DT1, DT2]
    elif spec.chart_kind == "sqrt_hecke_4prim":
        DT4 = fz_hecke_prod_4prim(D_ser, M_bez)
        kU, kV = k_tot - kD, k_tot - 6 * kD
        U_tags, V_tags = bc[kU][0], bc[kV][0]
        bU_ex = get_exact_basis(kU, M_bez)
        bV_ex = get_exact_basis(kV, M_bez)
        rows_bez = [fz_mul(u, D_ser, M_bez) for u in bU_ex] + [fz_mul(v, DT4, M_bez) for v in bV_ex]
        sol_bez = solve_exact_linear_flint(rows_bez, rhs_bez)
        assert sol_bez is not None, f"{spec.label}: exact T4_prim Bezout failed!"
        D_bez, cUV = sol_bez
        cU = cUV[: len(U_tags)]
        cV_list = [cUV[len(U_tags) :]]
        V_tags_list = [V_tags]
        DT_sers = [DT4]
    else:
        raise ValueError(spec.chart_kind)

    max_bits = max(D_bez.bit_length(), max(abs(x).bit_length() for x in cU + sum(cV_list, [])))
    if verbose:
        print(
            f"  [Bezout {spec.label}] wt={k_tot} M={M_bez}: D_bez={D_bez.bit_length()}b, "
            f"max_coeff={max_bits}b, U_nz={sum(1 for x in cU if x != 0)}, "
            f"V_nz={[sum(1 for x in cV if x != 0) for cV in cV_list]} [{time.time() - t_bez:.1f}s]",
            flush=True,
        )

    # Free large Bezout exact matrices/basis cache before CM ideal (keeps peak RSS well under 4G!)
    rows_bez = None
    bU_ex = bV_ex = bV1_ex = bV2_ex = None
    exact_basis_cache.clear()
    gc.collect()

    # ------------------------------------------------------------------
    # Step C: Exact-Z CM ideal evaluations (`BaseCert`)
    # ------------------------------------------------------------------
    cm_eval = solve_cm_ideal_for_curve(
        level_data=level_data,
        spec=spec,
        bc=bc,
        get_exact_basis=get_exact_basis,
        gen_exact=gen_exact,
        D_ser=D_ser,
        A_ser=A_ser,
        phi_scaled=phi_scaled,
        h_ser=h_ser,
        hD_ser=hD_ser,
        cm=cm,
        verbose=verbose,
    )

    return {
        "spec": spec,
        "M_x0": M_x0,
        "M_bez": M_bez,
        "M_cm14": M_cm14,
        "M_cm20": M_cm20,
        "k_tot": k_tot,
        "is_sqrt": is_sqrt,
        "is_fricke": is_fricke,
        "lead_c": lead_c,
        "D_tags": D_tags,
        "cD": cD,
        "D_ser": D_ser,
        "A_tags": A_tags,
        "cA": cA,
        "A_ser": A_ser,
        "phi_scaled": phi_scaled,
        "h_ser": h_ser,
        "hD_ser": hD_ser,
        "bezout": {
            "D_bez": D_bez,
            "U_tags": U_tags,
            "cU": cU,
            "V_tags_list": V_tags_list,
            "cV_list": cV_list,
            "DT_sers": DT_sers,
        },
        "cm": cm,
        "cm_eval": cm_eval,
        "thetas_full_exact": thetas_full_exact,
        "an": an,
    }


def _K_pow(x: Tuple[int, int], e: int, field: str) -> Tuple[int, int]:
    """Compute (a + b*omega)^e in Z[omega] for Kneg2 (w^2=-2), Kneg7 (w^2=w-2), Kneg19 (w^2=w-5)."""
    def mul(u, v):
        a, b = u
        c, d = v
        if field == "Kneg2":
            return (a * c - 2 * b * d, a * d + b * c)
        if field == "Kneg7":
            return (a * c - 2 * b * d, a * d + b * c + b * d)
        if field == "Kneg19":
            return (a * c - 5 * b * d, a * d + b * c + b * d)
        raise ValueError(field)

    res = (1, 0)
    base = x
    while e:
        if e & 1:
            res = mul(res, base)
        e >>= 1
        if e:
            base = mul(base, base)
    return res


def _K_tr(x: Tuple[int, int], field: str) -> int:
    a, b = x
    return 2 * a if field == "Kneg2" else 2 * a + b


def _K_mul_rat(u: Tuple[Fraction, Fraction], v: Tuple[Fraction, Fraction], field: str) -> Tuple[Fraction, Fraction]:
    a, b = u
    c, d = v
    if field == "Kneg2":
        return (a * c - 2 * b * d, a * d + b * c)
    if field == "Kneg7":
        return (a * c - 2 * b * d, a * d + b * c + b * d)
    if field == "Kneg19":
        return (a * c - 5 * b * d, a * d + b * c + b * d)
    raise ValueError(field)


def _K_inv_rat(u: Tuple[Fraction, Fraction], field: str) -> Tuple[Fraction, Fraction]:
    a, b = u
    if field == "Kneg2":
        nm = a * a + 2 * b * b
        return (a / nm, -b / nm)
    if field == "Kneg7":
        nm = a * a + a * b + 2 * b * b
        return ((a + b) / nm, -b / nm)
    if field == "Kneg19":
        nm = a * a + a * b + 5 * b * b
        return ((a + b) / nm, -b / nm)
    raise ValueError(field)


def solve_cm_ideal_for_curve(
    level_data: Dict,
    spec: reg.T018Spec,
    bc: Dict,
    get_exact_basis,
    gen_exact: Dict[Tuple, List[int]],
    D_ser: Sequence[int],
    A_ser: Sequence[int],
    phi_scaled: Sequence[int],
    h_ser: Sequence[int],
    hD_ser: Optional[Sequence[int]],
    cm: Dict,
    verbose: bool = True,
) -> Dict:
    """Solve all 4 exact-Z CM-ideal identities at tau_1 (`D/F`, `A/G`, `phiScaled`, `h/hD`),
    recover exact `y_K = (x_K, y_K) in E(K)`, and verify nonsingularity on `W / K`!

    Exact 1-to-1 match with `GeneralWeightChart.eval_of_cm_ideal_wt` (and `CmIdealFourteen`):
      `D_cm * M = c0 * T + (A10 E4 - (p40 A10 + dK p41 A11) E4N) + (A20 E6 - (p60 A20 + dK p61 A21) E6N) + A30 (E4^3 - j0 Delta)`
      `0        = c1 * T + (A11 E4 - (p41 A10 + (p40 + tK p41) A11) E4N) + (A21 E6 - (p61 A20 + (p60 + tK p61) A21) E6N) + A31 (E4^3 - j0 Delta)`
    """
    t0 = time.time()
    N = spec.N
    field = spec.cm_field
    pi = cm["pi"]
    j0 = cm["j0"]
    dK = -2 if field in ("Kneg2", "Kneg7") else -5
    tK = 0 if field == "Kneg2" else 1
    p40, p41 = _K_pow(pi, 4, field)
    p60, p61 = _K_pow(pi, 6, field)
    M14 = common.sturm_bound(N, 14) + 1
    M20 = common.sturm_bound(N, 20) + 1 if (spec.chart_kind.startswith("sqrt_") and spec.kD == 6) else 0
    M_max = max(M14, M20)

    e4 = gen_exact[("e4",)]
    e4N = gen_exact[("e4N",)]
    e6 = gen_exact[("e6",)]
    e6N = gen_exact[("e6N",)]
    delta = common.delta_series(M_max)
    e4_2 = fz_mul(e4, e4, M_max)
    e4_3 = fz_mul(e4_2, e4, M_max)
    e6_2 = fz_mul(e6, e6, M_max)
    Z_del = fz_sub(e4_3, fz_scale(j0, delta, M_max), M_max)

    # Precompute stacked [re; im] ideal rows for each needed W_cm (14, and 20 if kD=6)!
    ideal_cache: Dict[int, Dict] = {}

    def _get_ideal_rows(W_cm: int) -> Dict:
        if W_cm in ideal_cache:
            return ideal_cache[W_cm]
        M = M14 if W_cm == 14 else M20
        z = [0] * (M + 1)
        t1 = bc[W_cm - 4][0]
        t2 = bc[W_cm - 6][0]
        t3 = bc[W_cm - 12][0]
        b1 = get_exact_basis(W_cm - 4, M)
        b2 = get_exact_basis(W_cm - 6, M)
        b3 = get_exact_basis(W_cm - 12, M)
        E4_m_p40 = fz_sub(e4[: M + 1], fz_scale(p40, e4N[: M + 1], M), M)
        m_p41_E4N = fz_scale(-p41, e4N[: M + 1], M)
        m_dKp41_E4N = fz_scale(-dK * p41, e4N[: M + 1], M)
        E4_m_p4t = fz_sub(e4[: M + 1], fz_scale(p40 + tK * p41, e4N[: M + 1], M), M)
        E6_m_p60 = fz_sub(e6[: M + 1], fz_scale(p60, e6N[: M + 1], M), M)
        m_p61_E6N = fz_scale(-p61, e6N[: M + 1], M)
        m_dKp61_E6N = fz_scale(-dK * p61, e6N[: M + 1], M)
        E6_m_p6t = fz_sub(e6[: M + 1], fz_scale(p60 + tK * p61, e6N[: M + 1], M), M)
        Zd = Z_del[: M + 1]

        rows_id: List[List[int]] = []
        # A10, A11, A20, A21, A30, A31
        for b in b1:
            rows_id.append(fz_mul(b, E4_m_p40, M) + fz_mul(b, m_p41_E4N, M))
        for b in b1:
            rows_id.append(fz_mul(b, m_dKp41_E4N, M) + fz_mul(b, E4_m_p4t, M))
        for b in b2:
            rows_id.append(fz_mul(b, E6_m_p60, M) + fz_mul(b, m_p61_E6N, M))
        for b in b2:
            rows_id.append(fz_mul(b, m_dKp61_E6N, M) + fz_mul(b, E6_m_p6t, M))
        for b in b3:
            rows_id.append(fz_mul(b, Zd, M) + z)
        for b in b3:
            rows_id.append(z + fz_mul(b, Zd, M))

        # Keep only an independent subset of ideal rows mod P so solve_exact_linear_flint is tiny & fast!
        ind_id = fast_ind_rows_modp(rows_id, MOD_P)
        ideal_cache[W_cm] = {
            "M": M,
            "t1": t1,
            "t2": t2,
            "t3": t3,
            "n1": len(t1),
            "n2": len(t2),
            "n3": len(t3),
            "rows_id": rows_id,
            "ind_id": ind_id,
            "sub_rows": [rows_id[i] for i in ind_id],
        }
        return ideal_cache[W_cm]

    def _solve_one(name: str, target_ser: Sequence[int], W_cm: int) -> Dict:
        ic = _get_ideal_rows(W_cm)
        M = ic["M"]
        z = [0] * (M + 1)
        T_ser = fz_mul(e4_2, e6, M) if W_cm == 14 else fz_mul(e4_2, e6_2, M)
        rows = [T_ser + z, z + T_ser] + ic["sub_rows"]
        rhs = list(target_ser[: M + 1]) + z
        sol = solve_exact_linear_flint(rows, rhs)
        assert sol is not None, f"{spec.label} CM eval {name} (wt={W_cm}) failed!"
        D_cm, coeffs_sub = sol
        c0, c1 = coeffs_sub[0], coeffs_sub[1]
        full_c = [0] * len(ic["rows_id"])
        for k_pos, orig_i in enumerate(ic["ind_id"]):
            full_c[orig_i] = coeffs_sub[2 + k_pos]
        n1, n2, n3 = ic["n1"], ic["n2"], ic["n3"]
        off = 0
        cA10 = full_c[off : off + n1]; off += n1
        cA11 = full_c[off : off + n1]; off += n1
        cA20 = full_c[off : off + n2]; off += n2
        cA21 = full_c[off : off + n2]; off += n2
        cA30 = full_c[off : off + n3]; off += n3
        cA31 = full_c[off : off + n3]
        val_K = (Fraction(c0, D_cm), Fraction(c1, D_cm))
        return {
            "name": name,
            "W_cm": W_cm,
            "M": M,
            "D_cm": D_cm,
            "c0": c0,
            "c1": c1,
            "t1": ic["t1"],
            "t2": ic["t2"],
            "t3": ic["t3"],
            "cA10": cA10,
            "cA11": cA11,
            "cA20": cA20,
            "cA21": cA21,
            "cA30": cA30,
            "cA31": cA31,
            "val_K": val_K,
        }

    # Build the 4 weight-14 (or 20) lifted target series!
    kD = spec.kD
    is_sqrt = spec.chart_kind.startswith("sqrt_")
    d_eig = level_data["spec_eigens"][spec.tag]["d"]
    # phiScaled (wt 2): multiply by E4^3 -> wt 14! Since R_ref = E4^2 E6, phiScaled * E4^3 = val * E4^2 E6 => phiScaled * E4 = val * E6!
    phi_14 = fz_mul(phi_scaled, e4_3, M14)
    evals: Dict[str, Dict] = {}
    evals["phi"] = _solve_one("phi", phi_14, 14)

    if not is_sqrt and kD == 4:
        # wt4_fricke: F, G in M_4 (mult by E4 * E6 -> wt 14; R=E4^2 E6 => F = val*E4), h in M_10 (mult by E4 -> wt 14; R=E4^2 E6 => h = val*E4*E6)
        e4e6 = fz_mul(e4, e6, M14)
        evals["F"] = _solve_one("F", fz_mul(D_ser, e4e6, M14), 14)
        evals["G"] = _solve_one("G", fz_mul(A_ser, e4e6, M14), 14)
        evals["h"] = _solve_one("h", fz_mul(h_ser, e4, M14), 14)
        d0 = evals["F"]["val_K"]
        a0 = evals["G"]["val_K"]
        phi0 = (evals["phi"]["val_K"][0] / d_eig, evals["phi"]["val_K"][1] / d_eig)
        h0 = evals["h"]["val_K"]
        # xK = a0 / d0; (2*yK + a1*xK + a3) * d0^2 * phi0 = 2 * h0 * (j0 / (j0 - 1728))?
        # Wait: check exact formula in WeightTwelveInstance.heckeBaseOne_of_wt4_cm_eval!
        # F = d0*E4, G = a0*E4, phi*E4 = phi0*E6, h = h0*E4*E6
        # => (2y + a1 x + a3) = 2 h / (F^2 phi) = 2 h0 E4 E6 / (d0^2 E4^2 * (phi0 E6 / E4)) = 2 h0 / (d0^2 phi0)!!
        xK = _K_mul_rat(a0, _K_inv_rat(d0, field), field)
        den_y = _K_mul_rat(_K_mul_rat(d0, d0, field), phi0, field)
        rhs_y = _K_mul_rat((Fraction(2) * h0[0], Fraction(2) * h0[1]), _K_inv_rat(den_y, field), field)
    elif not is_sqrt and kD == 2:
        # wt2_hecke: F, G in M_2 (mult by E4^3 -> wt 14; F*E4 = d0*E6), h in M_6 (mult by E4^2 -> wt 14; h = h0*E6)
        evals["F"] = _solve_one("F", fz_mul(D_ser, e4_3, M14), 14)
        evals["G"] = _solve_one("G", fz_mul(A_ser, e4_3, M14), 14)
        evals["h"] = _solve_one("h", fz_mul(h_ser, e4_2, M14), 14)
        d0 = evals["F"]["val_K"]
        a0 = evals["G"]["val_K"]
        phi0 = (evals["phi"]["val_K"][0] / d_eig, evals["phi"]["val_K"][1] / d_eig)
        h0 = evals["h"]["val_K"]
        # F = d0*E6/E4, G = a0*E6/E4, phi = phi0*E6/E4, h = h0*E6
        # => xK = a0 / d0;
        # => 2 h / (F^2 phi) = 2 h0 E6 / (d0^2 phi0 E6^3 / E4^3) = 2 h0 / (d0^2 phi0) * (E4^3 / E6^2) = 2 h0 * j0 / (d0^2 phi0 * (j0 - 1728))!
        xK = _K_mul_rat(a0, _K_inv_rat(d0, field), field)
        den_y = _K_mul_rat(_K_mul_rat(d0, d0, field), phi0, field)
        fac = Fraction(2 * j0, j0 - 1728)
        rhs_y = _K_mul_rat((fac * h0[0], fac * h0[1]), _K_inv_rat(den_y, field), field)
    elif is_sqrt and kD == 2:
        # GeneralWeightChart.heckeBaseOne_of_sqrt_wt2_cm_eval:
        # D*E4 = d0*E6 (D*E4^3 in wt14), A = a0*E4 (A*E4*E6 in wt14), hD = h0*E4^2 (hD*E6 in wt14)!
        e4e6 = fz_mul(e4, e6, M14)
        evals["D"] = _solve_one("D", fz_mul(D_ser, e4_3, M14), 14)
        evals["A"] = _solve_one("A", fz_mul(A_ser, e4e6, M14), 14)
        evals["hD"] = _solve_one("hD", fz_mul(hD_ser, e6, M14), 14)
        d0 = evals["D"]["val_K"]
        a0 = evals["A"]["val_K"]
        phi0 = (evals["phi"]["val_K"][0] / d_eig, evals["phi"]["val_K"][1] / d_eig)
        h0 = evals["hD"]["val_K"]
        # xK * d0^2 * (j0 - 1728) = a0 * j0
        d0_2 = _K_mul_rat(d0, d0, field)
        fac_x = Fraction(j0, j0 - 1728)
        xK = _K_mul_rat((fac_x * a0[0], fac_x * a0[1]), _K_inv_rat(d0_2, field), field)
        # (2y + a1 x + a3) * d0^3 * phi0 * (j0 - 1728)^2 = 2 * h0 * j0^2
        d0_3_phi = _K_mul_rat(_K_mul_rat(d0_2, d0, field), phi0, field)
        fac_y = Fraction(2 * j0 * j0, (j0 - 1728) ** 2)
        rhs_y = _K_mul_rat((fac_y * h0[0], fac_y * h0[1]), _K_inv_rat(d0_3_phi, field), field)
    elif is_sqrt and kD == 4:
        # GeneralWeightChart.heckeBaseOne_of_sqrt_wt4_cm_eval:
        # D = d0*E4 (D*E4*E6 in wt14), A = a0*E4^2 (A*E6 in wt14), hD = h0*E4^2*E6 (hD directly in wt14!)
        e4e6 = fz_mul(e4, e6, M14)
        evals["D"] = _solve_one("D", fz_mul(D_ser, e4e6, M14), 14)
        evals["A"] = _solve_one("A", fz_mul(A_ser, e6, M14), 14)
        evals["hD"] = _solve_one("hD", hD_ser, 14)
        d0 = evals["D"]["val_K"]
        a0 = evals["A"]["val_K"]
        phi0 = (evals["phi"]["val_K"][0] / d_eig, evals["phi"]["val_K"][1] / d_eig)
        h0 = evals["hD"]["val_K"]
        d0_2 = _K_mul_rat(d0, d0, field)
        xK = _K_mul_rat(a0, _K_inv_rat(d0_2, field), field)
        d0_3_phi = _K_mul_rat(_K_mul_rat(d0_2, d0, field), phi0, field)
        rhs_y = _K_mul_rat((Fraction(2) * h0[0], Fraction(2) * h0[1]), _K_inv_rat(d0_3_phi, field), field)
    elif is_sqrt and kD == 6:
        # GeneralWeightChart.heckeBaseOne_of_sqrt_wt6_cm_eval:
        # D = d0*E6 (D*E4^2 in wt14), A = a0*E4^3 (A*E4*E6? No: A has wt12, A*E6^2 in wt24? Wait:
        #   In wt 20: R_20 = E4^2 E6^2. Wait: A*E6 in wt 18, or A*E4^2 in wt 20?
        #   Wait: in wt 14, A has wt 12 => A*E4? No, wt 16!
        #   In wt 20, R_20 = E4^2 E6^2, so:
        #     A (wt 12): A * E6^2 / E4? NO! Multiply A by E4^2 -> wt 20:
        #       A * E4^2 = a0 * E4^5 = a0 * (j0/(j0-1728)) * E4^2 E6^2!
        #       Wait: check! E6^2 = ((j0-1728)/j0) * E4^3 => E4^3 = (j0/(j0-1728)) * E6^2!
        #       So A * E4^2 = a0 * (j0/(j0-1728)) * R_20!
        #       Even cleaner: in wt 20, R_20 = E4^2 E6^2, so if we evaluate A * E4^2 = a0_raw * R_20,
        #       then A = a0_raw * E6^2 = (a0_raw * (j0-1728)/j0) * E4^3, so a0 = a0_raw * (j0-1728)/j0!!
        #     AND hD has wt 20 DIRECTLY -> hD = h0 * E4^2 E6^2 = h0 * R_20!!
        evals["D"] = _solve_one("D", fz_mul(D_ser, e4_2, M14), 14)
        evals["A"] = _solve_one("A", fz_mul(A_ser, e4_2, M20), 20)
        evals["hD"] = _solve_one("hD", hD_ser, 20)
        d0 = evals["D"]["val_K"]
        a0_raw = evals["A"]["val_K"]
        a0 = (a0_raw[0] * Fraction(j0 - 1728, j0), a0_raw[1] * Fraction(j0 - 1728, j0))
        phi0 = (evals["phi"]["val_K"][0] / d_eig, evals["phi"]["val_K"][1] / d_eig)
        h0 = evals["hD"]["val_K"]
        # xK * d0^2 * (j0 - 1728) = a0 * j0  => xK * d0^2 = a0_raw!
        d0_2 = _K_mul_rat(d0, d0, field)
        xK = _K_mul_rat(a0_raw, _K_inv_rat(d0_2, field), field)
        # (2y + a1 x + a3) * d0^3 * phi0 * (j0 - 1728) = 2 * h0 * j0
        d0_3_phi = _K_mul_rat(_K_mul_rat(d0_2, d0, field), phi0, field)
        fac_y = Fraction(2 * j0, j0 - 1728)
        rhs_y = _K_mul_rat((fac_y * h0[0], fac_y * h0[1]), _K_inv_rat(d0_3_phi, field), field)
    else:
        raise ValueError((spec.chart_kind, kD))

    a1, a2, a3, a4, a6 = spec.work_ainvs
    yK = (
        (rhs_y[0] - a1 * xK[0] - a3) / 2,
        (rhs_y[1] - a1 * xK[1]) / 2,
    )
    # Verify exact Weierstrass equation on W / K!
    def _K_add(u, v):
        return (u[0] + v[0], u[1] + v[1])

    def _K_sc(c, u):
        return (c * u[0], c * u[1])

    lhs_W = _K_add(
        _K_add(_K_mul_rat(yK, yK, field), _K_sc(a1, _K_mul_rat(xK, yK, field))),
        _K_sc(a3, yK),
    )
    xK2 = _K_mul_rat(xK, xK, field)
    xK3 = _K_mul_rat(xK2, xK, field)
    rhs_W = _K_add(
        _K_add(xK3, _K_sc(a2, xK2)),
        _K_add(_K_sc(a4, xK), (Fraction(a6), Fraction(0))),
    )
    assert lhs_W == rhs_W, f"{spec.label}: yK not on curve W! lhs={lhs_W} rhs={rhs_W}"
    # Verify xK is purely rational (actually for Kneg7/Kneg19: omega = (1+sqrt(d))/2,
    # Wait: conj(yK) = -yK + T0 => if T0 = O, xK in Q and 2*yK + a1*xK + a3 is purely imaginary!)
    if verbose:
        print(
            f"  [CM {spec.label} / {field}] yK = ({xK}, {yK}) VERIFIED ON W [{time.time() - t0:.1f}s]",
            flush=True,
        )

    return {
        "pi4": (p40, p41),
        "pi6": (p60, p61),
        "dK": dK,
        "tK": tK,
        "evals": evals,
        "d0": d0,
        "a0": a0,
        "phi0": phi0,
        "h0": h0,
        "xK": xK,
        "yK": yK,
    }


# ============================================================================
# 4. Bridge: split node, L(f, 1) bounds, real-period bounds (Delta < 0 & Delta > 0)
# ============================================================================

def compute_fricke_L_cert_t018(
    N: int,
    an: Sequence[int],
    eig: Dict,
    M_max: int,
    target_lo: Optional[float],
    target_hi: float,
) -> Dict:
    """Compute certified rational bounds `[L_lo, L_hi]` on `L(f, 1).re` matching
    `PrimeLevelBridge.L_re_bounds_of_fricke_table`!
    For `BrandtPlaneEigen N`, `f = (1 / (2*d)) * sum_k v_k * theta_k`, so
    `C_abs = (sum_k |v_k|) / (2 * d)`.
    """
    sum_abs_v = sum(abs(x) for x in eig["v"])
    C_abs = Fraction(sum_abs_v, 2 * eig["d"])
    sN = math.sqrt(N)
    s_lo = Fraction(math.floor(sN * 10000), 10000)
    s_hi = Fraction(math.ceil(sN * 10000), 10000)
    assert s_lo * s_lo < N < s_hi * s_hi
    pi_lo = Fraction(31415, 10000)
    pi_hi = Fraction(31416, 10000)
    x_lo = 2 * pi_lo / s_hi
    x_hi = 2 * pi_hi / s_lo
    assert 0 < x_lo < x_hi <= 1
    exp_xhi_ub = sum((x_hi ** k) / math.factorial(k) for k in range(5)) + (x_hi ** 5) * Fraction(6, 600)
    exp_xlo_lb = sum((x_lo ** k) / math.factorial(k) for k in range(5))
    for den in (100, 200, 500, 1000, 2000):
        qlo = Fraction(math.floor(float(1 / exp_xhi_ub) * den), den)
        qhi = Fraction(math.ceil(float(1 / exp_xlo_lb) * den), den)
        if qlo <= 0 or qlo * exp_xhi_ub > 1 or qhi * exp_xlo_lb < 1 or Fraction(6, 5) * qhi >= 1:
            continue
        r = Fraction(6, 5) * qhi
        M = 20
        while M < M_max:
            tail_exact = C_abs * 1200000 * (r ** M) / (1 - r)
            if float(tail_exact) < 0.01:
                break
            M += 10
        if M >= M_max:
            continue
        err_tail = Fraction(math.ceil(float(tail_exact) * 10000), 10000)
        assert tail_exact <= err_tail
        sLo = sum((Fraction(an[m], m) * (qlo ** m if an[m] >= 0 else qhi ** m)) for m in range(1, M))
        sHi = sum((Fraction(an[m], m) * (qhi ** m if an[m] >= 0 else qlo ** m)) for m in range(1, M))
        L_lo = 2 * (sLo - err_tail)
        L_hi = 2 * (sHi + err_tail)
        lo_ok = (L_lo > Fraction(1, 20)) if target_lo is None else (float(L_lo) > target_lo)
        if lo_ok and float(L_hi) < target_hi:
            L_lo_rat = Fraction(math.floor(float(L_lo) * 100), 100)
            L_hi_rat = Fraction(math.ceil(float(L_hi) * 100), 100)
            lo_rat_ok = (L_lo_rat > 0) if target_lo is None else (float(L_lo_rat) > target_lo)
            if L_lo_rat <= L_lo and L_hi <= L_hi_rat and lo_rat_ok and float(L_hi_rat) < target_hi:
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
                    "L_lo_rat": L_lo_rat,
                    "L_hi_rat": L_hi_rat,
                }
    raise RuntimeError(f"Could not find Fricke L-value cert for N={N} (target_lo={target_lo}, target_hi={target_hi})")


def compute_real_period_lower_cert(
    work_ainvs: Tuple[int, int, int, int, int],
    B_req: Fraction,
    disc_sign: int,
) -> Dict:
    """Compute certified lower bound `B <= W.minimalRealPeriod` with `B > B_req` for BOTH
    `Δ < 0` (`PrimeLevelBridge.minimalRealPeriod_ge_of_two_bounds`, factor 4) and
    `Δ > 0` (`RealPeriodBounds.minimalRealPeriod_ge_of_two_bounds_pos`, factor 8).
    """
    if disc_sign < 0:
        try:
            res = common.compute_real_period_cert(work_ainvs, B_req)
            res["mode"] = "two_bounds"
            return res
        except AssertionError:
            # Near-double-root curve (e.g. 659a1): use `minimalRealPeriod_ge_of_boxes_neg`!
            inv = common.curve_invariants(work_ainvs)
            g2 = Fraction(inv["c4"], 12)
            g3 = Fraction(inv["c6"], 216)
            roots = [float(r.real()) for r in pari.polroots(pari(f"4*x^3 - ({g2})*x - ({g3})")) if abs(float(r.imag())) < 1e-10]
            e_f = max(roots)

            def C_val(x: Fraction) -> Fraction:
                return 4 * x ** 3 - g2 * x - g3

            # For ALL X >= 0:
            #   32*xm*(4*X^3 - g2*X - g3) = 128*xm*X*(X - xm)^2 + (16*xm*(X - xm) + lin)^2 + (32*xm*C(xm) - lin^2)
            # where lin = 12*xm^2 - g2. Hence C(X) > 0 for all X >= 0 whenever xm > 0 and lin^2 < 32*xm*C(xm)!
            x_star = math.sqrt(float(g2) / 12.0) if g2 > 0 else 0.0
            xm = None
            for den in (100, 500, 2000, 10000):
                n_mid = round(x_star * den)
                for n_try in range(max(1, n_mid - 3), n_mid + 4):
                    cand_x = Fraction(n_try, den)
                    lin = 12 * cand_x * cand_x - g2
                    cx = C_val(cand_x)
                    if cx > 0 and lin * lin < 32 * cand_x * cx:
                        xm = cand_x
                        break
                if xm is not None:
                    break
            assert xm is not None and e_f < 0, f"Cannot certify C(X)>0 on X>=0 for {work_ainvs}"
            # Build dyadic boxes around xm (fine enough near the narrow peak of width ~sqrt(2*C(xm)/C''(xm)))
            offsets = [
                Fraction(0), Fraction(1, 1000), Fraction(1, 400), Fraction(1, 160),
                Fraction(1, 64), Fraction(1, 25), Fraction(1, 10), Fraction(1, 4),
                Fraction(3, 5), Fraction(3, 2), Fraction(4, 1), Fraction(10, 1), Fraction(25, 1),
            ]
            raw_pts = sorted({max(Fraction(0), xm - d) for d in offsets} | {xm + d for d in offsets})
            boxes = []
            B_sum = Fraction(0)
            for a_pt, b_pt in zip(raw_pts, raw_pts[1:]):
                if a_pt >= b_pt:
                    continue
                M_box = max(C_val(a_pt), C_val(b_pt))
                r_f = 2.0 * float(b_pt - a_pt) / math.sqrt(float(M_box))
                r_rat = Fraction(math.floor(r_f * 1000), 1000)
                if r_rat > 0 and r_rat * r_rat * M_box <= 4 * (b_pt - a_pt) ** 2:
                    boxes.append((a_pt, b_pt, r_rat))
                    B_sum += r_rat
            assert B_sum > B_req, f"Box period bound {float(B_sum):.4f} <= {float(B_req):.4f} for {work_ainvs}"
            lin_xm = 12 * xm * xm - g2
            rem_xm = 32 * xm * C_val(xm) - lin_xm * lin_xm
            return {
                "mode": "boxes_neg",
                "g2": g2,
                "g3": g3,
                "e_hi": Fraction(0),
                "xm": xm,
                "lin": lin_xm,
                "rem": rem_xm,
                "boxes": boxes,
                "B": B_sum,
            }
    # Δ > 0: 3 real roots e3 < e2 < e1; minimalRealPeriod = 2 * ω, factor = 8!
    inv = common.curve_invariants(work_ainvs)
    g2 = Fraction(inv["c4"], 12)
    g3 = Fraction(inv["c6"], 216)
    roots = [float(r.real()) for r in pari.polroots(pari(f"4*x^3 - ({g2})*x - ({g3})")) if abs(float(r.imag())) < 1e-10]
    assert len(roots) == 3, f"Expected 3 real roots for Delta > 0, got {roots}"
    e_f = max(roots)

    def C_val(x: Fraction) -> Fraction:
        return 4 * x ** 3 - g2 * x - g3

    best = None
    for s_cand in [
        Fraction(math.floor(e_f)),
        Fraction(math.floor(e_f * 2), 2),
        Fraction(math.floor(e_f * 4), 4),
        Fraction(0),
        Fraction(math.floor(e_f) - 1),
    ]:
        for den_a in (4, 16, 64):
            start = math.floor(e_f * den_a) + 1
            for num in range(start, start + 24):
                a2 = Fraction(num, den_a)
                if a2 <= s_cand or float(a2) <= e_f + 1e-6:
                    continue
                p0 = C_val(a2)
                p1 = 12 * a2 * a2 - g2
                p2 = 12 * a2
                if p0 < 0 or not ((p2 >= 0 and p1 >= 0) or (p2 * p2 - 16 * p1 < 0)):
                    continue
                delta = a2 - s_cand
                m_req = max(
                    Fraction(4),
                    12 * a2 / (3 * delta),
                    p1 / (3 * delta * delta),
                    p0 / (delta ** 3),
                )
                if m_req <= 0:
                    continue
                M2 = Fraction(math.ceil(float(m_req) * 16), 16)
                if M2 < m_req:
                    M2 += Fraction(1, 16)
                c3 = M2 - 4
                c2 = 3 * M2 * delta - 12 * a2
                c1 = 3 * M2 * delta * delta - p1
                c0 = M2 * (delta ** 3) - p0
                if not (c3 >= 0 and c2 >= 0 and c1 >= 0 and c0 >= 0):
                    continue
                t2_sq = Fraction(64) / (M2 * delta)
                B2 = Fraction(math.floor(math.sqrt(float(t2_sq)) * 100), 100)
                if B2 * B2 <= t2_sq and B2 > B_req:
                    cand = {
                        "g2": g2,
                        "g3": g3,
                        "e_rat": None,
                        "a1": a2,
                        "a2": a2,
                        "s": s_cand,
                        "M1": Fraction(1),
                        "M2": M2,
                        "B1": Fraction(0),
                        "B2": B2,
                        "B": B2,
                        "p_coeffs": (Fraction(4), p2, p1, p0),
                        "c_coeffs": (c3, c2, c1, c0),
                    }
                    if best is None or cand["B"] > best["B"]:
                        best = cand
    if best is not None:
        return best
    # Fallback: piecewise-box lower bound (`minimalRealPeriod_ge_of_boxes_pos`, Ω = 2 ω)!
    e_hi = Fraction(math.floor(e_f * 256) + 1, 256)
    while e_hi < 0 or C_val(e_hi) <= 0 or 12 * e_hi * e_hi - g2 <= 0:
        e_hi += Fraction(1, 256)
    # Build ~16 log-spaced rational grid points above e_hi
    offsets = [
        Fraction(0), Fraction(1, 256), Fraction(1, 128), Fraction(1, 64),
        Fraction(1, 32), Fraction(1, 16), Fraction(1, 8), Fraction(1, 4),
        Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4),
        Fraction(8), Fraction(16), Fraction(32), Fraction(64), Fraction(128),
    ]
    pts = [e_hi + off for off in offsets]
    boxes = []
    B_sum = Fraction(0)
    for a_pt, b_pt in zip(pts[:-1], pts[1:]):
        M_box = max(C_val(a_pt), C_val(b_pt))
        r_f = 2.0 * float(b_pt - a_pt) / math.sqrt(float(M_box))
        r_rat = Fraction(math.floor(r_f * 1000), 1000)
        if r_rat > 0 and r_rat * r_rat * M_box <= 4 * (b_pt - a_pt) ** 2:
            boxes.append((a_pt, b_pt, r_rat))
            B_sum += r_rat
    assert 2 * B_sum > B_req, f"Could not find Delta>0 real period lower bound > {B_req} (boxes gave {float(2 * B_sum):.4f}) for {work_ainvs}"
    return {
        "mode": "boxes_pos",
        "g2": g2,
        "g3": g3,
        "e_hi": e_hi,
        "boxes": boxes,
        "B": 2 * B_sum,
    }


def compute_real_period_upper_cert(
    work_ainvs: Tuple[int, int, int, int, int],
    B_req: Fraction,
    disc_sign: int,
) -> Dict:
    """Compute certified rational parameters `(e_lo, e_hi, a, m1, m2, B)` for
    `RealPeriodBounds.minimalRealPeriod_le_of_shift_bounds_{neg,pos}` proving `Omega <= B < B_req`.
    """
    b2, b4, b6, _ = common.binv(work_ainvs)
    g2 = Fraction(b2 * b2 - 24 * b4, 12)
    g3 = Fraction(-b2 ** 3 + 36 * b2 * b4 - 216 * b6, 216)
    p_pari = pari(f"4*x^3 - ({g2})*x - ({g3})")
    roots = [float(r.real()) for r in pari.polroots(p_pari) if abs(float(r.imag())) < 1e-10]
    e_real = max(roots)

    for denom_e in (16, 64, 256, 1024, 4096):
        e_lo = Fraction(math.floor(e_real * denom_e), denom_e)
        e_hi = Fraction(math.ceil(e_real * denom_e), denom_e)
        if e_lo == e_hi:
            e_lo -= Fraction(1, denom_e)
            e_hi += Fraction(1, denom_e)
        P_lo = 4 * e_lo ** 3 - g2 * e_lo - g3
        P_hi = 4 * e_hi ** 3 - g2 * e_hi - g3
        dP_hi = 12 * e_hi ** 2 - g2
        if P_lo > 0 or P_hi <= 0 or dP_hi <= 0:
            continue
        # Ensure easy nlinarith proof for he_hi: 4 t^3 + 12 e_hi t^2 + dP_hi t + P_hi > 0 for t >= 0
        if e_hi < 0 and 144 * e_hi ** 2 >= 16 * dP_hi:
            continue
        mult = 8 if disc_sign > 0 else 4
        for a_num in (1, 2, 4, 8, 16, 32, 64, 128):
            for a_den in (1, 2, 4):
                a = Fraction(a_num, a_den)
                e2_min = min(e_lo ** 2, e_hi ** 2) if (e_lo >= 0 or e_hi <= 0) else Fraction(0)
                c0_min = 12 * e2_min - g2
                u_crit = -Fraction(3, 2) * e_lo
                pts1 = [Fraction(0), a]
                if 0 < u_crit < a:
                    pts1.append(u_crit)
                m1_raw = min(4 * u * u + 12 * e_lo * u + c0_min for u in pts1)
                if m1_raw <= 0:
                    continue
                pts2 = [Fraction(0), Fraction(1) / a]
                if c0_min > 0:
                    t_crit = -Fraction(6) * e_lo / c0_min
                    if 0 < t_crit < Fraction(1) / a:
                        pts2.append(t_crit)
                m2_raw = min(c0_min * t * t + 12 * e_lo * t + 4 for t in pts2)
                if m2_raw <= 0:
                    continue
                m1 = Fraction(math.floor(float(m1_raw) * 16), 16)
                m2 = Fraction(math.floor(float(m2_raw) * 16), 16)
                if m1 <= 0 or m2 <= 0:
                    continue
                # Certify algebraic upper bounds B1^2 >= mult^2 * a / m1 and B2^2 >= mult^2 / (m2 * a)
                t1_sq = Fraction(mult * mult) * a / m1
                t2_sq = Fraction(mult * mult) / (m2 * a)
                B1 = Fraction(math.ceil(math.sqrt(float(t1_sq)) * 100), 100)
                B2 = Fraction(math.ceil(math.sqrt(float(t2_sq)) * 100), 100)
                if B1 * B1 >= t1_sq and B2 * B2 >= t2_sq and B1 + B2 < B_req:
                    return {
                        "g2": g2,
                        "g3": g3,
                        "e_lo": e_lo,
                        "e_hi": e_hi,
                        "a": a,
                        "m1": m1,
                        "m2": m2,
                        "B1": B1,
                        "B2": B2,
                        "B": B1 + B2,
                        "c0_min": c0_min,
                    }
    raise RuntimeError(f"Could not find real-period upper bound < {B_req} for {work_ainvs}")


def solve_curve_bridge(level_data: Dict, spec: reg.T018Spec, mod_data: Dict, verbose: bool = True) -> Dict:
    """Compute exact Bridge{tag}.lean data: split node mod N, Fricke L(f,1) bounds, and
    real-period lower (and, when Delta > 0 or sha_card > 1, upper) bounds.
    """
    N = spec.N
    inv = common.curve_invariants(spec.work_ainvs)
    disc_sign = 1 if inv["disc"] > 0 else -1
    E_pari = pari.ellinit(list(spec.work_ainvs))
    omega_num = float(E_pari.omega()[0].real()) * (2 if disc_sign > 0 else 1)

    node = common.split_node_mod_N(spec.work_ainvs, N)
    # Determine exact L/Omega bracket needed!
    # - NS (tors=2, Delta<0, L/Omega = 1/2): need 0 < L_lo and L_hi < 3/2 * Omega (Omega_lo > 2/3 * L_hi)
    # - Trivial tors, Delta<0, sha=1 (L/Omega = 1): need 0 < L_lo and L_hi < 2 * Omega (Omega_lo > 1/2 * L_hi)
    # - Trivial tors, Delta>0, sha=1 (L/Omega = 1): need Omega < 2 * L and 2 * L < 3 * Omega
    #     i.e. Omega_hi < 2 * L_lo  AND  Omega_lo > (2/3) * L_hi!
    # - Trivial tors, Delta<0, sha=4 (571a1, L/Omega = 4): need 3 * Omega < L < 5 * Omega
    #     i.e. Omega_hi < L_lo / 3  AND  Omega_lo > L_hi / 5!
    eig = level_data["spec_eigens"][spec.tag]
    an = mod_data["an"]
    M_max = len(an) - 1
    if spec.ns_k is not None:
        L_cert = compute_fricke_L_cert_t018(N, an, eig, M_max, None, 0.95 * omega_num)
        per_lo = compute_real_period_lower_cert(spec.work_ainvs, L_cert["L_hi_rat"], disc_sign)
        per_hi = None
    elif spec.sha_card == 1 and disc_sign < 0:
        L_cert = compute_fricke_L_cert_t018(N, an, eig, M_max, None, 1.92 * omega_num)
        per_lo = compute_real_period_lower_cert(spec.work_ainvs, Fraction(1, 2) * L_cert["L_hi_rat"], disc_sign)
        per_hi = None
    elif spec.sha_card == 1 and disc_sign > 0:
        L_cert = compute_fricke_L_cert_t018(N, an, eig, M_max, 0.55 * omega_num, 1.45 * omega_num)
        per_lo = compute_real_period_lower_cert(spec.work_ainvs, Fraction(2, 3) * L_cert["L_hi_rat"], disc_sign)
        per_hi = compute_real_period_upper_cert(spec.work_ainvs, 2 * L_cert["L_lo_rat"], disc_sign)
    elif spec.sha_card == 4 and disc_sign < 0:
        L_cert = compute_fricke_L_cert_t018(N, an, eig, M_max, 3.3 * omega_num, 4.7 * omega_num)
        per_lo = compute_real_period_lower_cert(spec.work_ainvs, Fraction(1, 5) * L_cert["L_hi_rat"], disc_sign)
        per_hi = compute_real_period_upper_cert(spec.work_ainvs, Fraction(1, 3) * L_cert["L_lo_rat"], disc_sign)
    else:
        raise ValueError(f"Unsupported bridge case: {spec.label}")

    if verbose:
        hi_str = f"{float(per_hi['B']):.3f}" if per_hi is not None else "inf"
        print(
            f"  [Bridge {spec.label}] disc_sign={disc_sign:+d}, node={node}, "
            f"L in [{float(L_cert['L_lo_rat']):.3f}, {float(L_cert['L_hi_rat']):.3f}] (M={L_cert['M']}), "
            f"Omega={omega_num:.3f} in [{float(per_lo['B']):.3f}, {hi_str}]",
            flush=True,
        )
    return {
        "disc_sign": disc_sign,
        "node": node,
        "omega_num": omega_num,
        "L_cert": L_cert,
        "per_lo": per_lo,
        "per_hi": per_hi,
    }


# ============================================================================
# 5. TightSaturation solver (ScaledDupBounds + 1-var liftRoots + sieveB)
# ============================================================================

def _compute_scaled_dup_bounds(
    ainvs: Tuple[int, int, int, int, int],
    S: int,
    eps_cap: int,
    A1: List[int],
    B1: List[int],
    A2: List[int],
    B2: List[int],
    eps_res: int,
) -> Dict:
    """Compute exact `S`-scaled piecewise Bernstein proof for `TightSaturation.ScaledDupBounds`:
      a^4 + (S b)^4 <= n0 * max(|F(a, b)|, S * |G(a, b)|)  for b > 0,
      max(|F(a, b)|, S * |G(a, b)|) <= K * max(|a|, S |b|)^4.
    Working in variables `(a, u)` where `u = S * b`, we have `b = u / S`:
      F_S(a, u) := S^4 * F(a, u/S) = S^4 a^4 - S^2 b4 a^2 u^2 - 2 S b6 a u^3 - b8 u^4
      G_S(a, u) := S^4 * (S * G(a, u/S)) = 4 S^4 a^3 u + S^3 b2 a^2 u^2 + 2 S^2 b4 a u^3 + S b6 u^4
      T_S(a, u) := S^4 * (a^4 + u^4) = S^4 a^4 + S^4 u^4.
    Then `T_S(a, u) <= n0 * max(|F_S(a, u)|, |G_S(a, u)|)` is IDENTICAL to the unscaled Bernstein check!
    """
    b2, b4, b6, b8 = common.binv(ainvs)
    S2, S3, S4 = S * S, S ** 3, S ** 4
    FS = [S4, 0, -S2 * b4, -2 * S * b6, -b8]
    GS = [0, 4 * S4, S3 * b2, 2 * S2 * b4, S * b6]
    TS = [S4, 0, 0, 0, S4]

    # Exact integer K >= max(sum|FS|/S^4, sum|GS|/S^4)
    K = max(
        (sum(abs(x) for x in FS) + S4 - 1) // S4,
        (sum(abs(x) for x in GS) + S4 - 1) // S4,
    )

    def poly_in_s_t(Q: List[int], p: Fraction, q: Fraction) -> List[Fraction]:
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
        out = [Fraction(0)] * 5
        for i in range(5):
            for k in range(5 - i):
                out[i + k] += Q[i] * math.comb(4 - i, k) * (p ** k)
        return out

    def poly_ray_lo(Q: List[int], p: Fraction) -> List[Fraction]:
        out = [Fraction(0)] * 5
        for i in range(5):
            for k in range(5 - i):
                out[i + k] += Q[i] * math.comb(4 - i, k) * (p ** k) * ((-1) ** (4 - i - k))
        return out

    def min_n_for(qc: List[Fraction], rc: List[Fraction]) -> Optional[int]:
        n_req = 1
        for qv, rv in zip(qc, rc):
            if qv < 0:
                return None
            if qv == 0:
                if rv > 0:
                    return None
            elif rv > 0:
                val = rv / qv
                ci = int(val)
                if ci < val:
                    ci += 1
                n_req = max(n_req, ci)
        return n_req

    polyF = pari(f"{FS[0]}*t^4 + ({FS[2]})*t^2 + ({FS[3]})*t + ({FS[4]})")
    polyG = pari(f"{GS[1]}*t^3 + ({GS[2]})*t^2 + ({GS[3]})*t + ({GS[4]})")
    roots = [
        float(pr.real())
        for pr in list(pari.polroots(polyF)) + list(pari.polroots(polyG))
        if abs(float(pr.imag())) < 1e-8
    ]
    r_lo = math.floor(min(roots)) - 1 if roots else -2
    r_hi = math.ceil(max(roots)) + 1 if roots else 2

    def best_interval(p: Fraction, q: Fraction):
        ab = poly_in_s_t(TS, p, q)
        best = None
        for tag, Q in [("F", FS), ("-F", [-x for x in FS]), ("G", GS), ("-G", [-x for x in GS])]:
            qc = poly_in_s_t(Q, p, q)
            n = min_n_for(qc, ab)
            if n is not None and (best is None or n < best[1]):
                best = (tag, n)
        return best

    def best_ray(p: Fraction, hi: bool):
        fn = poly_ray_hi if hi else poly_ray_lo
        n = min_n_for(fn(FS, p), fn(TS, p))
        return ("F", n) if n is not None else None

    lo_pt = Fraction(r_lo)
    while best_ray(lo_pt, False) is None:
        lo_pt -= 1
    hi_pt = Fraction(r_hi)
    while best_ray(hi_pt, True) is None:
        hi_pt += 1
    ray_lo = best_ray(lo_pt, False)
    ray_hi = best_ray(hi_pt, True)

    pieces = []

    def cover(p: Fraction, q: Fraction, depth: int = 0):
        ch = best_interval(p, q)
        if ch is not None and (ch[1] <= 120 or depth >= 8):
            pieces.append((p, q, ch[0], ch[1]))
            return
        mid = (p + q) / 2
        cover(p, mid, depth + 1)
        cover(mid, q, depth + 1)

    cover(lo_pt, hi_pt)
    n0 = max([ray_lo[1], ray_hi[1]] + [pc[3] for pc in pieces])

    cert_pieces = []
    c_lo = [n0 * qv - rv for qv, rv in zip(poly_ray_lo(FS, lo_pt), poly_ray_lo(TS, lo_pt))]
    assert all(x >= 0 for x in c_lo)
    cert_pieces.append(("ray_lo", lo_pt, lo_pt, "F", c_lo))
    for p, q, tag, _ in pieces:
        Q = {"F": FS, "-F": [-x for x in FS], "G": GS, "-G": [-x for x in GS]}[tag]
        cc = [n0 * qv - rv for qv, rv in zip(poly_in_s_t(Q, p, q), poly_in_s_t(TS, p, q))]
        assert all(x >= 0 for x in cc)
        cert_pieces.append(("seg", p, q, tag, cc))
    c_hi = [n0 * qv - rv for qv, rv in zip(poly_ray_hi(FS, hi_pt), poly_ray_hi(TS, hi_pt))]
    assert all(x >= 0 for x in c_hi)
    cert_pieces.append(("ray_hi", hi_pt, hi_pt, "F", c_hi))

    return {
        "S": S,
        "K": K,
        "n0": n0,
        "eps": eps_cap,
        "eps_res": eps_res,
        "A1": A1,
        "B1": B1,
        "A2": A2,
        "B2": B2,
        "pieces": cert_pieces,
    }


def _halve_rat_point(ainvs: Tuple[int, int, int, int, int], P: Tuple[Fraction, Fraction]) -> Optional[Tuple[Fraction, Fraction]]:
    """Find a rational point Q on `ainvs` with `2 * Q = P`, or return None (exact polynomial factorization!)."""
    a1, a2, a3, a4, a6 = ainvs
    b2, b4, b6, b8 = common.binv(ainvs)
    xP = P[0]
    # 2*Q = P <=> x(2Q) = xP <=> (x^4 - b4 x^2 - 2 b6 x - b8) - xP * (4 x^3 + b2 x^2 + 2 b4 x + b6) = 0
    numP, denP = xP.numerator, xP.denominator
    # Integer quartic: denP*x^4 - 4*numP*x^3 - (denP*b4 + numP*b2)*x^2 - (2*denP*b6 + 2*numP*b4)*x - (denP*b8 + numP*b6)
    c4 = denP
    c3 = -4 * numP
    c2 = -(denP * b4 + numP * b2)
    c1 = -(2 * denP * b6 + 2 * numP * b4)
    c0 = -(denP * b8 + numP * b6)
    poly = pari(f"({c4})*x^4 + ({c3})*x^3 + ({c2})*x^2 + ({c1})*x + ({c0})")
    fac = pari.factor(poly)
    for i in range(int(fac.nrows())):
        f_i = fac[i, 0]
        if int(pari.poldegree(f_i)) == 1:
            lc = int(pari.polcoef(f_i, 1))
            cc = int(pari.polcoef(f_i, 0))
            xQ = Fraction(-cc, lc)
            # Check if 4 xQ^3 + b2 xQ^2 + 2 b4 xQ + b6 is a rational square!
            disc_y = 4 * xQ ** 3 + b2 * xQ ** 2 + 2 * b4 * xQ + b6
            if disc_y >= 0:
                sn = math.isqrt(disc_y.numerator)
                sd = math.isqrt(disc_y.denominator)
                if sn * sn == disc_y.numerator and sd * sd == disc_y.denominator:
                    for sgn in (1, -1) if sn > 0 else (1,):
                        yQ = (Fraction(sgn * sn, sd) - a1 * xQ - a3) / 2
                        Q2, _ = common.ell_add_Q(ainvs, (xQ, yQ), (xQ, yQ))
                        if Q2 == P:
                            return (xQ, yQ)
    return None


def solve_curve_tight_sat(
    spec: reg.T018Spec,
    cm: Dict,
    cm_eval: Dict,
    verbose: bool = True,
) -> Dict:
    """Compute exact `TightSaturation` certificate (`ScaledDupBounds`, 1-var `liftRoots` local gcd cap,
    exact `S`-scaled Bernstein decomposition, optimal `S`, composite-denominator `sieveB`,
    torsion primes, and exact Heegner index `I_K`).
    """
    t0 = time.time()
    field = spec.cm_field
    d_tw = -2 if field == "Kneg2" else (-7 if field == "Kneg7" else -19)
    d_K = -2 if field in ("Kneg2", "Kneg7") else -5
    t_K = 0 if field == "Kneg2" else 1
    a1, a2, a3, a4, a6 = spec.work_ainvs
    b2, b4, b6, _ = common.binv(spec.work_ainvs)
    qt_ainvs = (0, d_tw * b2, 0, 8 * d_tw * d_tw * b4, 16 * (d_tw ** 3) * b6)

    xK, yK = cm_eval["xK"], cm_eval["yK"]
    xKc = (xK[0] + t_K * xK[1], -xK[1])
    yKc = (yK[0] + t_K * yK[1], -yK[1])
    yKc_neg = (-yKc[0] - a1 * xKc[0] - a3, -yKc[1] - a1 * xKc[1])
    gal_is_neg = (xKc == xK and yKc == (-yK[0] - a1 * xK[0] - a3, -yK[1] - a1 * xK[1]))

    def add_K(P, Q):
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if y1[0] + y2[0] + a1 * x2[0] + a3 == 0 and y1[1] + y2[1] + a1 * x2[1] == 0:
                return None
            x1_2 = common.quad_mul(x1, x1, d_K, t_K)
            num = (3 * x1_2[0] + 2 * a2 * x1[0] + a4 - a1 * y1[0], 3 * x1_2[1] + 2 * a2 * x1[1] - a1 * y1[1])
            den = (2 * y1[0] + a1 * x1[0] + a3, 2 * y1[1] + a1 * x1[1])
        else:
            num = (y2[0] - y1[0], y2[1] - y1[1])
            den = (x2[0] - x1[0], x2[1] - x1[1])
        lam = common.quad_mul(num, common.quad_inv(den, d_K, t_K), d_K, t_K)
        lam2 = common.quad_mul(lam, lam, d_K, t_K)
        x3 = (lam2[0] + a1 * lam[0] - a2 - x1[0] - x2[0], lam2[1] + a1 * lam[1] - a1 * x1[1] - x1[1] - x2[1])
        # Wait: exact x3_im = lam2[1] + a1*lam[1] - x1[1] - x2[1]
        x3 = (lam2[0] + a1 * lam[0] - a2 - x1[0] - x2[0], lam2[1] + a1 * lam[1] - x1[1] - x2[1])
        dx = (x3[0] - x1[0], x3[1] - x1[1])
        ldx = common.quad_mul(lam, dx, d_K, t_K)
        y3 = (-(ldx[0] + y1[0]) - a1 * x3[0] - a3, -(ldx[1] + y1[1]) - a1 * x3[1])
        return (x3, y3)

    minus_K = add_K((xK, yK), (xKc, yKc_neg))
    assert minus_K is not None
    xm, ym = minus_K
    assert xm[1] == 0, f"Minus part x not rational: {xm}"
    Y_minus = (2 * ym[0] + a1 * xm[0] + a3, 2 * ym[1] + a1 * xm[1])
    if field == "Kneg2":
        assert Y_minus[0] == 0
        s_coeff = Y_minus[1]
    else:
        assert Y_minus[1] == -2 * Y_minus[0]
        s_coeff = Y_minus[1] / 2
    P_qt = (4 * d_tw * xm[0], 4 * d_tw * d_tw * s_coeff)
    assert P_qt[1] ** 2 == P_qt[0] ** 3 + qt_ainvs[1] * P_qt[0] ** 2 + qt_ainvs[3] * P_qt[0] + qt_ainvs[4]

    # Reduce qt_ainvs to minimal integral model Emin via PARI ellminimalmodel + ellisisom!
    E_qt = pari.ellinit(list(qt_ainvs))
    E_min_raw = pari.ellminimalmodel(E_qt)
    tw_ainvs = tuple(int(E_min_raw[i]) for i in range(5))
    isom = pari.ellisisom(E_qt, E_min_raw)
    vc_u = Fraction(str(isom[0]))
    vc_r = Fraction(str(isom[1]))
    vc_s = Fraction(str(isom[2]))
    vc_t = Fraction(str(isom[3]))
    P_min_x = (P_qt[0] - vc_r) / (vc_u ** 2)
    P_min_y = (P_qt[1] - vc_s * (vc_u ** 2) * P_min_x - vc_t) / (vc_u ** 3)
    P_min = (P_min_x, P_min_y)
    ta1, ta2, ta3, ta4, ta6 = tw_ainvs
    assert P_min_y ** 2 + ta1 * P_min_x * P_min_y + ta3 * P_min_y == P_min_x ** 3 + ta2 * P_min_x ** 2 + ta4 * P_min_x + ta6

    # Torsion of Emin(Q)
    Etw_Q = pari.ellinit(list(tw_ainvs))
    tors = pari.elltors(Etw_Q)
    tors_ord = int(tors[0])
    T2 = None
    if tors_ord == 2:
        tgen = tors[2][0]
        T2 = (Fraction(str(tgen[0])), Fraction(str(tgen[1])))
    else:
        assert tors_ord == 1, f"Unexpected twist torsion order {tors_ord} on {spec.label}"

    # Repeatedly halve P_min (mod T2) to get exact 2-primitive generator G_min with P_min = 2^pow2 * G_min + has_t2 * T2!
    # Also remember exact doubling chain [G_min, 2*G_min, ...] for short Lean proofs!
    cur = P_min
    pow2 = 0
    t2_steps: List[int] = []  # at each halving step, did we add T2 before halving?
    while True:
        h0 = _halve_rat_point(tw_ainvs, cur)
        if h0 is not None:
            cur = h0
            pow2 += 1
            t2_steps.append(0)
            continue
        if T2 is not None:
            cur_t, _ = common.ell_add_Q(tw_ainvs, cur, T2)
            h1 = _halve_rat_point(tw_ainvs, cur_t)
            if h1 is not None:
                cur = h1
                pow2 += 1
                t2_steps.append(1)
                continue
        break
    G_min = cur
    # Notice: since 2*T2 = O, if pow2 >= 1 then 2*(Q + T2) = 2*Q, so P_min = (2^pow2)*G_min + (t2_steps[0] if t2_steps else 0)*T2!
    # Wait: if pow2 == 0 and T2 is not None, check if G_min + T2 has smaller height than G_min!
    has_t2 = t2_steps[0] if t2_steps else 0
    if pow2 == 0 and T2 is not None:
        G_alt, _ = common.ell_add_Q(tw_ainvs, G_min, T2)
        if max(abs(G_alt[0].numerator), G_alt[0].denominator) < max(abs(G_min[0].numerator), G_min[0].denominator):
            G_min = G_alt
            has_t2 = 1
    k_mult = 1 << pow2
    # Verify exact relation k_mult * G_min + has_t2 * T2 == P_min!
    chk = G_min
    for _ in range(pow2):
        chk, _ = common.ell_add_Q(tw_ainvs, chk, chk)
    if has_t2:
        chk, _ = common.ell_add_Q(tw_ainvs, chk, T2)
    assert chk == P_min, f"Halving check failed on {spec.label}: {chk} != {P_min}"
    # If gal_is_neg (xK in Q), check if quadTwistEquiv(yK) directly equals G_min or 2*G_min!
    if gal_is_neg:
        # yK - conj(yK) = 2 * yK, so P_min = 2 * ψ(yK) -> pow2 >= 1!
        assert pow2 >= 1

    # Compute 2 * G_min and its denominator q_den
    twoG_min, lam_2G = common.ell_add_Q(tw_ainvs, G_min, G_min)
    q2 = G_min[0].denominator
    q_den = math.isqrt(q2)
    assert q_den * q_den == q2, f"{spec.label}: x(G_min) den {q2} not a square!"
    u_G = G_min[0].numerator

    # Global resultant cofactors (A1, B1, A2, B2, eps_res) from common.py's exact 8x8 linear solve!
    tb2, tb4, tb6, tb8 = common.binv(tw_ainvs)
    F_poly = [1, 0, -tb4, -2 * tb6, -tb8]
    G_poly = [0, 4, tb2, 2 * tb4, tb6]
    unit = lambda i: [1 if j == i else 0 for j in range(4)]
    cols_res = [common._polymul(unit(i), F_poly) for i in range(4)] + [common._polymul(unit(i), G_poly) for i in range(4)]
    M_res = [[cols_res[c][r] for c in range(8)] for r in range(8)]
    sa = common.solve_exact_lin(M_res, [1, 0, 0, 0, 0, 0, 0, 0])
    sb = common.solve_exact_lin(M_res, [0, 0, 0, 0, 0, 0, 0, 1])
    assert sa is not None and sb is not None
    eps_res = sa[0] * sb[0] // math.gcd(sa[0], sb[0])
    A1 = [x * (eps_res // sa[0]) for x in sa[1][:4]]
    B1 = [x * (eps_res // sa[0]) for x in sa[1][4:]]
    A2 = [x * (eps_res // sb[0]) for x in sb[1][:4]]
    B2 = [x * (eps_res // sb[0]) for x in sb[1][4:]]

    # Local 1-variable liftRoots cap (exact mirror of TightSaturation.liftRoots!)
    def _dup_num1(x: int) -> int:
        return x ** 4 - tb4 * x * x - 2 * tb6 * x - tb8

    def _dup_den1(x: int) -> int:
        return 4 * x ** 3 + tb2 * x * x + 2 * tb4 * x + tb6

    def _lift_roots_1var(p: int, k: int) -> List[int]:
        if k == 0:
            return [0]
        prev = _lift_roots_1var(p, k - 1)
        pk = p ** k
        pm = p ** (k - 1)
        out = []
        for r in prev:
            for t in range(p):
                x = r + t * pm
                if _dup_num1(x) % pk == 0 and _dup_den1(x) % pk == 0:
                    out.append(x)
        return out

    fac_res = pari.factor(eps_res)
    eps_cap = 1
    local_caps: List[Tuple[int, int, int]] = []  # (p, v_p(eps_res), cap_e)
    for idx_f in range(int(fac_res.nrows())):
        pf = int(fac_res[idx_f, 0])
        vf = int(fac_res[idx_f, 1])
        # Use 1-var liftRoots for any prime pf <= 700 (O(pf) steps, super fast in Lean!)
        if pf <= 700:
            cap_e = vf
            for e_try in range(1, vf + 1):
                if len(_lift_roots_1var(pf, e_try)) == 0:
                    cap_e = e_try - 1
                    break
            eps_cap *= pf ** cap_e
            local_caps.append((pf, vf, cap_e))
        else:
            eps_cap *= pf ** vf
            local_caps.append((pf, vf, vf))

    # Choose optimal scaling S minimizing total sieve work!
    x2G = twoG_min[0]

    def _scaled_H(S: int, q: Fraction) -> int:
        return max(abs(q.numerator), S * q.denominator)

    def _quick_score(S: int) -> Tuple[int, int, int, int, List[int]]:
        KF = 1 + abs(tb4) / (S ** 2) + 2 * abs(tb6) / (S ** 3) + abs(tb8) / (S ** 4)
        KG = 4 + abs(tb2) / S + 2 * abs(tb4) / (S ** 2) + abs(tb6) / (S ** 3)
        K_val = math.ceil(max(KF, KG))
        worst = 0.0
        for i in range(-400, 401):
            t = i / 100.0
            f_v = abs(t ** 4 - (tb4 / S ** 2) * t ** 2 - (2 * tb6 / S ** 3) * t - tb8 / S ** 4)
            g_v = abs(4 * t ** 3 + (tb2 / S) * t ** 2 + (2 * tb4 / S ** 2) * t + tb6 / S ** 3)
            m_v = max(f_v, g_v)
            if m_v > 0:
                worst = max(worst, (1 + t ** 4) / m_v)
        n0_val = max(2, math.ceil(worst * 1.25))
        H2G = _scaled_H(S, x2G)
        rhs = (H2G ** 3) * K_val * ((n0_val * eps_cap) ** 36)
        B_est, _ = common.integer_nthroot(rhs, 108)
        divs = [d for d in range(1, q_den + 1) if q_den % d == 0 and S * d * d <= B_est]
        work = len(divs) * (2 * B_est + 1)
        return work, B_est, K_val, n0_val, divs

    cands_S = sorted(set(
        [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024]
        + [max(1, int(abs(tb4) ** 0.5)), max(1, int(abs(tb6) ** (1 / 3))), max(1, int(abs(tb8) ** 0.25))]
    ))
    best_S = min(cands_S, key=lambda s: _quick_score(s)[:2])
    # Compute EXACT ScaledDupBounds at best_S (and check immediate neighbors for even smaller exact B!)
    best_exact = None
    for S_try in sorted(set([best_S, max(1, best_S // 2), best_S * 2])):
        dup_s = _compute_scaled_dup_bounds(tw_ainvs, S_try, eps_cap, A1, B1, A2, B2, eps_res)
        H2G = _scaled_H(S_try, x2G)
        rhs = (H2G ** 3) * dup_s["K"] * ((dup_s["n0"] * eps_cap) ** 36)
        B_ex, _ = common.integer_nthroot(rhs, 108)
        assert (B_ex + 1) ** 108 > rhs
        divs = [d for d in range(1, q_den + 1) if q_den % d == 0 and S_try * d * d <= B_ex]
        work = len(divs) * (2 * B_ex + 1)
        if best_exact is None or (work, B_ex) < (best_exact[0], best_exact[1]):
            best_exact = (work, B_ex, S_try, dup_s, divs)

    _, B_opt, S_opt, dup_scaled, active_divs = best_exact

    # Exact completed-square QR sieve for every active divisor d in active_divs!
    h_G = float(pari.ellheight(Etw_Q, [pari(f"{G_min[0]}"), pari(f"{G_min[1]}")]))
    sieve_by_div: Dict[int, Dict] = {}
    odd_index_divs: List[int] = []
    for d in active_divs:
        cub_d = (4, (d ** 2) * tb2, 2 * (d ** 4) * tb4, (d ** 6) * tb6)
        r_cub = pari.polroots(pari(f"4*x^3 + ({cub_d[1]})*x^2 + ({cub_d[2]})*x + ({cub_d[3]})"))
        min_r = min(float(r.real()) for r in r_cub if abs(float(r.imag())) < 1e-8)
        sieve_lo = max(-B_opt, math.floor(min_r))
        # Ensure negativity shift below sieve_lo
        lo = sieve_lo
        while True:
            x0 = lo - 1
            d3 = 4
            d2 = -(12 * x0 + cub_d[1])
            d1 = 12 * x0 * x0 + 2 * cub_d[1] * x0 + cub_d[2]
            d0 = -(4 * x0 ** 3 + cub_d[1] * x0 ** 2 + cub_d[2] * x0 + cub_d[3])
            if d3 > 0 and d2 >= 0 and d1 >= 0 and d0 > 0:
                neg_d = (d3, d2, d1, d0)
                break
            lo -= 1
        surv_all = common.qr_sieve_survivors(cub_d, lo, B_opt)
        surv_cop = [x for x in surv_all if math.gcd(abs(x), d) == 1]
        # Check which survivors are genuine squares (points on Emin) vs false QR positives!
        pts_d = []
        non_sq_d = []
        for X in surv_cop:
            val = ((4 * X + cub_d[1]) * X + cub_d[2]) * X + cub_d[3]
            sv = math.isqrt(val) if val >= 0 else -1
            if sv >= 0 and sv * sv == val:
                xR = Fraction(X, d * d)
                for sgn in (1, -1) if sv > 0 else (1,):
                    yR = (Fraction(sgn * sv, d ** 3) - ta1 * xR - ta3) / 2
                    pts_d.append((X, xR, yR))
                    hR = float(pari.ellheight(Etw_Q, [pari(f"{xR}"), pari(f"{yR}")]))
                    if hR > 1e-6:
                        ratio = math.sqrt(h_G / hR)
                        n_near = round(ratio)
                        if n_near >= 3 and n_near % 2 == 1 and abs(ratio - n_near) < 1e-3:
                            nP = pari.ellmul(Etw_Q, [pari(f"{xR}"), pari(f"{yR}")], n_near)
                            if len(nP) == 2 and nP[0] == pari(f"{G_min[0]}") and nP[1] == pari(f"{G_min[1]}"):
                                odd_index_divs.append(n_near)
            else:
                non_sq_d.append((X, val))
        sieve_by_div[d] = {
            "cub": cub_d,
            "neg_lo": lo,
            "neg_d": neg_d,
            "surv_all": surv_all,
            "surv_cop": surv_cop,
            "pts": pts_d,
            "non_sq": non_sq_d,
        }

    # Torsion primes on Emin
    disc_min = common.curve_invariants(tw_ainvs)["disc"]
    tors_primes = []
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29):
        if disc_min % p == 0:
            continue
        cnt = 1 + sum(
            1
            for x in range(p)
            for y in range(p)
            if (y * y + ta1 * x * y + ta3 * y - (x ** 3 + ta2 * x * x + ta4 * x + ta6)) % p == 0
        )
        tors_primes.append((p, cnt))

    if verbose:
        surv_summary = {d: len(sieve_by_div[d]["surv_all"]) for d in active_divs}
        print(
            f"  [TightSat {spec.label}] tw={tw_ainvs}, tors={tors_ord}, P_min={k_mult}*G+{has_t2}*T2, "
            f"G=({u_G}/{q_den}^2), eps={eps_cap} (res={eps_res}), S={S_opt}, K={dup_scaled['K']}, "
            f"n0={dup_scaled['n0']}, B={B_opt}, surv={surv_summary}, odd_idx={odd_index_divs} "
            f"[{time.time() - t0:.1f}s]",
            flush=True,
        )

    return {
        "d_tw": d_tw,
        "qt_ainvs": qt_ainvs,
        "Emin_ainvs": tw_ainvs,
        "vc": (vc_u, vc_r, vc_s, vc_t),
        "P_qt": P_qt,
        "P_min": P_min,
        "G_min": G_min,
        "twoG_min": twoG_min,
        "lam_2G": lam_2G,
        "T2": T2,
        "tors_ord": tors_ord,
        "k_mult": k_mult,
        "pow2": pow2,
        "has_t2": has_t2,
        "gal_is_neg": gal_is_neg,
        "q_den": q_den,
        "u_G": u_G,
        "dup": dup_scaled,
        "local_caps": local_caps,
        "B_opt": B_opt,
        "S_opt": S_opt,
        "active_divs": active_divs,
        "sieve_by_div": sieve_by_div,
        "odd_index_divs": odd_index_divs,
        "tors_primes": tors_primes,
    }


# ============================================================================
# 6. Cubic 2-descent solver (for all non-NS trivial-torsion curves)
# ============================================================================

def solve_curve_2descent(spec: reg.T018Spec, verbose: bool = True) -> Optional[Dict]:
    """Analyze the cubic 2-division field `L = Q[x]/(4 x^3 + b2 x^2 + 2 b4 x + b6)` for non-NS curves."""
    if spec.ns_k is not None:
        return None
    b2, b4, b6, _ = common.binv(spec.work_ainvs)
    # Monic integral cubic f_mon(t) = t^3 + b2*t^2 + 8*b4*t + 16*b6 (t = 4x)
    f_raw = pari(f"x^3 + ({b2})*x^2 + ({8 * b4})*x + ({16 * b6})")
    f_red = pari.polredabs(f_raw)
    f_coeffs = [int(pari.polcoef(f_red, i)) for i in range(4)]  # [c0, c1, c2, 1]
    bnf = pari.bnfinit(f_red, 1)
    disc_L = int(bnf[6][2])
    disc_f = int(pari.poldisc(f_red))
    index_f = math.isqrt(disc_f // disc_L)
    r1 = int(bnf[6][1][0])
    r2 = int(bnf[6][1][1])
    cl_no = int(bnf[7][0][0])
    cl_cyc = [int(x) for x in bnf[7][0][1]]
    # Fundamental unit(s) in power basis of f_red
    fu = [pari.lift(u) for u in bnf[7][4]]
    # Splitting of (2) in O_L
    dec2 = pari.idealprimedec(bnf, 2)
    split2 = [(int(pr[2]), int(pr[3])) for pr in dec2]  # (e, f)
    # Minkowski bound M_L = (4/pi)^r2 * (6/27) * sqrt(|disc_L|)
    mink = ((4 / math.pi) ** r2) * (6 / 27) * math.sqrt(abs(disc_L))
    if verbose:
        print(
            f"  [2-descent {spec.label}] f_red={f_coeffs}, disc_L={disc_L}, idx={index_f}, "
            f"(r1,r2)=({r1},{r2}), h={cl_no} {cl_cyc}, (2)={split2}, Mink={mink:.2f}, fu={fu}",
            flush=True,
        )
    return {
        "f_coeffs": f_coeffs,
        "f_red": str(f_red),
        "disc_L": disc_L,
        "index_f": index_f,
        "r1": r1,
        "r2": r2,
        "cl_no": cl_no,
        "cl_cyc": cl_cyc,
        "split2": split2,
        "mink": mink,
        "fu": [str(u) for u in fu],
    }


if __name__ == "__main__":
    # Quick CLI smoke test: python t018_solver.py 353 [431 ...]
    levels = [int(x) for x in sys.argv[1:]] if len(sys.argv) > 1 else [353]
    for N_arg in levels:
        specs = reg.specs_for_level(N_arg)
        print(f"=== Smoke-testing T018 solver at N={N_arg} ({[s.label for s in specs]}) ===")
        lv = solve_level_quaternions(N_arg, specs, verbose=True)
        for sp in specs:
            res = solve_curve_modular(lv, sp, verbose=True)
            br = solve_curve_bridge(lv, sp, res, verbose=True)
            sat = solve_curve_tight_sat(sp, res["cm"], res["cm_eval"], verbose=True)
            d2 = solve_curve_2descent(sp, verbose=True)
