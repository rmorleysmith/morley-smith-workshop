"""The Hecke-eigenform data of the orbit eigenvectors (exact arithmetic over the Hecke fields).

For a level p and the Galois orbits of hecke_orbits.py (eigenvector psi(y) = sum_k y^k v_k over
K = Q[y]/(P), P monic in Z[y] of degree d), this script computes, and asserts exactly:

  * the coordinates p_t of y^d = sum_t p_t y^t modulo P;
  * the line certificate at the commuting prime m0 of the corpus's CommCheck (2, or 3 at 113): with
    N(y) = (r_kj(2 m0) - 2 a_{m0}(y) w_k delta_kj) and M0(y) = psi_{a0}(y) I - psi(y) e_{a0}^T, an
    integer-coordinate matrix C(y) and an integer dd != 0 with C(y) N(y) = dd M0(y) in K: every
    kernel vector of N(alpha) is a multiple of psi(alpha), so the a_{m0}(alpha)-eigenspace of B(m0)
    is the line of phi(alpha) = w psi(alpha); m0 is a line prime of the orbit;
  * a theta row i0 of the Brandt table (the cheapest with psi_{i0}(y) a unit of K for every orbit),
    its representation numbers r_{i0 j}(2m), m <= M, by PARI's qfrep, and an inverse certificate
    psi_{i0}(y) u(y) = c, c a nonzero integer;
  * the Hecke eigenvalues a_m(y) = (sum_j r_{i0 j}(2m) psi_j(y)) / (2 w_{i0} psi_{i0}(y)) for
    m <= M: they lie in Z[y], they equal PARI's mfcoefs of the eigenform for every m <= M, and they
    satisfy the Hecke relations a(q i) + [q | i] q a(i/q) = a(q) a(i) for every prime q < S and
    every i < S, where S exceeds Sturm's bound floor(2(p + 1)/12) of S_2(Gamma_0(p)) and
    M = max q i.

gen_hecke_levels.py writes these data as Lean certificates.

Usage (from the repository root):  python scripts/numerics/convex_hulls/hecke_tables.py 73
"""

import glob
import math
import re
import sys
from fractions import Fraction
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hecke_orbits as H  # noqa: E402

pari = H.pari
TS = H.TS
COMM = {113: 3}  # the corpus's CommCheck prime; 2 elsewhere


def sturm_S(p):
    return 2 * (p + 1) // 12 + 1


def primes_below(S):
    return [q for q in range(2, S) if all(q % r for r in range(2, q))]


def M_needed(p):
    S = sturm_S(p)
    return max(q * i for q in primes_below(S) for i in range(S))


def parse_mat(s):
    return [[int(x) for x in r.replace("\n", " ").split(",")] for r in s.split(";")]


def lattices(p):
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}*.lean")))
    pat = rf"def L{p}_(\d+)_(\d+) : EvenQuatGram {p} where\s*\n\s*G := !!\[(.*?)\]\s*\n\s*A := !!\[(.*?)\]"
    return {(int(i), int(j)): (parse_mat(G), parse_mat(A)) for i, j, G, A in re.findall(pat, src, re.S)}


def box_bounds(A, N, M):
    bs = []
    for i in range(4):
        b = math.isqrt((2 * M * A[i][i]) // N)
        while N * (b + 1) ** 2 <= 2 * M * A[i][i]:
            b += 1
        bs.append(b)
    return bs


def qfrep_row(G, M):
    reps = [int(x) for x in pari.qfrep(pari.matrix(4, 4, [G[a][b] for a in range(4) for b in range(4)]), M, 1)]
    return [1] + [2 * reps[m - 1] for m in range(1, M + 1)]


def Y(k):
    return pari("y") ** k


def kpoly(c):
    return sum(c[k] * Y(k) for k in range(len(c)))


def coords(x, d):
    """Rational coordinates of a polmod (or rational) in the basis 1, y, ..., y^{d-1}."""
    f = pari.lift(x) if d > 1 else x
    return [Fraction(str(pari.polcoef(f, k, "y"))) for k in range(d)]


def struct_consts(P, d):
    T = [[[0] * d for _ in range(d)] for _ in range(d)]
    for a in range(d):
        for b in range(d):
            c = coords(pari.Mod(Y(a + b), P), d)
            assert all(x.denominator == 1 for x in c)
            T[a][b] = [int(x) for x in c]
    return T


def mulC(T, c, c2):
    d = len(c)
    return [sum(c[a] * c2[b] * T[a][b][t] for a in range(d) for b in range(d)) for t in range(d)]


def line_cert(p, w, h, r, o, m0):
    """C (h x h x d integer coordinates) and dd with C N = dd M0 over K."""
    P = pari(o["P"])
    d = o["d"]
    K = lambda f: pari.Mod(f, P)
    psi = [K(sum(o["v"][k][j] * Y(k) for k in range(d))) for j in range(h)]
    a = K(pari(o["aps"][m0]))
    a0 = o["a0"]
    Nm = [[K(r(k, j, m0)) - (K(2 * w[j]) * a if k == j else K(0)) for j in range(h)] for k in range(h)]
    NT = pari.matrix(h, h, [Nm[k][j] for j in range(h) for k in range(h)])  # transpose
    C = []
    for i in range(h):
        rhs = pari.matrix(h, 1, [(psi[a0] if j == i else K(0)) - (psi[i] if j == a0 else K(0)) for j in range(h)])
        s = pari.matinverseimage(NT, rhs)
        assert int(pari.matsize(s)[1]) == 1, (p, o["P"], i)
        C.append([s[k, 0] for k in range(h)])
    Cq = [[coords(C[i][k], d) for k in range(h)] for i in range(h)]
    dd = lcm(*[x.denominator for row in Cq for c in row for x in c])
    Cc = [[[int(x * dd) for x in c] for c in row] for row in Cq]
    T = struct_consts(P, d)
    Nc = [[[r(k, j, m0) if t == 0 else 0 for t in range(d)] for j in range(h)] for k in range(h)]
    ac = [int(x) for x in coords(a, d)]
    for k in range(h):
        for t in range(d):
            Nc[k][k][t] -= 2 * w[k] * ac[t]
    psic = [[o["v"][t][j] for t in range(d)] for j in range(h)]
    for i in range(h):
        for j in range(h):
            lhs = [sum(mulC(T, Cc[i][k], Nc[k][j])[t] for k in range(h)) for t in range(d)]
            rhs = [dd * ((psic[a0][t] if i == j else 0) - (psic[i][t] if j == a0 else 0)) for t in range(d)]
            assert lhs == rhs, (p, o["P"], i, j)
    return dict(C=Cc, dd=dd, T=T, ac=ac, Nc=Nc)


def is_unit(f, P):
    """f(y) is nonzero at every root of P (gcd 1 over Q)."""
    return int(pari.poldegree(pari.gcd(f, P))) == 0 and f != 0


def level(p, verbose=True):
    w, h, r, B, orbs = H.level(p, verbose=False)
    S = sturm_S(p)
    M = M_needed(p)
    m0 = COMM.get(p, 2)
    irr = [o for o in orbs if o["d"] > 1]
    L = lattices(p)
    # the cheapest theta row with psi_{i0} a unit for every irrational orbit
    cands = []
    for i0 in range(h):
        if not all(is_unit(kpoly([o["v"][k][i0] for k in range(o["d"])]), pari(o["P"])) for o in irr):
            continue
        cost = sum(math.prod(2 * b + 1 for b in box_bounds(L[(min(i0, j), max(i0, j))][1], p, M)) for j in range(h))
        cands.append((cost, i0))
    cost, i0 = min(cands)
    rows = [qfrep_row(L[(min(i0, j), max(i0, j))][0], M) for j in range(h)]
    for j in range(h):
        for m in range(8):  # the corpus's tables reach m = 7 at every level
            assert rows[j][m] == r(i0, j, m), (p, i0, j, m)
    mf = pari.mfinit([p, 2, 1], 0)
    basis = pari.mfeigenbasis(mf)
    out = []
    for k, o in enumerate(orbs):
        if o["d"] == 1:
            continue
        P = pari(o["P"])
        d = o["d"]
        Kf = lambda f: pari.Mod(f, P)
        psi = [Kf(kpoly([o["v"][t][j] for t in range(d)])) for j in range(h)]
        am = [Kf(0)] + [sum(rows[j][m] * psi[j] for j in range(h)) / (2 * w[i0] * psi[i0]) for m in range(1, M + 1)]
        co = pari.mfcoefs(basis[k], M)
        for m in range(M + 1):
            assert am[m] == pari.Mod(pari.lift(co[m]), P), (p, o["P"], m)
        for q in primes_below(S):
            for i in range(S):
                assert am[q * i] + (q * am[i // q] if i % q == 0 else 0) == am[q] * am[i], (p, q, i)
        amq = [coords(x, d) for x in am]
        den = lcm(*[x.denominator for c in amq for x in c])
        assert den == 1, (p, o["P"], den)  # a_m(y) in Z[y]: the Lean tables are its coordinates
        amc = [[int(x) for x in c] for c in amq]
        assert o["lines"][m0], (p, o["P"], m0)
        cert = line_cert(p, w, h, r, o, m0)
        # alpha^d = sum_t pc_t alpha^t, and an inverse certificate psi_{i0}(y) u(y) = c (c != 0)
        pc = [int(x) for x in coords(pari.Mod(Y(d), P), d)]
        inv = coords(1 / psi[i0], d)
        c = lcm(*[x.denominator for x in inv])
        u = [int(x * c) for x in inv]
        assert pari.Mod(kpoly([o["v"][t][i0] for t in range(d)]) * kpoly(u), P) == pari.Mod(c, P)
        out.append(dict(k=k, orb=o, am=amc, den=den, pc=pc, u=u, uc=c, **cert))
        if verbose:
            big = max(abs(x) for row in cert["C"] for c in row for x in c)
            print(f"  {p} orbit {o['P']}: den = {den}, line cert dd = {cert['dd']}, max |C| = {big}")
    if verbose:
        print(f"level {p}: S = {S}, M = {M}, m0 = {m0}, theta row i0 = {i0} ({cost} box points)")
    return dict(p=p, w=w, h=h, S=S, M=M, m0=m0, i0=i0, rows=rows, orbs=out, cost=cost)


if __name__ == "__main__":
    for p in [int(x) for x in sys.argv[1:]]:
        level(p)
