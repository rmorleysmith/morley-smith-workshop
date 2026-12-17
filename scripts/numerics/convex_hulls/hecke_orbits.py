"""Brandt eigenvectors over the Hecke fields, from the corpus's theta tables (exact arithmetic).

For a level p of TernarySplit/, read w{p} and the representation numbers r_ij(2m), m <= 11
(sh{p}_i_j in TernarySplit/Q{p}Theta*.lean), form the Brandt matrices
B(m)_ij = r_ij(2m) / (2 w_j), and for every Galois orbit of newforms of level p (PARI's
mfeigenbasis / mffields) compute the eigenvector over K = Q[y]/(P), P the orbit's field polynomial:

    phi(y) = sum_k y^k phi_k,   B(l) phi = a_l(y) phi  for every prime l <= 11, l != p,

with a_l the PARI coefficients of the orbit. The module coefficients psi = phi / w are scaled to
integer vectors v_k (psi(y) = sum_k y^k v_k). The script asserts the eigen equations exactly,
that each v_k has degree zero (sum = 0), that the kernel of B(l) - a_l(y) over K is a line, and
that the rational eigenvectors and the v_k together span the degree-zero space.

Usage (from the repository root):  python scripts/numerics/convex_hulls/hecke_orbits.py 67 73
"""

import re
import sys
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from pathlib import Path

import cypari2

pari = cypari2.Pari()
pari.allocatemem(10 ** 9)

ROOT = Path(__file__).resolve().parents[3]
TS = ROOT / "tau-track" / "TauTrack" / "TernarySplit"
PRIMES = [2, 3, 5, 7, 11]


def read_w(p):
    txt = (TS / f"Q{p}Orders.lean").read_text()
    m = re.search(rf"^def w{p} : Fin \d+ → ℕ := !\[([^\]]*)\]", txt, re.M)
    return [int(x) for x in m.group(1).split(",")]


def read_sh(p, h):
    sh = {}
    for f in sorted(TS.glob(f"Q{p}Theta*.lean")):
        for i, j, body in re.findall(rf"^def sh{p}_(\d+)_(\d+) : List ℕ := \[([^\]]*)\]", f.read_text(), re.M):
            sh[(int(i), int(j))] = [int(x) for x in body.split(",")]
    assert len(sh) == h * (h + 1) // 2, (p, len(sh))
    top = min(len(x) for x in sh.values()) - 1
    return (lambda i, j, m: sh[(min(i, j), max(i, j))][m]), top


def brandt(p):
    w = read_w(p)
    h = len(w)
    r, top = read_sh(p, h)
    B = {m: [[Fraction(r(i, j, m), 2 * w[j]) for j in range(h)] for i in range(h)] for m in range(1, top + 1)}
    for i in range(h):
        for j in range(h):
            assert r(i, j, 1) == (2 * w[j] if i == j else 0)
    return w, h, r, B


TOP = [11]


def orbits(p):
    mf = pari.mfinit([p, 2, 1], 0)
    L = pari.mfeigenbasis(mf)
    fields = pari.mffields(mf)
    al = pari.mfatkineigenvalues(mf, p)
    out = []
    for k, F in enumerate(L):
        P = fields[k]
        co = pari.mfcoefs(F, 11)
        aps = {l: pari.lift(co[l]) for l in PRIMES if l != p and l <= TOP[0]}
        out.append((P, aps, int(al[k][0])))
    return out


def polcoeffs(f, d):
    """Coefficients c_0..c_{d-1} of a polynomial in y (of degree < d) as Fractions."""
    f = pari(f)
    return [Fraction(str(pari.polcoef(f, k, "y"))) for k in range(d)]


def eigvec(p, w, h, B, P, aps):
    d = int(pari.poldegree(P))
    if d == 1:
        Ky = lambda f: pari(f)
    else:
        Ky = lambda f: pari.Mod(f, P)
    rows = []
    for l, a in aps.items():
        for i in range(h):
            rows.append([Ky(str(B[l][i][j])) - (Ky(a) if i == j else 0) for j in range(h)])
    M = pari.matrix(len(rows), h, [x for r in rows for x in r])
    K = pari.matker(M)
    assert int(pari.matsize(K)[1]) == 1, (p, P)
    for l, a in aps.items():  # the kernel of each single B(l) - a_l over K
        Ml = pari.matrix(h, h, [Ky(str(B[l][i][j])) - (Ky(a) if i == j else 0) for i in range(h) for j in range(h)])
        aps[l] = (a, int(pari.matsize(pari.matker(Ml))[1]) == 1)
    phi = [K[0][j] for j in range(h)]
    # psi = phi / w, normalised so that psi_{a0} = 1 at the first nonzero entry, then cleared of denominators
    psi = [x / w[j] for j, x in enumerate(phi)]
    a0 = next(j for j in range(h) if psi[j] != 0)
    psi = [x / psi[a0] for x in psi]
    V = [polcoeffs(pari.lift(x) if d > 1 else x, d) for x in psi]  # V[j][k]
    den = lcm(*[c.denominator for row in V for c in row])
    V = [[int(c * den) for c in row] for row in V]
    g = reduce(gcd, [c for row in V for c in row])
    V = [[c // g for c in row] for row in V]
    v = [[V[j][k] for j in range(h)] for k in range(d)]  # v[k][j]
    for k in range(d):
        assert sum(v[k]) == 0, (p, P, k)
    return d, a0, v


def check_eigen(p, w, h, r, P, d, v, aps):
    """Exact check of sum_j r_ij(2l) psi_j = 2 w_i a_l psi_i over Q[y]/(P)."""
    Pp = pari(P)
    for l, (a, _) in aps.items():
        for i in range(h):
            lhs = sum(r(i, j, l) * sum(v[k][j] * pari("y") ** k for k in range(d)) for j in range(h))
            rhs = 2 * w[i] * pari(a) * sum(v[k][i] * pari("y") ** k for k in range(d))
            assert pari.Mod(lhs - rhs, Pp) == 0 if d > 1 else lhs == rhs, (p, l, i)


def rank_q(vecs):
    if not vecs:
        return 0
    return int(pari.matrank(pari.matrix(len(vecs), len(vecs[0]), [x for r in vecs for x in r])))


def level(p, verbose=True):
    w, h, r, B = brandt(p)
    TOP[0] = max(B)
    out = []
    span = []
    for P, aps, al in orbits(p):
        d, a0, v = eigvec(p, w, h, B, P, dict(aps))
        aps2 = dict(aps)
        d2, a02, v2 = d, a0, v
        lines = {}
        for l, a in aps.items():
            Ky = (lambda f: pari.Mod(f, P)) if d > 1 else (lambda f: pari(f))
            Ml = pari.matrix(h, h, [Ky(str(B[l][i][j])) - (Ky(a) if i == j else 0) for i in range(h) for j in range(h)])
            lines[l] = int(pari.matsize(pari.matker(Ml))[1]) == 1
        check_eigen(p, w, h, r, P, d, v, {l: (a, None) for l, a in aps.items()})
        # psi(alpha) spans the a_l(alpha)-eigenspace of B(l) over K for some l <= 11 (a "line
        # prime"), so it is the Brandt eigenvector of the newform (the Brandt matrices commute)
        assert any(lines.values()), (p, str(P), "no line prime")
        span += v
        out.append(dict(P=str(P), d=d, AL=al, eps=-al, a0=a0, v=v, aps={l: str(a) for l, a in aps.items()},
                        lines=lines))
        if verbose:
            print(f"  orbit P = {P}, d = {d}, w_p = {al}, a0 = {a0}, line primes = {[l for l in lines if lines[l]]}")
            for k in range(d):
                print(f"    v_{k} = {v[k]}")
    assert rank_q(span) == h - 1, (p, rank_q(span))
    return w, h, r, B, out


if __name__ == "__main__":
    for p in [int(x) for x in sys.argv[1:]]:
        print(f"level {p}")
        level(p)
