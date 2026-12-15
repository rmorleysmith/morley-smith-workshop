"""Genus-2 representation numbers and orbital (Böcherer) sums, following the corpus definitions.

Corpus (tau-track/TauTrack/GrossZagier/KleinOrbitalBocherer.lean, BochererBridge.lean):
  quatRep2 G T      = #{X in (Z^4)^2 : X_i^T G X_j = T_ij}
  reducedEvenForms D = Gauss-reduced T = [[2a, b], [b, 2c]], b^2 - 4ac = D:
                       |b| <= a <= c, b != -a, (a = c -> b >= 0)
  autSL2Card T      = 4 if b = 0 and a = c; 6 if a = b = c; else 2
  orbitalSum G D    = sum_{T in reducedEvenForms D} quatRep2 G T / autSL2Card T
  wedge2 G          = 6 x 6 compound matrix in the Plücker order 01, 02, 03, 12, 13, 23
  pf p              = p0 p5 - p1 p4 + p2 p3

Everything is exact (Python integers and Fractions).
"""
from fractions import Fraction as Fr
from math import gcd, isqrt

import numpy as np

from qalg import pari, pmat, short_vectors

PI = [0, 0, 0, 1, 1, 2]
PJ = [1, 2, 3, 2, 3, 3]


def reduced_even_forms(D):
    """Corpus reducedEvenForms D, as tuples (a, b, c) for T = [[2a, b], [b, 2c]]."""
    assert D < 0
    n = -D
    out = []
    a = 1
    while 3*a*a <= n:
        for b in range(-a + 1, a + 1):
            if (b*b + n) % (4*a):
                continue
            c = (b*b + n) // (4*a)
            if c < a:
                continue
            if a == c and b < 0:
                continue
            out.append((a, b, c))
        a += 1
    return out


def aut_sl2(T):
    a, b, c = T
    if b == 0 and a == c:
        return 4
    if a == b and b == c:
        return 6
    return 2


def T_matrix(T):
    a, b, c = T
    return [[2*a, b], [b, 2*c]]


def discriminants(Dmax):
    return [D for D in range(-3, -Dmax - 1, -1) if D % 4 in (0, 1)]


class Rep2:
    """Genus-2 representation numbers r(T) of an even quaternary Gram matrix G for all reduced
    T with |disc T| <= Dmax, and the orbital sums S(D)."""

    def __init__(self, G, Dmax):
        self.G = [list(r) for r in G]
        self.Dmax = Dmax
        amax = isqrt(Dmax // 3) + 1
        cmax = (Dmax + 1) // 4 + 1
        vecs = short_vectors(self.G, 2*cmax)
        by = {}
        for x, q in vecs:
            by.setdefault(q // 2, []).append(x)
        Gm = np.array(self.G, dtype=np.int64)
        arr = {k: np.array(v, dtype=np.int64) for k, v in by.items()}
        self.r = {}
        for a in range(1, amax + 1):
            if a not in arr:
                # still record zero counts for reduced forms with this a
                pass
            for c in range(a, (Dmax + a*a)//(4*a) + 1):
                bs = [b for b in range(-a + 1, a + 1)
                      if 4*a*c - b*b <= Dmax and not (a == c and b < 0)]
                if not bs:
                    continue
                if a in arr and c in arr:
                    M = arr[a] @ Gm @ arr[c].T
                    vals, cnts = np.unique(M, return_counts=True)
                    hist = dict(zip(vals.tolist(), cnts.tolist()))
                else:
                    hist = {}
                for b in bs:
                    self.r[(a, b, c)] = int(hist.get(b, 0))
        self.S = {}
        for D in discriminants(Dmax):
            s = Fr(0)
            for T in reduced_even_forms(D):
                s += Fr(self.r[T], aut_sl2(T))
            self.S[D] = s

    def coeff(self, T):
        return self.r[T]


def wedge2(G):
    return [[G[PI[p]][PI[q]]*G[PJ[p]][PJ[q]] - G[PI[p]][PJ[q]]*G[PJ[p]][PI[q]]
             for q in range(6)] for p in range(6)]


PF = [[0, 0, 0, 0, 0, 1],
      [0, 0, 0, 0, -1, 0],
      [0, 0, 0, 1, 0, 0],
      [0, 0, 1, 0, 0, 0],
      [0, -1, 0, 0, 0, 0],
      [1, 0, 0, 0, 0, 0]]          # p^T PF p = 2 pf(p)


def pf(p):
    return p[0]*p[5] - p[1]*p[4] + p[2]*p[3]


def sigma1(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


def plucker_orbit_counts(G, Dmax):
    """sum_{p in Z^6, pf p = 0, p^T wedge2(G) p = -D} sigma_1(gcd p), for -Dmax <= D < 0.
    By the corpus theorem (pluckerFiberQuotEquiv_of_gcd6_eq, orbitalRepSum_eq_card_sl2Orbits)
    this is the orbital sum S_G(D)."""
    W = wedge2(G)
    out = {D: 0 for D in discriminants(Dmax)}
    for p, q in short_vectors(W, Dmax):
        if pf(p) != 0:
            continue
        g = 0
        for c in p:
            g = gcd(g, abs(c))
        D = -q
        if D in out:
            out[D] += sigma1(g)
        else:
            assert q % 4 in (0, 3)
    return out


def plucker(x1, x2):
    return tuple(x1[PI[k]]*x2[PJ[k]] - x1[PJ[k]]*x2[PI[k]] for k in range(6))
