#!/usr/bin/env python3
"""Tunnell's classes n = 1 (mod 8) and n = 2m, m = 1 (mod 4): the count in the Hurwitz order.

Asserting companion of tau-track/TauTrack/GrossZagier/TunnellClassesHurwitz*.lean and of
docs/TUNNELL-CLASSES-1-2.md, Section 11. Exact integer arithmetic throughout.

For N squarefree, N = 1, 2 (mod 4), let E(N) be the integer vectors of norm N, read as pure
quaternions, and O the Hurwitz order. For alpha, beta in E(N), b in O put
y+ = alpha b + b beta, y- = alpha b - b beta, so that nrd y+ + nrd y- = 4N nrd b.

  fine(N; k+, k-) = #{(alpha, beta, b) : nrd y+ = k+, nrd y- = k-}      (Lean: fineCount)
  H(N; m)         = #{(alpha, beta, b) : nrd b = m, 32 | nrd y-}        (Lean: hurwitzCount)

Asserted, for the N of each class below the bound and m = 0..8:

 (Z)  #E(N)^2 = 576 c0^2, c0 = h(-4N)/2                       (Lean: hurwitzCount_zero_eq)
 (B)  fine(N; 4Nm, 0) = 576 c0 r_K(m), m >= 1                 (Lean: FineBoundary, a hypothesis)
 (I)  class S (N = n, c = 4, L = 8, psi = chi_{-4}); class U (N = 2m', c = 8, L = 4,
      psi = chi_{-8}): for n1 + L n2 = m Do, n1, n2 >= 1,
      fine(N; c n1, 32 n2) = 576 genusTermTw(L; n1, n2)       (Lean: FineInteriorS/U, hypotheses)
 (H)  H(N; m) = sum_j fine(N; 4Nm - 32j, 32j) = 576 genusSum(m)
                                    (Lean: hurwitzCount_eq_sum_fineCount, HurwitzCountS/U)
 (T)  H(N; m) = 18 sturmS(N00, N01, N10, N11; m) resp. 18 sturmU(N0, N2; m)
                                    (Lean: hurwitzCount_S, hurwitzCount_U, proved)

Usage: tunnell_classes_hurwitz.py [bound]   (default 60; classes S up to bound, U up to bound/2)
"""
import os
import sys
from fractions import Fraction as Fr
from math import isqrt

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tunnell_classes_interface import (  # noqa: E402
    SHELLS_S, SHELLS_SA, SHELLS_SAB, SHELLS_U, SHELLS_UJ, const_term, emb_S, emb_U, kron,
    odd_trace_rhs, prime_discrs, r_genus_tw, squarefree, sturm_S, sturm_U)

import sympy as sp  # noqa: E402


def vec3(N):
    R = isqrt(N)
    return np.array([(a, b, c) for a in range(-R, R + 1) for b in range(-R, R + 1)
                     for c in range(-R, R + 1) if a*a + b*b + c*c == N], dtype=np.int64)


def hurwitz_doubled(m):
    """The elements of the Hurwitz order of norm m, in doubled coordinates B = 2b."""
    R = isqrt(4*m)
    out = []
    for B0 in range(-R, R + 1):
        for B1 in range(-R, R + 1):
            if (B0 - B1) % 2:
                continue
            for B2 in range(-R, R + 1):
                if (B0 - B2) % 2:
                    continue
                v = 4*m - B0*B0 - B1*B1 - B2*B2
                if v < 0:
                    continue
                B3 = isqrt(v)
                if B3*B3 != v or (B0 - B3) % 2:
                    continue
                out.append((B0, B1, B2, B3))
                if B3:
                    out.append((B0, B1, B2, -B3))
    return np.array(out, dtype=np.int64).reshape(-1, 4)


def fine_counts(E, N, m):
    """{k- : #{(alpha, beta, b) : nrd b = m, nrd y- = k-}}; then nrd y+ = 4Nm - k-."""
    out = {}
    for B in hurwitz_doubled(m):
        B0, Bv = B[0], B[1:]
        # alpha*B and B*beta, alpha = (0, a), beta = (0, c)
        L = np.concatenate([-(E @ Bv)[:, None], B0*E + np.cross(E, Bv)], axis=1)
        Rr = np.concatenate([-(E @ Bv)[:, None], B0*E + np.cross(Bv, E)], axis=1)
        dot = L @ Rr.T                       # <alpha B, B beta>; |alpha B|^2 = 4 N m
        assert not (dot % 2).any()
        km = 2*N*m - dot//2                  # nrd(alpha b - b beta)
        vals, cnts = np.unique(km, return_counts=True)
        for v, c in zip(vals.tolist(), cnts.tolist()):
            out[v] = out.get(v, 0) + c
    return out


def genus_term_tw(Np, Do, psi, k1, k2):
    P = prime_discrs(Do)
    tot = 0
    for mask in range(1 << len(P)):
        S = [P[i] for i in range(len(P)) if mask >> i & 1]
        if any(k1 % p for (_, p) in S):
            continue
        D1 = 1
        for (d, _) in S:
            D1 *= d
        D2p = Do//D1
        tot += kron(D1, -Np)*r_genus_tw(D1, D2p, psi, k1)*r_genus_tw(D1, D2p, psi, k2)
    return tot


def check(cls, N, Do, D2, c, L, maxm):
    D = -4*N
    assert D == D2*Do and 4*N == c*Do and c*L == 32
    psi = lambda k: kron(D2, k)
    c0 = const_term(D)
    rK = lambda k: sum(kron(D, d) for d in sp.divisors(k))
    E = vec3(N)
    assert len(E)**2 == 576*c0*c0, ("Z", N)
    for m in range(1, maxm + 1):
        f = fine_counts(E, N, m)
        assert sum(f.values()) == len(E)**2*len(hurwitz_doubled(m))
        assert f.get(0, 0) == 576*c0*rK(m), ("B", N, m, f.get(0, 0), 576*c0*rK(m))
        # the same count with y+ = 0 (replace beta by -beta)
        assert f.get(4*N*m, 0) == 576*c0*rK(m), ("B'", N, m)
        tot = 0
        for km, cnt in f.items():
            if km % 32:
                continue
            tot += cnt
            n2 = km//32
            kp = 4*N*m - km
            if km == 0 or kp == 0:
                continue
            assert kp % c == 0
            n1 = kp//c
            assert n1 + L*n2 == m*Do
            g = genus_term_tw(L, Do, psi, n1, n2)
            assert cnt == 576*g, ("I", cls, N, m, n1, n2, cnt, 576*g)
        # interior terms with no triple at all must have a vanishing genus term
        for n2 in range(1, m*Do//L + 1):
            n1 = m*Do - L*n2
            if n1 >= 1 and 32*n2 not in f:
                assert genus_term_tw(L, Do, psi, n1, n2) == 0, ("I0", cls, N, m, n1, n2)
        assert tot == 576*odd_trace_rhs(L, Do, D2, m), ("H", cls, N, m)
        if cls == "S":
            Nt = emb_S(N)
            sh = (SHELLS_S, SHELLS_SA, SHELLS_SAB)
            assert tot == 18*sturm_S(Nt[(0, 0)], Nt[(0, 1)], Nt[(1, 0)], Nt[(1, 1)], m, sh), \
                ("T", cls, N, m)
        else:
            Nt = emb_U(Do)
            assert Nt[1] == Nt[3] == 0
            assert tot == 18*sturm_U(Nt[0], Nt[2], m, (SHELLS_U, SHELLS_UJ)), ("T", cls, N, m)


def main(bound, maxm=8):
    nS = nU = 0
    for n in range(9, bound + 1, 8):
        if squarefree(n):
            check("S", n, n, -4, 4, 8, maxm)
            nS += 1
    for m1 in range(5, bound//2 + 1, 4):
        if squarefree(m1):
            check("U", 2*m1, m1, -8, 8, 4, maxm)
            nU += 1
    print(f"(Z), (B), (I), (H), (T) confirmed: {nS} values n = 1 (mod 8), n <= {bound}; "
          f"{nU} values n = 2m, m = 1 (mod 4), m <= {bound//2}; m = 1..{maxm}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 60)
