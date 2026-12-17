"""The rung-1 J-series certificate for f_N (x) chi_D, at any level N.

Usage: python gen_twist_rung1.py LEVEL D [output.lean]

LEVEL is 11, 17, 19 or 37 (the optimal curves 11a1, 17a1, 19a1, 37a1); D is a negative fundamental
discriminant prime to LEVEL in which LEVEL splits, so that f_N (x) chi_D has root number -1.

For x = 2 pi / sqrt(N D^2) the script finds rational enclosures u <= 1/x <= u', q <= e^{-x} <= q'
and a truncation M, and asserts in exact rational arithmetic (fractions.Fraction) the certificate of
TwistFamily.DerivSeries.series_pos_of_certificate:

    u'^2 q'^(M+1) / (1 - q') - sum_{2 <= m <= M} min(a_m, 0) U_m  <  l2 * sum_{k<5} chordLow(u, u', q, q', k),

with U_m = q'^m (A_k u'/m + u'^2/(2^k m^2)) the tangent bound at 2^k (k in {0, 1, 2}, the best per m),
A_k >= k log 2 - 1 + 2^-k, and |a_m| <= m^2 for the tail.  The enclosures of x are derived from
rational bounds for pi and sqrt(N D^2), and those of e^{-x} from the Taylor polynomial of degree 7 with
the remainder of Complex.exp_bound, all in exact arithmetic.  mpmath only proposes the rationals.

* LEVEL 11, D = -19 or -43: after the generic check, the Lean module Rung1/Twist11m{q}.lean is
  written by gen_twist11_rung1.py (its template uses the level-11 descent models).
* LEVEL 17 or 19, D = -8: the script also checks the constants of the corpus's certificates
  TwistFamily.Deriv17.cert17 and TwistFamily.Deriv19.cert19 (u, u', q, q', M = 25 and the tangent
  points of U17, U19) against the same exact inequalities.
* Other (LEVEL, D): the certificate is checked and its parameters printed; no Lean module is
  written, since the corpus has no Heegner system over Q(sqrt D) for the rank.

Coefficients are those of the optimal curve (Euler product by point counts in cypari2's ellan),
twisted by the Kronecker symbol (D/m).
"""
from fractions import Fraction as Fr
from math import factorial, gcd
import os
import runpy
import sys

import cypari2
from mpmath import mp, mpf, sqrt, pi, e1, floor, ceil

mp.dps = 60
pari = cypari2.Pari()

CURVES = {11: [0, -1, 1, -10, -20], 17: [1, -1, 1, -1, -14], 19: [0, 1, 1, -9, -15],
          37: [0, 0, 1, -1, 0]}
# Rational bounds for pi (20 decimals) and log 2 (6 decimals).
PI_LO, PI_HI = Fr(314159265358979323846, 10**20), Fr(314159265358979323847, 10**20)
L2_LO, L2_HI = Fr(693147, 10**6), Fr(693148, 10**6)


def kron(D, m):
    return int(pari.kronecker(D, m))


def coeffs(level, D, M):
    a = [0] + [int(t) for t in pari.ellan(pari.ellinit(CURVES[level]), M)]
    assert int(pari.ellglobalred(pari.ellinit(CURVES[level]))[0]) == level
    v = [kron(D, m) * a[m] for m in range(M + 1)]
    assert all(abs(v[m]) <= m * m for m in range(M + 1))
    return v


def x_bounds(N2):
    """Exact rational bounds x_lo < 2 pi / sqrt(N2) < x_hi."""
    S = 10**12
    s = sqrt(N2)
    s_lo, s_hi = Fr(int(floor(s * S)), S), Fr(int(ceil(s * S)), S)
    assert s_lo**2 < N2 < s_hi**2
    return 2 * PI_LO / s_hi, 2 * PI_HI / s_lo


def taylor(y, n):
    return sum(Fr(y)**k / factorial(k) for k in range(n))


def rem(y, n):
    """Complex.exp_bound: |e^y - sum_{k<n} y^k/k!| <= |y|^n (n+1)/(n! n) for |y| <= 1."""
    return abs(Fr(y))**n * Fr(n + 1, factorial(n) * n)


def check_enclosures(N2, u, u2, q, q2):
    """u <= 1/x <= u2 and q <= e^{-x} <= q2, exactly."""
    xl, xh = x_bounds(N2)
    assert u * xh <= 1 and u2 * xl >= 1 and u > 0
    assert xh <= 1
    lo = taylor(-xh, 8) - rem(xh, 8)
    hi = taylor(-xl, 8) + rem(xl, 8)
    assert q <= lo and hi <= q2 and q >= 0 and q2 < 1


def propose(N2, dd):
    """Rational enclosures with dd decimals."""
    xl, xh = x_bounds(N2)
    D10 = 10**dd
    u = Fr(int(floor(D10 * mpf(xh.denominator) / xh.numerator)), D10)
    u2 = Fr(int(ceil(D10 * mpf(xl.denominator) / xl.numerator)), D10)
    lo = taylor(-xh, 8) - rem(xh, 8)
    hi = taylor(-xl, 8) + rem(xl, 8)
    q = Fr(int(floor(mpf(lo.numerator) / lo.denominator * D10)), D10)
    q2 = Fr(int(ceil(mpf(hi.numerator) / hi.denominator * D10)), D10)
    check_enclosures(N2, u, u2, q, q2)
    return u, u2, q, q2


def chordLow(u, u2, q, q2, k):
    return q**(2**k) * (k * u + u**2 / 2**k) - q2**(2**(k + 1)) * ((k + 1) * u2 + u2**2 / 2**k)


def ell_of(u, u2, q, q2):
    cs = sum(chordLow(u, u2, q, q2, k) for k in range(5))
    assert cs >= 0
    return L2_LO * cs


def Ak(k):
    return k * L2_HI - 1 + Fr(1, 2**k)


def Uk(u2, q2, m, k):
    return q2**m * (Ak(k) * u2 / m + u2**2 / (Fr(2)**k * m * m))


def lhs_of(v, M, u2, q2, ks):
    tail = u2**2 * q2**(M + 1) / (1 - q2)
    neg = sum(min(Fr(v[m]), 0) * Uk(u2, q2, m, ks[m]) for m in range(2, M + 1) if v[m] < 0)
    return tail - neg


def certificate(level, D, dd=6, Mmax=600):
    assert D < 0 and gcd(level, -D) == 1 and int(pari.isfundamental(D)) == 1
    assert kron(D, level) == 1 and kron(D, -1) == -1   # chi_D(-N) = -1: root number -1
    N2 = level * D * D
    u, u2, q, q2 = propose(N2, dd)
    ell = ell_of(u, u2, q, q2)
    v = coeffs(level, D, Mmax)
    for M in range(10, Mmax + 1, 5):
        ks = [min(range(3), key=lambda k: Uk(u2, q2, m, k)) if m >= 2 else 0 for m in range(M + 1)]
        lhs = lhs_of(v, M, u2, q2, ks)
        if lhs < ell:
            return dict(N2=N2, u=u, u2=u2, q=q, q2=q2, M=M, ell=ell, lhs=lhs, v=v[:M + 1], ks=ks)
    raise AssertionError(f"no certificate with M <= {Mmax} at ({level}, {D})")


# Constants of TwistFamily.Deriv17.cert17 and Deriv19.cert19 (M = 25), with their tangent points.
CORPUS = {
    (17, -8): dict(u=Fr(524969, 100000), u2=Fr(524971, 100000), q=Fr(826555, 10**6),
                   q2=Fr(826558, 10**6), M=25, tangents={7: 1, 9: 1, 19: 0, 23: 0, 25: 0},
                   v=[0, 1, 0, 0, 0, 2, 0, -4, 0, -3, 0, 0, 0, 2, 0, 0, 0, 1, 0, -4, 0, 0, 0, -4,
                      0, -1]),
    (19, -8): dict(u=Fr(554991, 100000), u2=Fr(554993, 100000), q=Fr(835116, 10**6),
                   q2=Fr(835119, 10**6), M=25, tangents={3: 2, 5: 1, 17: 0, 21: 0},
                   v=[0, 1, 0, -2, 0, -3, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 0, -3, 0, 1, 0, -2, 0, 0,
                      0, 4]),
}
# The corpus's A_k: A2 = 193148/10^6 (k = 1), A4 = 636295/10^6 (k = 2), A1 = 0 (k = 0).
CORPUS_A = {0: Fr(0), 1: Fr(193148, 10**6), 2: Fr(636295, 10**6)}


def check_corpus(level, D):
    C = CORPUS[(level, D)]
    N2 = level * D * D
    check_enclosures(N2, C['u'], C['u2'], C['q'], C['q2'])
    v = coeffs(level, D, C['M'])
    # The corpus tables are those of the minimal twists M17, M19; they agree with (D/m) a_m(N a1).
    assert v == C['v'], (v, C['v'])
    # A_k >= k log 2 - 1 + 2^-k through Real.log_two_lt_d9: log 2 < 0.6931471808.
    for k, A in CORPUS_A.items():
        assert A >= k * Fr(6931471808, 10**10) - 1 + Fr(1, 2**k)
    assert {m for m in range(2, C['M'] + 1) if v[m] < 0} == set(C['tangents'])
    u, u2, q, q2, M = C['u'], C['u2'], C['q'], C['q2'], C['M']
    ell = ell_of(u, u2, q, q2)
    neg = sum(Fr(v[m]) * q2**m * (CORPUS_A[k] * u2 / m + u2**2 / (Fr(2)**k * m * m))
              for m, k in C['tangents'].items())
    lhs = u2**2 * q2**(M + 1) / (1 - q2) - neg
    assert lhs < ell
    return float(ell), float(lhs)


def main():
    level, D = int(sys.argv[1]), int(sys.argv[2])
    out = sys.argv[3] if len(sys.argv) > 3 else None
    c = certificate(level, D)
    E = pari.ellinit(CURVES[level])
    Lp = pari.ellL1(pari.elltwist(E, D), 1)
    x = 2 * pi / sqrt(c['N2'])
    assert mpf(c['ell'].numerator) / c['ell'].denominator < e1(x) / x
    print(f"level {level}, D {D}: conductor {c['N2']}, M = {c['M']}, "
          f"ell = {float(c['ell']):.6f}, lhs = {float(c['lhs']):.6f}, L'(1) = {float(Lp):.6f}")
    if (level, D) in CORPUS:
        ell, lhs = check_corpus(level, D)
        print(f"  corpus certificate (M = 25): ell = {ell:.6f}, lhs = {lhs:.6f}: holds")
    if level == 11 and D in (-19, -43):
        here = os.path.dirname(os.path.abspath(__file__))
        target = out or os.path.join(here, '..', '..', '..', 'tau-track', 'TauTrack', 'RankLadder',
                                     'Rung1', f'Twist11m{-D}.lean')
        sys.argv = [os.path.join(here, 'gen_twist11_rung1.py'), str(-D), target]
        runpy.run_path(sys.argv[0], run_name='__main__')
        print(f"  wrote {os.path.basename(target)}")
    elif out is not None:
        raise SystemExit(f"no Lean template for level {level}, D = {D}: the rank side needs a "
                         "Heegner system over Q(sqrt D), which the corpus lacks")


if __name__ == '__main__':
    main()
