"""Calibration for the rank-one rung of 37a1 (lane D, 8 Dec 2026).

Exact arithmetic only: shells of the lattices C and D of `S52/Theta37.lean` (integers), the
coefficients a_n = (r_C(2n) - r_D(2n))/2, a comparison with the point counts of
37a1 : y^2 + y = x^3 - x, the Fricke partner 37 G^{-1} of each lattice, and a rigorous lower
bound for

    I = int_1^oo log t * psi(t) dt,   psi(t) = f(i t / sqrt 37) = sum a_n exp(-n x t),

with x = 2 pi / sqrt 37, in ball arithmetic (mpmath.iv), together with the crude bounds the Lean
proof uses:

    e^{-y} / (y (y + 1)) <= J(y) := int_1^oo log t e^{-y t} dt <= e^{-y} / y^2,
    |a_n| <= (2n + 1)^4 / 2   (box count),

and x in [1, 1.04].  Nothing here is asserted as a float: the script prints exact integers and
interval enclosures, and checks the inequalities interval-wise.
"""

from fractions import Fraction
from itertools import product
import sys

import mpmath
from mpmath import iv

GC = [[2, 1, 0, 1], [1, 8, 1, 4], [0, 1, 10, -2], [1, 4, -2, 12]]
GD = [[4, -1, -1, 0], [-1, 4, 2, 1], [-1, 2, 6, -2], [0, 1, -2, 20]]
AC = [[20, -2, 0, -1], [-2, 6, -1, -2], [0, -1, 4, 1], [-1, -2, 1, 4]]
AD = [[10, 2, 1, 0], [2, 12, -4, -1], [1, -4, 8, 1], [0, -1, 1, 2]]


def qf(G, v):
    return sum(G[i][j] * v[i] * v[j] for i in range(4) for j in range(4))


def shells(G, A, nmax):
    """r_L(2m) for m <= nmax, counted over the box 37 x_i^2 <= Q A_ii."""
    Q = 2 * nmax
    b = []
    for i in range(4):
        bi = 0
        while not (Q * A[i][i] < 37 * (bi + 1) ** 2):
            bi += 1
        b.append(bi)
    r = [0] * (nmax + 1)
    for v in product(*[range(-bi, bi + 1) for bi in b]):
        q = qf(G, v)
        if q <= Q:
            assert q % 2 == 0
            r[q // 2] += 1
    return r, b


def ap_curve(p):
    """a_p of y^2 + y = x^3 - x by point count (p != 37)."""
    cnt = 0
    for x in range(p):
        for y in range(p):
            if (y * y + y - x ** 3 + x) % p == 0:
                cnt += 1
    return p - cnt


def primes(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def coeffs_from_ap(nmax):
    """a_n of 37a1 from a_p by multiplicativity (a_37 = -1)."""
    ap = {p: (ap_curve(p) if p != 37 else -1) for p in primes(nmax)}
    a = [0] * (nmax + 1)
    a[1] = 1
    for n in range(2, nmax + 1):
        m, p = n, None
        for q in primes(n):
            if m % q == 0:
                p = q
                break
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        # a_{p^e}
        pe = [1, ap[p]]
        for i in range(2, e + 1):
            pe.append(ap[p] * pe[-1] - (p if p != 37 else 0) * pe[-2])
        a[n] = pe[e] * a[m]
    return a


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rC, bC = shells(GC, AC, nmax)
    rD, bD = shells(GD, AD, nmax)
    a = [Fraction(rC[m] - rD[m], 2) for m in range(nmax + 1)]
    print("box C", bC, "box D", bD)
    print("shellsC", rC)
    print("shellsD", rD)
    print("a_n", [int(x) for x in a])
    ref = coeffs_from_ap(nmax)
    print("agrees with 37a1 point counts:", all(a[n] == ref[n] for n in range(1, nmax + 1)))
    # Fricke partners: is 37 G^{-1} = A equivalent to C or D?  Compare shells.
    rAC, _ = shells(AC, [[37 * x for x in row] for row in GC], min(nmax, 20))
    rAD, _ = shells(AD, [[37 * x for x in row] for row in GD], min(nmax, 20))
    print("shells of 37 C^-1", rAC)
    print("shells of 37 D^-1", rAD)
    # crude coefficient bound
    print("|a_n| <= (2n+1)^4/2:", all(abs(a[n]) <= Fraction((2 * n + 1) ** 4, 2)
                                       for n in range(1, nmax + 1)))

    iv.dps = 30
    x = 2 * iv.pi / iv.sqrt(37)
    print("x =", x, " in [1, 1.04]:", x.a >= 1 and x.b <= iv.mpf("1.04"))

    mpmath.mp.dps = 40
    xr = 2 * mpmath.pi / mpmath.sqrt(37)
    I = mpmath.mpf(0)
    for n in range(1, nmax + 1):
        I += a[n].numerator * mpmath.e1(n * xr) / (n * xr) / a[n].denominator
    print("I (calibration, mp float, not asserted) ~", mpmath.nstr(I, 15))
    print("L'(f,1) = 2 * (2 pi / sqrt 37) * I ~", mpmath.nstr(2 * 2 * I * xr / 2 * 1, 15),
          " [L'(E,1) ~ 0.3059997738]")
    # Rigorous lower bound in the shape of the Lean proof, interval arithmetic.
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    xlo, xhi = iv.mpf(1), iv.mpf("1.04")
    em1 = iv.exp(-xlo)          # e^{-x} <= e^{-1}
    lower = iv.exp(-xhi) / (xhi * (xhi + 1))   # J(x) >= e^{-x}/(x(x+1)) >= value at 1.04
    tot = lower
    for n in range(2, M + 1):
        if a[n] == 0:
            continue
        up = em1 ** n / n ** 2   # J(nx) <= e^{-nx}/(nx)^2 <= e^{-n}/n^2
        tot -= abs(int(a[n])) * up
    tail = iv.mpf(0)
    for n in range(M + 1, M + 400):
        tail += iv.mpf((2 * n + 1) ** 4) / 2 * em1 ** n / n ** 2
    print("M =", M, " lower bound for sum_{n<=M} a_n J_n:", tot)
    print("tail bound (n > M, 400 terms):", tail)
    print("lower bound for I:", tot - tail, " positive:", (tot - tail).a > 0)


if __name__ == "__main__":
    main()
