"""E_{4,1} as the E8 root line, against Cohen's numbers H(3, N) (S76 §1s, calibration only).

The Lean file TauTrack/Braiding/JacobiFourOne.lean proves that every Jacobi form of weight 4 and
index 1 is c(0,0) times phi_alpha(tau, w) = theta_E8(tau, w*alpha), so the counts

    c(n, r) = #{u in E8 : |u|^2 = 2n, <u, alpha> = r}

are the coefficients of E_{4,1}. Eichler-Zagier (1985, Theorem 2.1) give the coefficients of
E_{4,1} as H(3, 4n - r^2) / zeta(-5) = -252 * H(3, 4n - r^2), with Cohen's H(r, N) [memory].
This script checks that identity exactly (Fractions) for n <= 4, checks that the counts do not
depend on the root, and checks the first Fourier-Jacobi coefficient against the Siegel Eisenstein
coefficient -60480 * H(3, 4n - r^2) = 240 * (-252) * H(3, 4n - r^2) (Witt: Theta^(2)_E8 = E^(2)_4).

Cohen's numbers: H(3, 0) = zeta(-5) = -1/252; for N > 0 with -N = D f^2, D fundamental,
H(3, N) = L(-2, chi_D) * sum_{d | f} mu(d) chi_D(d) d^2 sigma_5(f/d), and
L(-2, chi_D) = -B_{3, chi_D} / 3, B_{3, chi} = |D|^2 sum_{a=1}^{|D|} chi(a) B_3(a/|D|).

Run: ~/Math/.venv/bin/python scripts/numerics/e8_root_line_cohen.py
"""

from fractions import Fraction as F
from itertools import product
from math import gcd

import numpy as np

NMAX = 4


def kronecker(D, n):
    """Kronecker symbol (D / n) for n >= 1."""
    if n == 1:
        return 1
    res = 1
    # factor n
    m = n
    p = 2
    while p * p <= m:
        while m % p == 0:
            res *= legendre_like(D, p)
            m //= p
        p += 1
    if m > 1:
        res *= legendre_like(D, m)
    return res


def legendre_like(D, p):
    if p == 2:
        if D % 2 == 0:
            return 0
        return 1 if D % 8 in (1, 7) else -1
    r = D % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) // 2, p) == 1 else -1


def is_fundamental(D):
    if D % 4 == 1:
        return squarefree(-D if D < 0 else D)
    if D % 4 == 0:
        m = D // 4
        return m % 4 in (2, 3) and squarefree(abs(m))
    return False


def squarefree(n):
    p = 2
    while p * p <= n:
        if n % (p * p) == 0:
            return False
        p += 1
    return True


def mobius(n):
    res, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            res = -res
        p += 1
    return -res if m > 1 else res


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def bernoulli3(x):
    return x ** 3 - F(3, 2) * x ** 2 + F(1, 2) * x


def L_minus2(D):
    m = abs(D)
    B = F(m) ** 2 * sum(kronecker(D, a) * bernoulli3(F(a, m)) for a in range(1, m + 1))
    return -B / 3


def cohen_H3(N):
    if N == 0:
        return F(-1, 252)
    if N % 4 in (1, 2):
        return F(0)
    for f in range(int(N ** 0.5) + 1, 0, -1):
        if N % (f * f) == 0 and is_fundamental(-N // (f * f)):
            D = -N // (f * f)
            s = sum(mobius(d) * kronecker(D, d) * d ** 2 * sigma(5, f // d)
                    for d in range(1, f + 1) if f % d == 0)
            return L_minus2(D) * s
    raise ValueError(N)


def e8_vectors(normmax):
    """All E8 vectors (doubled coordinates) with |u|^2 <= normmax."""
    out = []
    ints = range(-2, 3)
    for v in product(ints, repeat=8):
        if sum(v) % 2 == 0 and sum(x * x for x in v) <= normmax:
            out.append(tuple(2 * x for x in v))
    halves = (-5, -3, -1, 1, 3, 5)
    for v in product(halves, repeat=8):
        if (sum(v) // 2) % 2 == 0 and sum(x * x for x in v) <= 4 * normmax:
            out.append(v)
    return np.array(out, dtype=np.int64)


def main():
    U = e8_vectors(2 * NMAX)
    norm4 = (U * U).sum(axis=1)  # 4 |u|^2
    roots = U[norm4 == 8]
    assert len(roots) == 240
    alpha = np.array([2, -2, 0, 0, 0, 0, 0, 0])
    beta = np.array([1, 1, 1, 1, 1, 1, 1, 1])
    for a in (alpha, beta):
        assert (a * a).sum() == 8 and any((roots == a).all(axis=1))

    def counts(a):
        ip4 = U @ a  # 4 <u, a>
        assert (ip4 % 4 == 0).all()
        table = {}
        for n in range(NMAX + 1):
            sel = norm4 == 8 * n
            vals, cnt = np.unique(ip4[sel] // 4, return_counts=True)
            for r, c in zip(vals, cnt):
                table[(n, int(r))] = int(c)
        return table

    ca, cb = counts(alpha), counts(beta)
    assert ca == cb, "root dependence"
    checked = 0
    for (n, r), c in sorted(ca.items()):
        e = -252 * cohen_H3(4 * n - r * r)
        assert e == c, ((n, r), c, e)
        checked += 1
    # zeros: H(3, N) vanishes for N < 0 by definition here; c(n, r) = 0 off r^2 <= 4n
    for n in range(NMAX + 1):
        for r in range(-2 * n - 2, 2 * n + 3):
            if (n, r) not in ca:
                assert r * r > 4 * n
    # first Fourier-Jacobi coefficient of Theta^(2)_E8: pairs (u, v), |v|^2 = 2, so
    # a((n, r/2; r/2, 1)) = sum over roots v of #{u : |u|^2 = 2n, <u, v> = r} = 240 c(n, r)
    for (n, r), c in ca.items():
        siegel = F(2) / (F(1, 120) * F(-1, 252)) * cohen_H3(4 * n - r * r)
        assert siegel == 240 * c
    print(f"E8 root line = E_(4,1): {checked} coefficients (n <= {NMAX}) equal -252 H(3, 4n - r^2);")
    print("independent of the root; first Fourier-Jacobi coefficient = Siegel E^(2)_4 at m = 1.")
    print({k: v for k, v in sorted(ca.items()) if k[1] >= 0})


if __name__ == "__main__":
    main()
