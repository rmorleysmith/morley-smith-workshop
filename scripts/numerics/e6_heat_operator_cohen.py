"""E_{6,1} from the modified heat operator, against Cohen's numbers H(5, N) (S76 §1t, calibration).

The Lean file TauTrack/Braiding/HeatOperator.lean proves that the modified heat operator
L_k = 8 pi i d_tau - d_z^2 + (2 pi^2 (2k - 1)/3) E_2 maps J_{k,1} to J_{k+2,1}, and defines

    E_{6,1} = (3 / (14 pi^2)) L_4 E_{4,1},
    e6(N) = -(6/7) N e4(N) + sum_i cE2(i) e4(N - 4i),   cE2 = 1, -24, -72, -96, ...

on discriminant functions (eSixOne_apply), with e6(0) = 1 and J_{6,1} = C E_{6,1}. Here e4 is
recounted from E8 (e4(4n - r^2) = #{u in E8 : |u|^2 = 2n, <u, alpha> = r}) and e6 is compared with
Eichler-Zagier's E_{6,1} coefficients H(5, N) / zeta(-9) = -132 H(5, N) [memory], exactly.

Run: ~/Math/.venv/bin/python scripts/numerics/e6_heat_operator_cohen.py
"""

import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from e8_root_line_cohen import e8_vectors, is_fundamental, kronecker, mobius, sigma  # noqa: E402

NMAX = 4  # n <= 4, so N = 4n - r^2 <= 16


def bernoulli_poly(r, x):
    if r == 3:
        return x ** 3 - F(3, 2) * x ** 2 + F(1, 2) * x
    if r == 5:
        return x ** 5 - F(5, 2) * x ** 4 + F(5, 3) * x ** 3 - F(1, 6) * x
    raise ValueError(r)


def L_one_minus(r, D):
    """L(1 - r, chi_D) = -B_{r, chi_D} / r."""
    m = abs(D)
    B = F(m) ** (r - 1) * sum(kronecker(D, a) * bernoulli_poly(r, F(a, m)) for a in range(1, m + 1))
    return -B / r


ZETA = {3: F(-1, 252), 5: F(-1, 132)}  # zeta(-5), zeta(-9)


def cohen_H(r, N):
    if N == 0:
        return ZETA[r]
    if N < 0 or N % 4 in (1, 2):
        return F(0)
    for f in range(int(N ** 0.5) + 1, 0, -1):
        if N % (f * f) == 0 and is_fundamental(-N // (f * f)):
            D = -N // (f * f)
            s = sum(mobius(d) * kronecker(D, d) * d ** (r - 1) * sigma(2 * r - 1, f // d)
                    for d in range(1, f + 1) if f % d == 0)
            return L_one_minus(r, D) * s
    raise ValueError(N)


def cE2(i):
    return 1 if i == 0 else -24 * sigma(1, i)


def main():
    U = e8_vectors(2 * NMAX)
    norm4 = (U * U).sum(axis=1)
    alpha = np.array([2, -2, 0, 0, 0, 0, 0, 0])
    ip4 = U @ alpha
    e4 = {}
    for n in range(NMAX + 1):
        sel = norm4 == 8 * n
        vals, cnt = np.unique(ip4[sel] // 4, return_counts=True)
        for r, c in zip(vals, cnt):
            N = 4 * n - int(r) ** 2
            if N in e4:
                assert e4[N] == int(c), "e4 depends only on 4n - r^2"
            e4[N] = int(c)
    Nmax = 4 * NMAX
    for N in range(-4, Nmax + 1):
        e4.setdefault(N, 0)
        assert e4[N] == -252 * cohen_H(3, N), (N, e4[N])

    def e6(N):
        if N < 0:
            return F(0)
        return -F(6, 7) * N * e4[N] + sum(cE2(i) * e4[N - 4 * i] for i in range(N // 4 + 1))

    table = {}
    for N in range(0, Nmax + 1):
        v = e6(N)
        assert v == -132 * cohen_H(5, N), (N, v, -132 * cohen_H(5, N))
        table[N] = v
    assert table[0] == 1 and table[3] == -88 and table[4] == -330
    print(f"E_(6,1) = (3/(14 pi^2)) L_4 E_(4,1): e6(N) = -132 H(5, N) for 0 <= N <= {Nmax};")
    print("c(1,1) = -88, c(1,0) = -330, c(1,2) = c(0,0) = 1.")
    print({N: int(v) for N, v in table.items() if v != 0})


if __name__ == "__main__":
    main()
