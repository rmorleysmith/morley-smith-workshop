#!/usr/bin/env python3
"""Kohnen-Zagier at weight 24 (lambda = 12): exact checks of the structure used in
tau-track/TauTrack/ShimuraKohnen/KohnenZagierWeight24.lean, and a floating-point comparison of the
formula itself (floats are evidence only; nothing here is a Lean input).

Exact (integers and Q(sqrt 144169)):
  * h6 = (E6 theta + E4 theta')/12, h8 = (E4^2 theta + E6 theta')/12 with theta' = 24 D theta - E2 theta
    (vector-valued, components mu = 0, 1; c(N) is the coefficient of q^(N/4));
  * (c(1), c(4)) of E4 h8 and E6 h6 are (1, 88) and (1, -56);
  * T_2 on S_24 has characteristic polynomial x^2 - 1080 x - 20468736, roots 540 +- 12 sqrt(144169);
  * the Kohnen forms g with c(1) = 1, c(4) = a(2) - 2^11 satisfy Kohnen's relation
    c(4D) = (a(2) - chi_D(2) 2^11) c(D) at D = 1, 5, 8, 12, 13, and c(16) = ... at n = 4.
Floating point:
  * |c_g(D)|^2 / |c_g(1)|^2 = D^(23/2) L(f x chi_D, 12) / L(f, 12) for D = 5, 8, 12, 13.

Run:  ~/Math/.venv/bin/python scripts/numerics/kohnen_zagier_weight24.py
"""
from fractions import Fraction as Fr
from math import isqrt
import mpmath as mp

M = 200  # number of q-coefficients of level-one forms


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def mul(a, b, n=M):
    c = [Fr(0)] * n
    for i, x in enumerate(a[:n]):
        if x:
            for j, y in enumerate(b[: n - i]):
                c[i + j] += x * y
    return c


E2 = [Fr(1)] + [Fr(-24 * sigma(1, n)) for n in range(1, M)]
E4 = [Fr(1)] + [Fr(240 * sigma(3, n)) for n in range(1, M)]
E6 = [Fr(1)] + [Fr(-504 * sigma(5, n)) for n in range(1, M)]

# vector-valued theta: component mu has exponents N/4, N = mu mod 4; store by N (length 4M)
NN = 4 * M


def vec_mul(level_one, vec):
    """Multiply a level-one q-series by a series in q^(1/4) indexed by N."""
    out = [Fr(0)] * NN
    for i, x in enumerate(level_one):
        if x:
            for N in range(NN - 4 * i):
                if vec[N]:
                    out[N + 4 * i] += x * vec[N]
    return out


theta = [Fr(0)] * NN
for n in range(-isqrt(NN) - 1, isqrt(NN) + 2):
    if n * n < NN:
        theta[n * n] += 1
dtheta = [Fr(N, 4) * theta[N] for N in range(NN)]            # D = q d/dq
e2theta = vec_mul(E2, theta)
thetap = [24 * dtheta[N] - e2theta[N] for N in range(NN)]    # theta' = 24 D theta - E2 theta

h6 = [(a + b) / 12 for a, b in zip(vec_mul(E6, theta), vec_mul(E4, thetap))]
h8 = [(a + b) / 12 for a, b in zip(vec_mul(mul(E4, E4), theta), vec_mul(E6, thetap))]
assert [h6[N] for N in (0, 1, 4, 5, 8, 9, 12, 13)] == [0, 1, -56, 120, -240, 9, 1440, -1320]
assert [h8[N] for N in (0, 1, 4, 5, 8)] == [0, 1, 88, -336, 3696]
assert all(h6[N] == 0 and h8[N] == 0 for N in range(NN) if N % 4 in (2, 3))

gA = vec_mul(E4, h8)
gB = vec_mul(E6, h6)
assert (gA[1], gA[4], gA[5]) == (1, 88, -96)
assert (gB[1], gB[4], gB[5]) == (1, -56, -384)
assert gA[1] * gB[4] - gA[4] * gB[1] == -144          # the 2 x 2 determinant
# values proved in KohnenZagierWeight24Five.lean
assert (h8[12], h8[16], h8[20]) == (6048, -13760, -115584)
assert (h6[16], h6[20]) == (-704, 960)
assert (gA[16], gB[16]) == (10012480, 10151872)
assert (gA[20], gB[20]) == (36024576, 35752704)

# S_24: basis Delta E4^3, Delta^2
delta = mul(mul(mul(E4, E4), E4), [Fr(1)])
E6sq = mul(E6, E6)
delta = [(a - b) / 1728 for a, b in zip(delta, E6sq)]
F1 = mul(delta, mul(mul(E4, E4), E4))
F2 = mul(delta, delta)
assert (F1[1], F1[2], F2[1], F2[2]) == (1, 696, 0, 1)


def hecke2(F, k=24):
    return [F[2 * n] + (2 ** (k - 1) * F[n // 2] if n % 2 == 0 else 0) for n in range(M // 2)]


def coords(F):  # in the basis F1, F2, read off a_1, a_2
    x = F[1]
    y = F[2] - 696 * x
    assert all(F[n] == x * F1[n] + y * F2[n] for n in range(M // 2))
    return x, y


T = [coords(hecke2(F1)), coords(hecke2(F2))]            # rows: images of F1, F2
tr = T[0][0] + T[1][1]
det = T[0][0] * T[1][1] - T[0][1] * T[1][0]
assert (tr, det) == (1080, -20468736)
assert tr * tr - 4 * det == 4 * 144 * 144169            # roots 540 +- 12 sqrt(144169)

# arithmetic in Q(sqrt d), d = 144169: pairs (x, y) = x + y sqrt d
d = 144169


def qmul(u, v):
    return (u[0] * v[0] + d * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def qadd(u, v):
    return (u[0] + v[0], u[1] + v[1])


def _kron(D, n):
    """Kronecker symbol (D/n), n > 0."""
    import sympy
    return int(sympy.jacobi_symbol(D % n, n)) if n % 2 == 1 else (
        0 if D % 2 == 0 else (1 if D % 8 in (1, 7) else -1) * _kron(D, n // 2))


def fl(x):
    return mp.mpf(x.numerator) / x.denominator


for sign in (1, -1):
    a2 = (Fr(540), Fr(12 * sign))
    rho = qadd(a2, (Fr(-2 ** 11), Fr(0)))               # c(4) of the Kohnen form
    # g = alpha gA + beta gB with c(1) = 1, c(4) = rho
    alpha = ((rho[0] + 56) / 144, rho[1] / 144)
    beta = ((88 - rho[0]) / 144, -rho[1] / 144)
    g = [qadd(qmul(alpha, (gA[N], Fr(0))), qmul(beta, (gB[N], Fr(0)))) for N in range(NN)]
    assert g[1] == (1, 0) and g[4] == rho
    # c(5) = 2a - 4368, c(16) = -968a + 12080128, c(20) = 1888a + 31991808
    assert g[5] == qadd(qmul((Fr(2), Fr(0)), a2), (Fr(-4368), Fr(0)))
    assert g[16] == qadd(qmul((Fr(-968), Fr(0)), a2), (Fr(12080128), Fr(0)))
    assert g[20] == qadd(qmul((Fr(1888), Fr(0)), a2), (Fr(31991808), Fr(0)))
    # the eigenvalue equation a^2 = 1080 a + 20468736
    assert qmul(a2, a2) == qadd(qmul((Fr(1080), Fr(0)), a2), (Fr(20468736), Fr(0)))
    # Kohnen's relation at p = 2 for fundamental D (and the full T(4) relation at n = 4)
    for D in (1, 5, 8, 12, 13, 17, 21, 24, 28, 29):
        chi2 = _kron(D, 2)
        lhs = qadd(g[4 * D], qmul((Fr(chi2 * 2 ** 11), Fr(0)), g[D]))
        assert lhs == qmul(a2, g[D]), (sign, D)
    lhs = qadd(g[16], qmul((Fr(2 ** 23), Fr(0)), g[1]))      # (4/2) = 0: no middle term
    assert lhs == qmul(a2, g[4]), "T(4) at n = 4"

    # floating point: the eigenform and the central values
    mp.mp.dps = 40
    s = mp.sqrt(d)
    lam = 540 + 12 * sign * s
    # f = F1 + x F2 with a_2 = lam
    x = lam - 696
    a = [fl(F1[n]) + x * fl(F2[n]) for n in range(M)]

    def central(D):
        # L(f x chi_D, 12) = 2 sum a_n chi_D(n) n^-12 Gamma(12, 2 pi n / D) / Gamma(12)
        tot = mp.mpf(0)
        for n in range(1, M):
            ch = 1 if D == 1 else _kron(D, n)
            if ch:
                tot += ch * a[n] / mp.mpf(n) ** 12 * mp.gammainc(12, 2 * mp.pi * n / D) / mp.gamma(12)
        return 2 * tot

    L1 = central(1)
    assert L1 > 0
    gf = lambda N: fl(g[N][0]) + fl(g[N][1]) * s
    for D in (5, 8, 12, 13):
        lhs = gf(D) ** 2 / gf(1) ** 2
        rhs = mp.mpf(D) ** (mp.mpf(23) / 2) * central(D) / L1
        assert abs(lhs - rhs) <= mp.mpf(10) ** (-15) * max(1, abs(rhs)), (sign, D, lhs, rhs)

print("kohnen_zagier_weight24: all checks passed")
