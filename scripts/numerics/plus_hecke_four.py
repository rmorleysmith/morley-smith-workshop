#!/usr/bin/env python3
"""Kohnen's operator T(4) on the even-lambda plus space: exact checks of the statements proved in
tau-track/TauTrack/ShimuraKohnen/PlusHeckeFour.lean, ShimuraHeckeFour.lean and
KohnenZagierWeight24All.lean.

  * the coefficient formula c'(N) = c(4N) + (2/N) 2^(lam-1) c(N) + 2^(2 lam-1) c(N/4)
    (N = 0, 1 mod 4) maps h6, h8 to multiples of themselves (eigenvalues -24 and 216, the
    eigenvalues of T_2 on Delta and Delta E4) and preserves the span of E4 h8, E6 h6 at
    weight 25/2, with characteristic polynomial x^2 - 1080 x - 20468736;
  * at weights 29/2 and 33/2 it preserves the span of (E4 h10, E6 h8) and of (E6 h10, E4^2 h8),
    with the characteristic polynomial of T_2 on S_28 and S_32;
  * the S-law of the image, checked in floating point at one point of the upper half-plane for
    the two components of T(4) (E4 h8);
  * the six values of h0, h1 at the points (-1/tau + j)/4, -4/tau, -1/tau + 1/2;
  * the intertwining relation on coefficients: with A(n) = sum_{d e = n} chi_D(d) d^(lam-1) c(D e^2),
    A_c(2m) + [2 | m] 2^(2 lam-1) A_c(m/2) = A_{c'}(m), for D = 1, 5, 8, 12, 13.

Exact rational arithmetic for the coefficient statements; mpmath (40 digits) for the two
analytic checks, which are evidence only.  Run:  ~/Math/.venv/bin/python plus_hecke_four.py
"""
from fractions import Fraction as Fr
from mpmath import mp, mpf, mpc, exp, pi, sqrt

M = 420  # number of q-coefficients of level-one forms; plus forms are stored up to 4M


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
NN = 4 * M


def vec_mul(level_one, vec):
    out = [Fr(0)] * NN
    for n, x in enumerate(level_one):
        if x:
            for N in range(NN - 4 * n):
                if vec[N]:
                    out[N + 4 * n] += x * vec[N]
    return out


theta = [Fr(0)] * NN
r = 0
while r * r < NN:
    theta[r * r] += 1 if r == 0 else 2
    r += 1
dtheta = [Fr(N, 4) * theta[N] for N in range(NN)]
e2theta = vec_mul(E2, theta)
thetap = [24 * dtheta[N] - e2theta[N] for N in range(NN)]
h6 = [(a + b) / 12 for a, b in zip(vec_mul(E6, theta), vec_mul(E4, thetap))]
h8 = [(a + b) / 12 for a, b in zip(vec_mul(mul(E4, E4), theta), vec_mul(E6, thetap))]
gA = vec_mul(E4, h8)
gB = vec_mul(E6, h6)


def hecke_four(c, lam, bound):
    """Kohnen's coefficient formula (heckeFourCoeff)."""
    out = [Fr(0)] * bound
    for N in range(bound):
        if N % 4 == 0:
            out[N] = c[4 * N] + Fr(2 ** (2 * lam), 2) * c[N // 4]
        elif N % 4 == 1:
            out[N] = c[4 * N] + (-1) ** (N // 4) * Fr(2 ** lam, 2) * c[N]
    return out


B = NN // 4
# one-dimensional spaces: eigenvalues of T_2 on Delta and Delta E4
t6 = hecke_four(h6, 6, B)
t8 = hecke_four(h8, 8, B)
assert all(t6[N] == -24 * h6[N] for N in range(B))
assert all(t8[N] == 216 * h8[N] for N in range(B))

# weight 25/2: T(4) preserves the span of gA, gB; a form is determined by c(1), c(4)
tA = hecke_four(gA, 12, B)
tB = hecke_four(gB, 12, B)


def coords(F):  # F = x gA + y gB from c(1), c(4); determinant -144
    c1, c4 = F[1], F[4]
    return ((c4 + 56 * c1) / 144, (88 * c1 - c4) / 144)


TA, TB = coords(tA), coords(tB)
assert all(tA[N] == TA[0] * gA[N] + TA[1] * gB[N] for N in range(B))
assert all(tB[N] == TB[0] * gA[N] + TB[1] * gB[N] for N in range(B))
tr = TA[0] + TB[1]
det = TA[0] * TB[1] - TA[1] * TB[0]
assert (tr, det) == (1080, -20468736)

# weights 29/2 and 33/2: T(4) preserves the span of two explicit forms, and its characteristic
# polynomial is that of T_2 on S_28, S_32 (computed here on the level-one side)
E4sq = mul(E4, E4)
delta = [(x - y) / 1728 for x, y in zip(mul(E4sq, E4), mul(E6, E6))]


def t2_charpoly(k, F1, F2):
    """trace and determinant of T_2 on the span of F1 = q + ..., F2 = q^2 + ... (weight k)."""
    def hecke2(F):
        return [F[2 * n] + (2 ** (k - 1) * F[n // 2] if n % 2 == 0 else 0) for n in range(3)]

    def co(G):  # G = x F1 + y F2 from a_1, a_2
        return (G[1], G[2] - G[1] * F1[2])
    r1, r2 = co(hecke2(F1)), co(hecke2(F2))
    return (r1[0] + r2[1], r1[0] * r2[1] - r1[1] * r2[0])


h10 = vec_mul(E4, h6)
for lam, X, Y, F1, F2 in (
        (14, vec_mul(E4, h10), vec_mul(E6, h8), mul(delta, mul(E4sq, E4sq)), mul(mul(delta, delta), E4)),
        (16, vec_mul(E6, h10), vec_mul(E4, vec_mul(E4, h8)),
         mul(delta, mul(E4sq, mul(E4sq, E4))), mul(mul(delta, delta), E4sq))):
    assert (X[1], X[4], Y[1], Y[4]) == (1, -56, 1, 88)
    dd = X[1] * Y[4] - X[4] * Y[1]
    tX, tY = hecke_four(X, lam, B), hecke_four(Y, lam, B)

    def co2(F):
        return ((F[1] * Y[4] - F[4] * Y[1]) / dd, (X[1] * F[4] - X[4] * F[1]) / dd)
    ra, rb = co2(tX), co2(tY)
    assert all(tX[N] == ra[0] * X[N] + ra[1] * Y[N] for N in range(B))
    assert all(tY[N] == rb[0] * X[N] + rb[1] * Y[N] for N in range(B))
    assert (F1[1], F2[1], F2[2]) == (1, 0, 1)
    assert (ra[0] + rb[1], ra[0] * rb[1] - ra[1] * rb[0]) == t2_charpoly(2 * lam, F1, F2)
assert t2_charpoly(24, mul(delta, mul(E4sq, E4)), mul(delta, delta)) == (tr, det)

# ---- the intertwining relation on coefficients -------------------------------------------


def kron(D, n):
    """Kronecker symbol (D/n) for a fundamental discriminant D > 0 and n >= 1."""
    res = 1
    p = 2
    while n > 1:
        if n % p == 0:
            if p == 2:
                s = 0 if D % 2 == 0 else (1 if D % 8 in (1, 7) else -1)
            else:
                t = pow(D % p, (p - 1) // 2, p)
                s = 0 if D % p == 0 else (1 if t == 1 else -1)
            while n % p == 0:
                res *= s
                n //= p
        p += 1
    return res


def lift(c, lam, D, n):
    return sum(kron(D, d) * d ** (lam - 1) * c[D * (n // d) ** 2]
               for d in range(1, n + 1) if n % d == 0)


for D in (1, 5, 8, 12, 13):
    for (c, lam) in ((h6, 6), (h8, 8), (gA, 12), (gB, 12)):
        cp = hecke_four(c, lam, B)
        m = 1
        while D * (2 * m) ** 2 < NN and D * m * m < B:
            lhs = lift(c, lam, D, 2 * m)
            if m % 2 == 0:
                lhs += 2 ** (2 * lam - 1) * lift(c, lam, D, m // 2)
            assert lhs == lift(cp, lam, D, m), (D, lam, m)
            m += 1

# ---- analytic checks (evidence only) ------------------------------------------------------
mp.dps = 40


def fl(x):
    return mpf(x.numerator) / mpf(x.denominator)


def comp(c, mu, tau, bound):
    """mu-th component: sum over N = mu mod 4 of c(N) e(N tau / 4)."""
    return sum(fl(c[N]) * exp(2j * pi * N * tau / 4) for N in range(mu, bound, 4) if c[N])


tau = mpc("0.17", "1.03")
sig = -1 / tau
lam = 12
J = sqrt(tau) ** (2 * lam + 1)
kap = (1 - 1j) / 2
for c in (gA, gB):
    cp = hecke_four(c, lam, B)
    for mu in (0, 1):
        lhs = comp(cp, mu, sig, B)
        rhs = J * kap * (comp(cp, 0, tau, B) + (1 if mu == 0 else -1) * comp(cp, 1, tau, B))
        assert abs(lhs - rhs) < mpf(10) ** (-20) * max(1, abs(lhs)), (mu, lhs, rhs)

    def h0(t):
        return comp(c, 0, t, NN)

    def h1(t):
        return comp(c, 1, t, NN)

    z8 = exp(-1j * pi / 4)
    checks = [
        (h0(sig / 4), 2 ** (2 * lam) * 2 * J * kap * (h0(4 * tau) + h1(4 * tau))),
        (h0((sig + 1) / 4), J * h0((tau + 3) / 4)),
        (h0((sig + 2) / 4), 2 ** lam * 2 * J * kap * z8 * h1(tau + mpf(1) / 2)),
        (h0((sig + 3) / 4), -1j * J * h0((tau + 1) / 4)),
        (2 ** (2 * lam) / 2 * (h0(4 * sig) + h1(4 * sig)), J * kap * h0(tau / 4) / 2),
        (2 ** lam / 2 * z8 * h1(sig + mpf(1) / 2), J * kap * h0((tau + 2) / 4) / 2),
    ]
    for i, (a, b) in enumerate(checks):
        assert abs(a - b) < mpf(10) ** (-12) * max(1, abs(a)), (i, a, b)

print("plus_hecke_four: all checks passed")
