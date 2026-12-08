#!/usr/bin/env python3
"""Float calibration of the D = -4 twisted generating theta, Borcherds' route (Lane B, round 4).

Floats are only ever bounded (a residual below a tolerance), never asserted equal.

Forms Q = [a, b, c], Delta = b^2 - 4ac, tau = u + iv, z = x + iy, s in C. For D = -4 (t = 4) the
weight of component mu in {0, 1} is W_mu(Q) = chi(Q) on the forms with b = 2 beta even and
D' = ac - beta^2 = mu (mod 4), where chi(Q) = chi_{-4}(a) for a odd, chi_{-4}(c) for a even and
c odd, and 0 otherwise. The generating twisted theta is

  T_mu(tau, z; s) = sum_Q W_mu(Q) exp(s Q(z,1)/y^2 + pi i (u/4) Delta/2
                                      - pi (v/4) (Delta + 2 Q_z^2)/2),

the generating function in s of the kernel K_mu of shk_theta_lift.py (D = -4): the coefficient of
s^lam/lam! is K_mu with the polynomial Q(z,1)^lam y^(-2 lam).

Checks:
  F. Borcherds' form: Poisson summation in c along the classes c = c0 (mod 4):
       T_mu = y/(2 sqrt v) sum_{(a, d) in Z^2} sum_nu What_mu(a, nu, d)
                 exp(P(a/2, d/2; tau, 2s)) theta_{1,nu}(tau, xi(a/2, d/2; tau, 2s)),
     What_mu(a, nu, d) = sum_{c0 mod 4} W_mu(a, 2nu, c0) e(c0 d/4), with P, xi as in
     KernelPoisson.lean (pExp, xiB) at the half-integral point (a/2, d/2) and 2s.
  G. The finite identity behind the S-law, for all residues a, d mod 4, nu' and mu:
       sum_nu What_mu(-d, nu, a) M[nu, nu'] = i (What_0(a, nu', d) + (-1)^mu What_1(a, nu', d)),
     M = [[1, 1], [1, -1]].
  H. The S-law it gives: T_mu(-1/tau, z; s/tau) = |tau| sqrt(tau) (1 + i)/2 (T_0 +- T_1)(tau, z; s),
     and the T-law T_mu(tau + 1) = e(-mu/4) T_mu(tau), by direct summation.

Run: ~/Math/.venv/bin/python scripts/numerics/shk_twist_poisson.py
Result (8 Dec 2026): F, G, H all pass (relative residuals <= 3.2e-14; the sign e(-c0 d/4) in F
fails, as it should). Formalised in tau-track/TauTrack/ShimuraKohnen/TwistPoisson.lean.
"""
import numpy as np

rng = np.random.default_rng(20261208)


def ok(flag, msg):
    print(("ok   " if flag else "FAIL ") + msg)
    assert flag, msg


def chi4(n):
    return {1: 1, 3: -1}.get(n % 4, 0)


def weight(mu, a, b, c):
    if b % 2 != 0:
        return 0
    beta = b // 2
    if (a * c - beta * beta) % 4 != mu:
        return 0
    if a % 2 == 1:
        return chi4(a)
    if c % 2 == 1:
        return chi4(c)
    return 0


def What(mu, a, nu, d, sign=1):
    return sum(weight(mu, a, 2 * nu, c0) * np.exp(2j * np.pi * sign * c0 * d / 4)
               for c0 in range(4))


def T_direct(mu, tau, z, s, B=40):
    u, v = tau.real, tau.imag
    x, y = z.real, z.imag
    r = np.arange(-B, B + 1)
    a, b, c = np.meshgrid(r, r, r, indexing="ij")
    a, b, c = a.ravel(), b.ravel(), c.ravel()
    W = np.array([weight(mu, *q) for q in zip(a.tolist(), b.tolist(), c.tolist())], float)
    sel = W != 0
    a, b, c, W = a[sel], b[sel], c[sel], W[sel]
    Dl = b * b - 4 * a * c
    Qz = (a * (x * x + y * y) + b * x + c) / y
    Qh = a * z * z + b * z + c
    E = s * Qh / y ** 2 + 1j * np.pi * (u / 4) * Dl / 2 - np.pi * (v / 4) * (Dl + 2 * Qz ** 2) / 2
    return (W * np.exp(E)).sum()


def pE(A, D, tau, z, s):
    u, v = tau.real, tau.imag
    x, y = z.real, z.imag
    return (-(np.pi * y ** 2 * ((A * u + D) ** 2 + A ** 2 * v ** 2) / v)
            + 2j * np.pi * A * x ** 2 * (A * tau + D) - 1j * s * (A * tau + D) / v
            + 2j * s * A * (x + 1j * y) / y + s ** 2 / (4 * np.pi * v * y ** 2))


def xi(A, D, tau, z, s):
    return z.real * (A * tau + D) + s / (2 * np.pi * z.imag)


def thetaMu(nu, tau, w, R=30):
    r = np.arange(-2 * R + nu, 2 * R + 1, 2)
    return np.exp(2j * np.pi * (tau * r * r / 4 + r * w)).sum()


def T_borcherds(mu, tau, z, s, B=30, sign=1):
    tot = 0
    Wt = {(a, nu, d): What(mu, a, nu, d, sign) for a in range(4) for nu in range(2)
          for d in range(4)}
    for a in range(-B, B + 1):
        for d in range(-B, B + 1):
            P = pE(a / 2, d / 2, tau, z, 2 * s)
            w = xi(a / 2, d / 2, tau, z, 2 * s)
            for nu in range(2):
                c = Wt[(a % 4, nu, d % 4)]
                if c != 0:
                    tot += c * np.exp(P) * thetaMu(nu, tau, w)
    return z.imag / (2 * np.sqrt(tau.imag)) * tot


taus = [0.21 + 1.13j, -0.37 + 0.91j]
zs = [0.13 + 0.87j, -0.29 + 1.21j]
ss = [0.31 - 0.17j, -0.22 + 0.4j]

# F
for sign in (1, -1):
    worst = 0.0
    for tau, z, s in zip(taus, zs, ss):
        for mu in (0, 1):
            Td = T_direct(mu, tau, z, s)
            Tb = T_borcherds(mu, tau, z, s, sign=sign)
            worst = max(worst, abs(Td - Tb) / abs(Td))
    print(f"     F sign {sign:+d}: rel. residual {worst:.2e}")
    if sign == 1:
        ok(worst < 1e-10, f"F  Borcherds' form of T_mu with e(+c0 d/4), rel. residual {worst:.1e}")

# G
M = np.array([[1, 1], [1, -1]])
worst = 0.0
for mu in (0, 1):
    for a in range(4):
        for d in range(4):
            for nup in range(2):
                lhs = sum(What(mu, (-d) % 4, nu, a) * M[nu, nup] for nu in range(2))
                rhs = 1j * (What(0, a, nup, d) + (-1) ** mu * What(1, a, nup, d))
                worst = max(worst, abs(lhs - rhs))
ok(worst < 1e-12, f"G  finite identity for the S-law (64 cases), max residual {worst:.1e}")

# H
worst, worstT = 0.0, 0.0
for tau, z, s in zip(taus, zs, ss):
    T0, T1 = T_direct(0, tau, z, s), T_direct(1, tau, z, s)
    pre = abs(tau) * np.sqrt(tau) * (1 + 1j) / 2
    S0 = T_direct(0, -1 / tau, z, s / tau, B=60)
    S1 = T_direct(1, -1 / tau, z, s / tau, B=60)
    worst = max(worst, abs(S0 - pre * (T0 + T1)) / abs(S0), abs(S1 - pre * (T0 - T1)) / abs(S1))
    for mu, Tm in ((0, T0), (1, T1)):
        worstT = max(worstT, abs(T_direct(mu, tau + 1, z, s) - np.exp(-2j * np.pi * mu / 4) * Tm)
                     / abs(Tm))
ok(worst < 1e-8, f"H  S-law T_mu(-1/tau; s/tau) = |tau| sqrt(tau) (1+i)/2 (T_0 +- T_1), "
   f"rel. residual {worst:.1e}")
ok(worstT < 1e-10, f"H  T-law T_mu(tau+1) = e(-mu/4) T_mu(tau), rel. residual {worstT:.1e}")
print("all checks passed")
