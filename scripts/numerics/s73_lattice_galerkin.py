"""S73 §10 calibration: Navier-Stokes on T^3 through the lattice Z^3 ([Lean] S73/Lattice*.lean).

Exact (integers and fractions), asserted:
 (1) r3(n) = 12 (H(4n) - 2 H(n)) for 0 <= n <= 300, with H the Hurwitz class number counted from
     reduced forms (weights 1/2, 1/3; H(0) = -1/12). Lean checks n < 32 (LatticeShells);
 (2) r3(8m + 7) = 0 and r3(4n) = r3(n) in the same range (proved in Lean for all n);
 (3) #S_N = sum_{n <= N} r3(n) for the lattice balls, N <= 40 (Lean: card_ball).
Floats, printed, not asserted:
 (4) Theta(1/x) = x^{3/2} Theta(x), and Weyl's law t^{3/2} Theta(t) -> 1 as t -> 0;
 (5) Epstein: Z(s) = sum r3(n) n^{-s} at s = 2 by the theta integral (Riemann's split at t = 1)
     against a direct partial sum; the lattice count #{0 < |k|^2 <= X} against (4 pi / 3) X^{3/2}
     (residue 2 pi of Z at s = 3/2);
 (6) the Mellin transform of the heat-flow moment M_1(tau) = sum_{k != 0} |k|^2 e^{-2 nu |k|^2 tau}
     (computed exactly at every tau from Theta and its inversion) against
     Gamma(w) (2 nu)^{-w} Z(w - 1) at w = 3 (Lean: mellin_heatMoment, any sigma);
 (7) Galerkin flow on the ball S_4 (32 modes), RK4: shell budgets E_n' = T_n - 2 nu n E_n and
     H_n' = T^H_n - 2 nu n H_n by finite differences, sum_n T_n = sum_n T^H_n = 0, and the energy
     moving between shells;
 (8) shell totals do not see the triads: a phase rotation u_k -> e^{i phi_k} u_k (phi_{-k} = -phi_k,
     so the field stays real and divergence free) keeps every E_n and changes the transfers T_n.
Run: ~/Math/.venv/bin/python scripts/numerics/s73_lattice_galerkin.py
"""
import itertools
import math
from fractions import Fraction as F

import mpmath as mp
import numpy as np


# ---------- (1)-(3): exact lattice counts ----------
def hurwitz(D):
    if D == 0:
        return F(-1, 12)
    if D % 4 in (1, 2):
        return F(0)
    tot = F(0)
    a = 1
    while 3 * a * a <= D:
        for b in range(-a + 1, a + 1):
            if (b * b + D) % (4 * a):
                continue
            c = (b * b + D) // (4 * a)
            if c < a or (c == a and b < 0):
                continue
            w = F(1)
            if a == c and b == 0:
                w = F(1, 2)
            elif a == b == c:
                w = F(1, 3)
            tot += w
        a += 1
    return tot


NMAX = 300
R = math.isqrt(NMAX) + 1
r3 = [0] * (NMAX + 1)
for k in itertools.product(range(-R, R + 1), repeat=3):
    n = k[0] ** 2 + k[1] ** 2 + k[2] ** 2
    if n <= NMAX:
        r3[n] += 1
for n in range(NMAX + 1):
    assert r3[n] == 12 * (hurwitz(4 * n) - 2 * hurwitz(n)), n
    if n % 8 == 7:
        assert r3[n] == 0
    if 4 * n <= NMAX:
        assert r3[4 * n] == r3[n]
print(f"(1)-(2) r3(n) = 12(H(4n) - 2H(n)), r3(8m+7) = 0, r3(4n) = r3(n) for n <= {NMAX}  [exact]")
ball_cards = []
for N in range(1, 41):
    card = sum(1 for k in itertools.product(range(-7, 8), repeat=3) if 0 < sum(c * c for c in k) <= N)
    assert card == sum(r3[1:N + 1])
    ball_cards.append(card)
print(f"(3) #S_N = sum r3(n), N <= 40; #S_1..#S_4 = {ball_cards[:4]}  [exact]")

# ---------- (4)-(6): theta, Epstein, Mellin ----------
mp.mp.dps = 30


def theta(t):
    return mp.jtheta(3, 0, mp.exp(-mp.pi * t))


def Theta(t):
    return theta(t) ** 3


for x in (mp.mpf('0.37'), mp.mpf(2)):
    print(f"(4) Theta(1/x) - x^(3/2) Theta(x) at x = {float(x)}: "
          f"{mp.nstr(Theta(1 / x) - x ** 1.5 * Theta(x), 5)}")
for t in (mp.mpf('0.1'), mp.mpf('0.01')):
    print(f"    Weyl: t^(3/2) Theta(t) - 1 at t = {float(t)}: {mp.nstr(t ** 1.5 * Theta(t) - 1, 5)}")


def Lambda(s):
    f = lambda t: Theta(t) - 1
    return (mp.quad(lambda t: f(t) * (t ** (s - 1) + t ** (mp.mpf(3) / 2 - s - 1)), [1, mp.inf])
            - 1 / s - 1 / (mp.mpf(3) / 2 - s))


def Z(s):
    return Lambda(s) * mp.pi ** s / mp.gamma(s)


s = mp.mpf(2)
direct = sum(mp.mpf(r3[n]) / n ** s for n in range(1, NMAX + 1))
tail = 2 * mp.pi * NMAX ** (mp.mpf(3) / 2 - s) / (s - mp.mpf(3) / 2)   # from the residue 2 pi
print(f"(5) Z(2) by theta: {mp.nstr(Z(s), 12)};  partial sum n <= {NMAX} plus the tail "
      f"2 pi X^(-1/2)/(1/2): {mp.nstr(direct + tail, 8)} (lattice-point error in the tail)")
for X in (100, 300):
    cnt = sum(r3[1:X + 1])
    print(f"    #(0 < |k|^2 <= {X}) = {cnt},  (4 pi/3) X^(3/2) = {4 * math.pi / 3 * X ** 1.5:.1f}")

nu, sig, w = mp.mpf('0.5'), 1, mp.mpf(3)


def heat(a):
    """sum_{k in Z^3} e^{-a |k|^2} = Theta(a / pi), by the inversion when a < pi."""
    t = a / mp.pi
    return Theta(t) if t >= 1 else t ** mp.mpf(-1.5) * Theta(1 / t)


def M1(tau):
    """M_1(tau) = sum_{k != 0} |k|^2 e^{-2 nu |k|^2 tau} = -d/da heat(a) at a = 2 nu tau."""
    return -mp.diff(heat, 2 * nu * tau)


lhs = mp.quad(lambda tau: tau ** (w - 1) * M1(tau), [0, 0.1, 1, 10, mp.inf])
rhs = mp.gamma(w) * (2 * nu) ** (-w) * Z(w - sig)
print(f"(6) Mellin of M_1 at w = 3: {mp.nstr(lhs, 12)}  vs  Gamma(3)(2nu)^-3 Z(2) = {mp.nstr(rhs, 12)}")
tau0 = mp.mpf('0.3')
print(f"    M_1(0.3) by theta: {mp.nstr(M1(tau0), 12)}, by shells n <= {NMAX}: "
      f"{mp.nstr(sum(r3[n] * n * mp.exp(-2 * nu * n * tau0) for n in range(1, NMAX + 1)), 12)}")

# ---------- (7)-(8): Galerkin on the ball S_4 ----------
rng = np.random.default_rng(11)
NB = 4
S = [k for k in itertools.product(range(-2, 3), repeat=3) if 0 < sum(c * c for c in k) <= NB]
idx = {k: i for i, k in enumerate(S)}
K = np.array(S, float)
nsq = np.array([sum(c * c for c in k) for k in S])
assert len(S) == ball_cards[NB - 1]


def leray(k, v):
    return v - (k @ v) / (k @ k) * k


def random_field():
    u = np.zeros((len(S), 3), complex)
    for k in S:
        mk = tuple(-c for c in k)
        if idx[mk] < idx[k]:
            continue
        v = leray(np.array(k, float), rng.normal(size=3) + 1j * rng.normal(size=3))
        u[idx[k]], u[idx[mk]] = v, v.conj()
    return u


def nonlin(u):
    B = np.zeros_like(u)
    for k in S:
        ka = np.array(k)
        for p in S:
            q = tuple(ka - np.array(p))
            if q in idx:
                B[idx[k]] += 1j * (u[idx[p]] @ np.array(q, float)) * u[idx[q]]
    return B


def PB(u):
    B = nonlin(u)
    return np.array([leray(K[i], B[i]) for i in range(len(S))])


def field(u, nu):
    return -PB(u) - nu * nsq[:, None] * u


def vort(u):
    return 1j * np.cross(K, u)


def shells(u):
    e = np.sum(np.abs(u) ** 2, 1)
    h = np.real(np.sum(u * np.conj(vort(u)), 1))
    P = PB(u)
    T = -2 * np.real(np.sum(P * np.conj(u), 1))
    TH = -2 * np.real(np.sum(P * np.conj(vort(u)), 1))
    out = {}
    for n in range(1, NB + 1):
        m = nsq == n
        out[n] = (e[m].sum(), h[m].sum(), T[m].sum(), TH[m].sum())
    return out


def rk4(u, dt, steps, nu):
    for _ in range(steps):
        a = field(u, nu)
        b = field(u + dt / 2 * a, nu)
        c = field(u + dt / 2 * b, nu)
        d = field(u + dt * c, nu)
        u = u + dt / 6 * (a + 2 * b + 2 * c + d)
    return u


u0 = random_field()
nuv, dt = 0.05, 1e-5
sh0 = shells(u0)
up, um = rk4(u0, dt, 1, nuv), rk4(u0, -dt, 1, nuv)
shp, shm = shells(up), shells(um)
print(f"(7) S_{NB}: {len(S)} modes; shell budgets at t = 0 (nu = {nuv}), finite differences:")
print(f"{'n':>3} {'r3':>4} {'E_n':>10} {'T_n':>10} {'E_n′ - (T_n - 2nu n E_n)':>26} {'H_n':>10} "
      f"{'T^H_n':>10} {'H_n′ - (T^H_n - 2nu n H_n)':>27}")
for n in range(1, NB + 1):
    E, H, T, TH = sh0[n]
    dE = (shp[n][0] - shm[n][0]) / (2 * dt)
    dH = (shp[n][1] - shm[n][1]) / (2 * dt)
    print(f"{n:>3} {r3[n]:>4} {E:>10.4f} {T:>10.4f} {dE - (T - 2 * nuv * n * E):>26.2e} {H:>10.4f} "
          f"{TH:>10.4f} {dH - (TH - 2 * nuv * n * H):>27.2e}")
print(f"    sum_n T_n = {sum(v[2] for v in sh0.values()):.2e},  "
      f"sum_n T^H_n = {sum(v[3] for v in sh0.values()):.2e}")
u1 = rk4(u0, 0.002, 500, 0.0)
sh1 = shells(u1)
print("    inviscid, t = 0 -> 1: shell energies "
      + ", ".join(f"E_{n}: {sh0[n][0]:.3f} -> {sh1[n][0]:.3f}" for n in range(1, NB + 1)))
print(f"    total E: {sum(v[0] for v in sh0.values()):.10f} -> {sum(v[0] for v in sh1.values()):.10f}; "
      f"total H: {sum(v[1] for v in sh0.values()):.8f} -> {sum(v[1] for v in sh1.values()):.8f}")

phi = np.zeros(len(S))
for k in S:
    mk = tuple(-c for c in k)
    if idx[mk] > idx[k]:
        a = rng.uniform(0, 2 * np.pi)
        phi[idx[k]], phi[idx[mk]] = a, -a
u_rot = u0 * np.exp(1j * phi)[:, None]
shr = shells(u_rot)
print("(8) phase rotation u_k -> e^{i phi_k} u_k: same E_n, different T_n")
for n in range(1, NB + 1):
    print(f"    n = {n}: E_n {sh0[n][0]:.6f} vs {shr[n][0]:.6f};  T_n {sh0[n][2]:+.4f} vs {shr[n][2]:+.4f}")
