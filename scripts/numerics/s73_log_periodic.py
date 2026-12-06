"""S73 §10.5 (L5) calibration: log-periodic poles.

[Lean] S73/LogPeriodic.lean, S73/LatticeDyadic.lean.

Part A, the inviscid dyadic model a_j' = lam^{j-1} a_{j-1}^2 - lam^j a_j a_{j+1}, lam = 2,
a(0) = e_0.
Floats, printed, not asserted:
 (1) the blow-up is discretely self-similar: crossing times t_j of a_j = h lam^{-y j} converge
     geometrically to T with ratio rho = lam^{1-y}; the amplitudes at the end give the same y;
 (2) the profile collapses: U_j(x) = lam^{y j} a_j(T - x / rho^j) is the same function U for all j;
 (3) every moment M_sigma(T - tau) = sum lam^{2 sigma j} a_j^2 is tau^{-alpha} P(log tau), alpha =
     2(sigma - y)/(1 - y), P of period log rho (Lean: shellMoment_dss_div, rpow_alpha). The Fourier
     coefficient c_m of P is the residue Q(w_m) / log rho at the pole
     w_m = alpha - 2 pi i m / log rho
     (Lean: mellin_lower, tendsto_residue; Q = the Mellin transform over one period). Measured from
     the moments, against Mellin(U^2)(w_m) / log rho computed from one shell's history (Poisson
     summation over the shells, Q(w_m) = Mellin(U^2)(w_m); not formalised);
 (4) at t = T, a_j(T) lam^{y j} -> U(0): F1's shell L-series of a(T)^2 has abscissa y and the
     pole line y + pi i k / log lam (F1's cpow_eq_one_iff_poles with 1/3 replaced by y).
Part B, the lattice Z^3.
Exact, asserted:
 (5) r3(4n) = r3(n) for 4n <= N (Lean: r3_four_mul, used in LSeries_r3_dyadic).
Floats, printed, not asserted:
 (6) Z(s) = pi^s Lambda(s) / Gamma(s) by the theta integral: finite on the dyadic line
     s = pi i k / log 2 (so (1 - 4^{-s}) Z(s) = 0 there, Lean: primZ_line); Z(0) = -1 (Z3_zero);
     1/Gamma (mpmath rgamma) is used, as in the Lean Z3, so Z(-m) = 0 for m >= 1;
     (s - 3/2) Z(s) -> 2 pi (tendsto_Z3_residue);
 (7) the heat flow from a dyadic self-similar spectrum
     E(n) = r3(n) n^{-a} (1 + eps cos(theta log n)),
     theta = 2 pi / log 4 (so E(4n) = 4^{-a} E(n)): the moment M_s(tau) = sum n^s E(n) e^{-n tau}
     has the log-periodic term 2 pi eps Re[Gamma(w0 + i theta) tau^{-i theta}] tau^{-w0} from the
     Weyl-shifted pole line w0 = s + 3/2 - a (Lean: tendsto_dssCont_residue), and no term
     tau^{-(s - a)} from the dyadic line (Lean: differentiableAt_dssCont_dyadic): the remainder
     after the predicted terms is the next Gamma-pole term -D(-s-1) tau, not a term tau^{-(s - a)}.
Run: ~/Math/.venv/bin/python scripts/numerics/s73_log_periodic.py
"""
import math

import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

# ---------- Part A: the dyadic model ----------
LAM, NSH = 2.0, 48
LP = LAM ** np.arange(NSH)


def field(t, a):
    d = np.zeros_like(a)
    d[1:] += LP[:-1] * a[:-1] ** 2
    d[:-1] -= LP[:-1] * a[:-1] * a[1:]
    return d


def stop(t, a):
    return a[NSH - 2] - 0.3 * LAM ** (-(NSH - 2) / 3)


stop.terminal = True
a0 = np.zeros(NSH)
a0[0] = 1.0
sol = solve_ivp(field, (0, 3), a0, method='DOP853', rtol=1e-13, atol=1e-40, dense_output=True,
                events=stop)
tend, aend = sol.t[-1], sol.y[:, -1]
y_amp = -np.diff(np.log(aend)) / np.log(LAM)
y0 = float(np.median(y_amp[16:30]))
cross = []
for j in range(6, NSH - 6):
    target = 0.4 * LAM ** (-y0 * j)
    vals = sol.y[j] - target
    i = int(np.argmax(vals > 0))
    cross.append(brentq(lambda t: sol.sol(t)[j] - target, sol.t[i - 1], sol.t[i], xtol=1e-17,
                        rtol=1e-15))
cross = np.array(cross)
d = np.diff(cross)
rhos = d[:-1] / d[1:]
Ts = cross[2:] + d[1:] ** 2 / (d[:-1] - d[1:])
RHO, T = float(np.median(rhos[16:28])), float(np.median(Ts[16:28]))
Y = 1 - math.log(RHO) / math.log(LAM)
LR = math.log(RHO)
print(f"(1) blow-up at T = {T:.15f} (stopped at T - {T - tend:.2e});  rho = {RHO:.10f}, "
      f"y = 1 - log rho / log 2 = {Y:.10f};  y from amplitudes (median j = 22..35) = {y0:.10f}")
print("    rho_j along the cascade: " + ", ".join(f"{r:.8f}" for r in rhos[[0, 4, 8, 12, 16, 20]]))

xs = [1e-3, 1e-1, 1.0, 3.0, 10.0]
print("(2) U_j(x) = lam^{y j} a_j(T - x / rho^j) at x = " + ", ".join(map(str, xs)))
for j in (16, 20, 24, 28):
    U = [LAM ** (Y * j) * sol.sol(T - x / RHO ** j)[j] for x in xs]
    print(f"    j = {j}: " + ", ".join(f"{u:.9f}" for u in U))

J0 = 24
xmin, xmax = RHO ** J0 * (T - tend) * 50, RHO ** J0 * (T - 1.5)
lx = np.linspace(math.log(xmin), math.log(xmax), 40001)
Uv = np.array([LAM ** (Y * J0) * sol.sol(T - math.exp(v) / RHO ** J0)[J0] for v in lx])


def mellin_U2(w):
    """int_0^infty x^{w-1} U(x)^2 dx, in log x, with U = U(xmin) below xmin."""
    return np.trapezoid(np.exp(w * lx) * Uv ** 2, lx) + Uv[0] ** 2 * np.exp(w * lx[0]) / w


print(f"(3) tau^alpha M_sigma(T - tau) over 16 periods (log_rho tau in [-38, -22]); Fourier "
      f"coefficients c_m against Mellin(U^2)(alpha - 2 pi i m / log rho) / log rho:")
us = np.linspace(-38, -22, 3201)
for sig in (0.75, 1.0, 1.5, 2.0):
    al = 2 * (sig - Y) / (1 - Y)
    P = np.array([RHO ** (u * al) * np.sum(LAM ** (2 * sig * np.arange(NSH))
                                           * sol.sol(T - RHO ** u) ** 2) for u in us])
    c = [np.trapezoid(P * np.exp(-2j * np.pi * m * us), us) / 16 for m in (0, 1)]
    r = [mellin_U2(al - 2j * np.pi * m / LR) / LR for m in (0, 1)]
    print(f"    sigma = {sig}: alpha = {al:.6f};  c_0 = {c[0].real:.9f} vs {r[0].real:.9f};  "
          f"c_1 = {c[1]:.5e} vs {r[1]:.5e}")
print(f"    the pole line in w: alpha + 2 pi i m / log rho, spacing {2 * math.pi / LR:.6f}")
print(f"(4) a_j(T) lam^(y j) at the stop, j = 14, 20, 26, 32: "
      + ", ".join(f"{aend[j] * LAM ** (Y * j):.8f}" for j in (14, 20, 26, 32))
      + f";  U(0) = {Uv[0]:.8f}")
print(f"    F1's L-series of a(T)^2: abscissa y = {Y:.8f} (> 1/3), pole line y + pi i k / log 2 "
      f"(spacing {math.pi / math.log(2):.6f})")

# ---------- Part B: the lattice ----------
N = 45000
R = math.isqrt(N) + 1
sq = np.arange(-R, R + 1) ** 2
r2 = np.bincount((sq[:, None] + sq[None, :]).ravel(), minlength=2 * R * R + 2)[:N + 1]
r3 = np.zeros(N + 1, dtype=np.int64)
for c2 in sq:
    if c2 <= N:
        r3[c2:] += r2[:N + 1 - c2]
assert all(r3[4 * n] == r3[n] for n in range(N // 4 + 1))
print(f"(5) r3(4n) = r3(n) for 4n <= {N}  [exact]")

mp.mp.dps = 30


def Theta(t):
    return mp.jtheta(3, 0, mp.exp(-mp.pi * t)) ** 3


def Lam(s):
    half = mp.mpf(1) / 2
    return (mp.quad(lambda t: (Theta(t) - 1) * (t ** (s - 1) + t ** (half - s)), [1, mp.inf])
            - 1 / s - 1 / (mp.mpf(3) / 2 - s))


def Z(s):
    return mp.pi ** s * Lam(s) * mp.rgamma(s)


for k in (1, 2):
    s = 1j * mp.pi * k / mp.log(2)
    print(f"(6) Z(pi i {k}/log 2) = {mp.nstr(Z(s), 10)};  (1 - 4^(-s)) Z(s) = "
          f"{mp.nstr((1 - mp.power(4, -s)) * Z(s), 3)}")
eps = mp.mpf('1e-12')
print(f"    Z(1e-12) = {mp.nstr(Z(eps), 12)};  (s - 3/2) Z(s) at s = 3/2 + 1e-12: "
      f"{mp.nstr(eps * Z(mp.mpf(3) / 2 + eps), 12)} vs 2 pi = {mp.nstr(2 * mp.pi, 12)}")

A, S, EPS = 1.0, 2.0, 0.5
TH = 2 * math.pi / math.log(4)
n = np.arange(1, N + 1, dtype=float)
E = r3[1:] * n ** (-A) * (1 + EPS * np.cos(TH * np.log(n)))
dev = max(abs(E[4 * m - 1] - 4 ** (-A) * E[m - 1]) / abs(E[m - 1]) for m in range(1, 2000)
          if E[m - 1] != 0)
print(f"(7) E(n) = r3(n) n^-{A} (1 + {EPS} cos(theta log n)): max |E(4n) - 4^-a E(n)| / |E(n)| "
      f"= {dev:.1e}")
w0 = S + 1.5 - A
D0 = Z(mp.mpf(A - S)) + EPS * mp.re(Z(mp.mpc(A - S, -TH)))    # D(-sigma), the w = 0 pole
D1 = Z(mp.mpf(A - S - 1)) + EPS * mp.re(Z(mp.mpc(A - S - 1, -TH)))  # the w = -1 pole: -D1 tau
print(f"    pole line w0 + i k theta, w0 = sigma + 3/2 - a = {w0};  D(-sigma) = {mp.nstr(D0, 10)}, "
      f"-D(-sigma-1) = {mp.nstr(-D1, 10)}")
for tau in (0.004, 0.002, 0.001):
    M = math.fsum(n ** S * E * np.exp(-n * tau))
    main = 2 * mp.pi * mp.gamma(w0) * mp.mpf(tau) ** (-w0)
    osc = 2 * mp.pi * EPS * mp.re(mp.gamma(mp.mpc(w0, TH)) * mp.power(tau, mp.mpc(0, -TH))) \
        * mp.mpf(tau) ** (-w0)
    rem = mp.mpf(M) - main - osc - D0
    print(f"    tau = {tau}: M = {M:.6f}; log-periodic term {mp.nstr(osc, 8)}; remainder "
          f"{mp.nstr(rem, 6)} = tau * {mp.nstr(rem / tau, 8)};  remainder * tau^(s - a) = "
          f"{mp.nstr(rem * mp.mpf(tau) ** (S - A), 3)} (a dyadic-line term would keep this O(1))")
