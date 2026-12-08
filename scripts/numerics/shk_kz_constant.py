"""Round 10 of the D = -4 lift (TauTrack/ShimuraKohnen/TwistCentral.lean): the full constant of
Kohnen-Zagier at D = -4, lambda = 9, with the Petersson norms computed.

Exact integers (asserted): c(3) = 1, c(4) = -2 for the plus form h of phi_{10,1};
tau_18(1..3) = 1, -528, -4284 for f = Delta E_6.

Floats (printed, never asserted):
  * L(f x chi_{-4}, 9) by the series of `L_deltaE6_chiNeg4_nine`:
        L = 2 (pi/2)^9 / 8! * sum_n chi_{-4}(n) tau_18(n) G_8(pi n / 2),
        G_8(y) = int_1^oo t^8 e^{-yt} dt = y^{-9} Gamma(9, y),
    compared with the round-9 value (Mellin split at t = 1.25 as a check).
  * <f, f> = int_{SL2Z \\ H} |f|^2 y^18 dmu, over the standard fundamental domain D.
  * <h, h> in Kohnen-Zagier's normalisation (1/6) int_{Gamma_0(4) \\ H} |h|^2 v^{19/2} dmu. With
    h(tau) = h_0(4 tau) + h_1(4 tau), the substitution w = 4 tau sends Gamma_0(4) to Gamma^0(4),
    whose six cosets T^j (j = 0..3), S, T^2 S sum |h_0 + h_1|^2 to 6 (|h_0|^2 + |h_1|^2) (the
    multiplier of (h_0, h_1) is T = diag(1, -i), S = (1 + i)/2 [[1, 1], [1, -1]] up to a unit), so
        <h, h> = 4^{-19/2} int_D (|h_0|^2 + |h_1|^2) v^{19/2} dmu,
    the integral of the corpus's invariant density (`PlusCuspBound.petNorm`, 1.160, 1.164).
  * Kohnen-Zagier [memory]: c(|D|)^2 / <h, h> = ((lambda - 1)! / pi^lambda) |D|^{lambda - 1/2}
    L(f, D, lambda) / <f, f>; both sides are printed and their ratio.
"""
from collections import defaultdict

import mpmath as mp
import numpy as np

mp.mp.dps = 30

PREC = 60    # Jacobi q-exponents (c(N) for N < 4 PREC)
NTAU = 160   # coefficients of Delta E_6


def mul(a, b, prec):
    c = [0] * (prec + 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j in range(0, min(len(b), prec - i + 1)):
            c[i + j] += x * b[j]
    return c


def euler(prec):
    s = [0] * (prec + 1)
    k = 0
    while True:
        done = True
        for kk in ([k] if k == 0 else [k, -k]):
            e = kk * (3 * kk - 1) // 2
            if e <= prec:
                s[e] += (-1) ** (abs(kk) % 2)
                done = False
        if done and k > 0:
            break
        k += 1
    return s


def power(a, n, prec):
    r = [1] + [0] * prec
    for _ in range(n):
        r = mul(r, a, prec)
    return r


def sigma(n, k):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


# ---- the plus form h of phi_{10,1} (as in shk_kohnen_zagier.py) --------------------------------
P = power(euler(PREC), 18, PREC)
coef = defaultdict(int)
amax = int((8 * PREC) ** 0.5) + 3
for a in range(-amax, amax + 1):
    if a % 2 == 0:
        continue
    for b in range(-amax, amax + 1):
        if b % 2 == 0:
            continue
        e8 = 6 + a * a + b * b
        n0 = e8 // 8
        if n0 > PREC:
            continue
        sign = (-1) ** (((a - 1) // 2 + (b - 1) // 2) % 2)
        r = (a + b) // 2
        for k in range(0, PREC - n0 + 1):
            if P[k]:
                coef[(n0 + k, r)] += sign * P[k]
scale = coef[(1, 1)]
c = {}
for (n, r), v in coef.items():
    N = 4 * n - r * r
    if N <= 0 or abs(r) > 1:
        continue
    assert v % scale == 0
    c[N] = v // scale
assert c[3] == 1 and c[4] == -2 and c[12] == -272 and c[27] == -4284
NMAX = 4 * PREC - 2

# ---- f = Delta E_6 ------------------------------------------------------------------------------
DELTA = [0] + power(euler(NTAU), 24, NTAU - 1)
E6 = [1] + [-504 * sigma(n, 5) for n in range(1, NTAU + 1)]
tau18 = mul(DELTA, E6, NTAU)
assert tau18[1] == 1 and tau18[2] == -528 and tau18[3] == -4284


def chi4(d):
    return {1: 1, 3: -1}.get(d % 4, 0)


# ---- L(f x chi_{-4}, 9) by the Lean series ------------------------------------------------------
def G8(y):
    return y ** -9 * mp.gammainc(9, y)


Lser = 2 * (mp.pi / 2) ** 9 / mp.factorial(8) * mp.fsum(
    chi4(n) * tau18[n] * G8(mp.pi * n / 2) for n in range(1, NTAU + 1))


def Lambda16(s, t):
    tot = mp.mpf(0)
    for n in range(1, NTAU + 1):
        b = chi4(n) * tau18[n]
        if b == 0:
            continue
        x = 2 * mp.pi * n / 4
        tot += b * ((1 / x) ** s * mp.gammainc(s, x * t) + (1 / x) ** (18 - s) *
                    mp.gammainc(18 - s, x / t))
    return tot


Lsplit = Lambda16(9, mp.mpf(5) / 4) / ((4 / (2 * mp.pi)) ** 9 * mp.gamma(9))
print("L(f x chi_-4, 9), Lean series      :", mp.nstr(Lser, 22))
print("L(f x chi_-4, 9), split at t = 1.25:", mp.nstr(Lsplit, 22),
      " rel. diff", mp.nstr(abs(Lser / Lsplit - 1), 3))

# ---- Petersson norms over the fundamental domain ------------------------------------------------
xs, xw = np.polynomial.legendre.leggauss(80)
ys, yw = np.polynomial.legendre.leggauss(240)
YTOP = 14.0


def integrate_D(density):
    """int over D = {|x| <= 1/2, |z| >= 1} of density(x, y) dx dy / y^2, even in x."""
    tot = 0.0
    for xi, wi in zip(xs, xw):
        x = 0.25 * (xi + 1)          # [0, 1/2]
        y0 = np.sqrt(1 - x * x)
        y = y0 + (YTOP - y0) * 0.5 * (ys + 1)
        vals = density(x, y) / y ** 2
        tot += 0.25 * wi * 0.5 * (YTOP - y0) * np.dot(yw, vals)
    return 2 * tot


tau_arr = np.array([float(t) for t in tau18], dtype=float)


def dens_f(x, y):
    z = x + 1j * y
    n = np.arange(1, NTAU + 1)
    q = np.exp(2j * np.pi * np.outer(z, n))
    fz = q @ tau_arr[1:]
    return np.abs(fz) ** 2 * y ** 18


N0 = np.array([N for N in range(1, NMAX + 1) if N % 4 == 0 and c.get(N, 0) != 0])
N3 = np.array([N for N in range(1, NMAX + 1) if N % 4 == 3 and c.get(N, 0) != 0])
c0 = np.array([float(c[N]) for N in N0])
c3 = np.array([float(c[N]) for N in N3])


def dens_h(x, y):
    w = x + 1j * y
    h0 = np.exp(2j * np.pi * np.outer(w, N0 / 4)) @ c0
    h1 = np.exp(2j * np.pi * np.outer(w, N3 / 4)) @ c3
    return (np.abs(h0) ** 2 + np.abs(h1) ** 2) * y ** 9.5


ff = integrate_D(dens_f)
Ih = integrate_D(dens_h)
hh = 4.0 ** -9.5 * Ih
print("<f, f>                 =", repr(ff))
print("int_D (|h0|^2+|h1|^2) v^{19/2} dmu =", repr(Ih))
print("<h, h> (KZ, 4^{-19/2} times that)  =", repr(hh))

# ---- Kohnen-Zagier at D = -4 ---------------------------------------------------------------------
lhs = mp.mpf(c[4]) ** 2 / hh
rhs = mp.factorial(8) / mp.pi ** 9 * mp.mpf(4) ** (mp.mpf(17) / 2) * Lser / ff
print("c(4)^2 / <h,h>                        =", mp.nstr(lhs, 15))
print("(8!/pi^9) 4^{17/2} L(f,-4,9) / <f,f>  =", mp.nstr(rhs, 15))
print("ratio                                 =", mp.nstr(lhs / rhs, 15))
