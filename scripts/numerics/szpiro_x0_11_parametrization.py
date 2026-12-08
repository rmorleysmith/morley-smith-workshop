"""Witness for tau-track/TauTrack/Szpiro/X0ElevenCurve.lean and X0ElevenParametrization.lean:
Fricke's parametrization of X_0(11) by 11a1, y^2 + y = x^3 - x^2 - 10x - 20, with Manin constant 1.

Exact part (integer q-series, no floats):
  g  = eta(z)^2 eta(11z)^2,  E4 = E4(z),  E2* = E2(z) - 11 E2(11z),
  F4 = -E4/120 - (299/125) g^2 + (121/250) g E2* + (121/12000) E2*^2   (integral, = 1 - 2q - ...),
  G8 = g * D F4 - 2 F4 * D g                                          (D = q d/dq),
  X  = F4/g^2,   2Y + 1 = G8/g^4.
  Checks: F4 and G8 have integer coefficients (the tables F4T, G8T of the Lean file);
  G8^2 = g^2 (4 F4^3 - 4 F4^2 g^2 - 40 F4 g^4 - 79 g^6) to order q^N (Sturm needs q^16);
  Y^2 + Y = X^3 - X^2 - 10X - 20 as Laurent series; D X = g (2Y + 1) (the invariant differential
  dX/(2Y+1) pulls back to 2 pi i f(z) dz); c4 = 496 = 12 * 124/3, c6 = 20008 = 216 * 2501/27.
  At the cusp 0: F4^W = -(121/120) E4(11z) - (299/125) g^2 + (121/250) g E2* + (121/12000) E2*^2
  = 16 q^2 + 57 q^3 + ..., so X(-1/(11z)) = F4^W/g^2 = 16 + 121 q + ...; and F4^W - 16 g^2 starts
  at 121 q^3 (the order-3 input of tendsto_X_fricke).

Numerical part (mpmath/PARI; assertions are inequalities):
  the elliptic logarithm of the cusp 0 is kappa_0 = 2 pi i I_0 = omega_1/5 up to sign; PARI's
  ellztopoint sends omega_1/5 to a point with x = 16 (the rational 5-torsion (16, 60) or (16, -61)),
  and 47/3 = 16 - 1/3 is wp(omega_1/5).
"""
from fractions import Fraction as Fr

import cypari2
import mpmath as mp

N = 120  # series precision (exact checks up to q^N)


def mul(a, b):
    n = min(len(a), len(b))
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(n)]


def inv(a):
    """inverse of a power series with a[0] = +-1 (integral)."""
    assert a[0] in (1, -1)
    n = len(a)
    b = [0] * n
    b[0] = a[0]
    for k in range(1, n):
        b[k] = -a[0] * sum(a[i] * b[k - i] for i in range(1, k + 1))
    return b


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def eta_sq_11(n_max):
    poly = [0] * (n_max + 1)
    poly[1] = 1
    for n in range(1, n_max + 1):
        for e in (n, n, 11 * n, 11 * n):
            if e > n_max:
                continue
            for i in range(n_max, e - 1, -1):
                poly[i] -= poly[i - e]
    return poly


M = N + 8
g = eta_sq_11(M - 1)
assert g[:12] == [0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1]
E4 = [1] + [240 * sigma(3, n) for n in range(1, M)]
E4b = [E4[n // 11] if n % 11 == 0 else 0 for n in range(M)]   # E4(11z)
E2s = [-10] + [-24 * (sigma(1, n) - (11 * sigma(1, n // 11) if n % 11 == 0 else 0))
               for n in range(1, M)]
gg, ge, ee = mul(g, g), mul(g, E2s), mul(E2s, E2s)


def comb(e4, c):
    s = [Fr(c, 120) * e4[i] + Fr(-299, 125) * gg[i] + Fr(121, 250) * ge[i]
         + Fr(121, 12000) * ee[i] for i in range(M)]
    assert all(x.denominator == 1 for x in s)
    return [int(x) for x in s]


F4 = comb(E4, -1)
F4W = comb(E4b, -121)
assert F4[:17] == [1, -2, -2, 1, 7, -3, 21, -26, 1, -55, -67, 240, 8, -118, -46, 133, -73]
assert F4W[:17] == [0, 0, 16, 57, 153, 249, 525, 662, 1171, 1459, 2201, 2662, 4096, 4278, 6146,
                    7189, 9289]
FD = [a - 16 * b for a, b in zip(F4W, gg)]
assert FD[:3] == [0, 0, 0] and FD[3] == 121
print("F4   =", F4[:10], "...")
print("F4^W =", F4W[:10], "...   F4^W - 16 g^2 =", FD[:6], "...")

th = lambda a: [i * a[i] for i in range(len(a))]
G8 = [x - 2 * y for x, y in zip(mul(g, th(F4)), mul(F4, th(g)))]
print("G8   =", G8[:10], "...")

# the weight-16 identity, exactly to q^N
g2 = gg
g4 = mul(g2, g2)
g6 = mul(g4, g2)
g8 = mul(g4, g4)
F2 = mul(F4, F4)
F3 = mul(F2, F4)
lhs = mul(G8, G8)
rhs = [4 * a - 4 * b - 40 * c - 79 * d
       for a, b, c, d in zip(mul(g2, F3), mul(g4, F2), mul(g6, F4), g8)]
assert lhs[:N] == rhs[:N]
print(f"G8^2 = g^2 (4F4^3 - 4F4^2 g^2 - 40 F4 g^4 - 79 g^6): exact to q^{N - 1}")

# Laurent series: g = q h, h(0) = 1
h = g[1:] + [0]
hinv = inv(h)
hinv2 = mul(hinv, hinv)
hinv4 = mul(hinv2, hinv2)
Xs = mul(F4, hinv2)               # X = q^-2 * Xs
Gs = mul(G8[1:] + [0], hinv4)     # G8/g^4 = q^-3 * Gs  (G8 = q * G8[1:] ...)
print("X q^2 =", Xs[:8], "...")
# Y = (G8/g^4 - 1)/2;  check Y^2 + Y = X^3 - X^2 - 10 X - 20 with everything times q^6
K = N - 10
Q6 = mul(Gs, Gs)[:K]                                          # (G8/g^4)^2 * q^6
X3 = mul(mul(Xs, Xs), Xs)[:K]                                 # X^3 * q^6
X2 = ([0, 0] + mul(Xs, Xs))[:K]                               # X^2 * q^6
X1 = ([0, 0, 0, 0] + Xs)[:K]                                  # X * q^6
one6 = [0] * 6 + [1] + [0] * (K - 7)                          # q^6
# (Q^2 - 1)/4 = Y^2 + Y with Q = 2Y + 1
lhs_c = [Fr(a - b, 4) for a, b in zip(Q6, one6)]
rhs_c = [a - b - 10 * c - 20 * d for a, b, c, d in zip(X3, X2, X1, one6)]
assert lhs_c == rhs_c
print(f"Y^2 + Y = X^3 - X^2 - 10X - 20 as Laurent series: exact to q^{K - 7}")

# D X = g (2Y + 1):  D(q^-2 Xs) = q^-2 (D Xs - 2 Xs);  g (G8/g^4) = q^-2 * h * Gs
DX = [i * Xs[i] - 2 * Xs[i] for i in range(K)]
gQ = mul(h, Gs)[:K]
assert DX == gQ
print("D X = g (2Y + 1): dX/(2Y + 1) = 2 pi i f(z) dz, Manin constant 1  [exact]")

# Weierstrass invariants of 11a1: P = X - 1/3, Q = 2Y + 1, Q^2 = 4P^3 - g2 P - g3
a1, a2, a3, a4, a6 = 0, -1, 1, -10, -20
b2, b4, b6 = a1 ** 2 + 4 * a2, 2 * a4 + a1 * a3, a3 ** 2 + 4 * a6
c4, c6 = b2 ** 2 - 24 * b4, -b2 ** 3 + 36 * b2 * b4 - 216 * b6
assert (c4, c6) == (496, 20008)
assert (Fr(c4, 12), Fr(c6, 216)) == (Fr(124, 3), Fr(2501, 27))
print("c4 = 496, c6 = 20008: g2 = 124/3, g3 = 2501/27  [exact]")

# --- numerics: the cusp 0 and the 5-torsion -----------------------------------------------
mp.mp.dps = 50
pari = cypari2.Pari()
pari.set_real_precision(60)
pari('E11 = ellinit([0,-1,1,-10,-20])')
om = pari('E11.omega')
w1 = mp.mpc(str(pari.real(om[0])), str(pari.imag(om[0])))
pt = pari('ellztopoint(E11, E11.omega[1] / 5)')
x5 = mp.mpf(str(pari.real(pt[0])))
y5 = mp.mpf(str(pari.real(pt[1])))
print("point at omega_1/5:", mp.nstr(x5, 30), mp.nstr(y5, 30))
assert abs(x5 - 16) < mp.mpf(10) ** -30
assert min(abs(y5 - 60), abs(y5 + 61)) < mp.mpf(10) ** -30

# X(-1/(11z)) -> 16 at the cusp 0 (q-series of F4^W / g^2 at small q)
for qv in (mp.mpf('1e-3'), mp.mpf('1e-6')):
    num = sum(F4W[n] * qv ** n for n in range(M))
    den = sum(gg[n] * qv ** n for n in range(M))
    print("q =", qv, " X(W z) =", mp.nstr(num / den, 20))
    assert abs(num / den - 16) < 200 * qv

# 2 pi i I_0 = omega_1/5 up to sign: 2 pi i * 5 I_0 is the period of (6 1; 11 2)
a400 = eta_sq_11(400)


def two_pi_i_F(z):
    """2 pi i F(z), F the primitive of f with F(i oo) = 0 (400 terms, tail below 10^-90)."""
    q = mp.exp(2j * mp.pi * z)
    s, qn = mp.mpc(0), mp.mpc(1)
    for n in range(1, 401):
        qn *= q
        if a400[n]:
            s += mp.mpf(a400[n]) / n * qn
    return s


z0 = mp.mpc(-2, 1) / 11
gz0 = (6 * z0 + 1) / (11 * z0 + 2)
v1 = two_pi_i_F(gz0) - two_pi_i_F(z0)
print("2 pi i * 5 I_0 =", mp.nstr(v1, 30), "  PARI omega_1 =", mp.nstr(w1, 30))
assert min(abs(v1 - w1), abs(v1 + w1)) < mp.mpf(10) ** -30
print("cusp 0 -> elliptic logarithm +-omega_1/5 -> x = 16: rational 5-torsion  [witnessed]")
