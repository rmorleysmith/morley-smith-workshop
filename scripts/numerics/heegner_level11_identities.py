"""Witness for tau-track/TauTrack/Heegner/Level11Identities.lean and Level11.lean:
the Heegner point of discriminant -7 on X_0(11) is S48's P_{-7} = (w, 4w - 4), w = (1 - sqrt(-7))/2.

Exact part (integer q-series and polynomial algebra over Q(sqrt(-7)); no floats):
  g = eta(z)^2 eta(11z)^2, E2* = E2(z) - 11 E2(11z), F4, G8, F4^W as in X0ElevenCurve.lean,
  Delta = eta^24.  Checks, to order q^N (Sturm needs q^8 and q^12):
    (F4 - 16 g^2) g E2*  = -34 F4 g^2 - 61 g^4 + 5 G8                              (weight 8)
    2 Delta              = -34 F4^2 g^2 - 485 F4 g^4 + 1823 g^6 - F4 G8 - 105 g^2 G8  (weight 12)
    2 (F4 - 16 g^2)^2 F4^W = 32 F4^2 g^2 + 428 F4 g^4 - 399 g^6 - 121 g^2 G8         (weight 12)
  and tau(1..12) = 1, -24, ..., -370944 from 1728 Delta = E4^3 - E6^2.
  The elimination: with s^2 = -7, nu = s - 2,
    E1 = Y^2 + Y - (X^3 - X^2 - 10X - 20),
    P6 = -17X^2 - 243X + 859 - XY - 105Y - nu^6           (from Delta = nu^6 g^6),
    P5 = (X - 16)^2 [X + c - a e - b e^2 - (nu^4/121)(W + c - a e - b e^2)] reduced by the
         weight-8 and weight-12 identities                (from E4(tau) = nu^4 E4(11 tau)),
  the certificate in Level11.lean writes 2X - 1 + s as a combination of E1, P6, P5, s^2 + 7;
  it is rechecked here, and the Groebner basis of (E1, P6, P5) over Q(sqrt(-7)) is printed.

Numerical part (mpmath; assertions are inequalities): X(tau_Q) and Y(tau_Q) at
tau_Q = (-9 + sqrt(-7))/22 from the q-series, against (1 - i sqrt 7)/2 and -2 - 2 i sqrt 7.
"""
from fractions import Fraction as Fr

import mpmath as mp
import sympy as sp

N = 40


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def mul(a, b):
    c = [0] * N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                c[i + j] += x * b[j]
    return c


def lin(*terms):
    out = [Fr(0)] * N
    for c, a in terms:
        for i in range(N):
            out[i] += Fr(c) * a[i]
    return out


def th(a):
    return [n * a[n] for n in range(N)]


def euler(d, r):
    """prod_{n >= 1} (1 - q^{dn})^r, r > 0."""
    s = [1] + [0] * (N - 1)
    for n in range(1, N):
        if d * n >= N:
            break
        for _ in range(r):
            f = [0] * N
            f[0], f[d * n] = 1, -1
            s = mul(s, f)
    return s


def shift(a, k):
    return [0] * k + a[: N - k]


g = shift(mul(euler(1, 2), euler(11, 2)), 1)
E2 = [1] + [-24 * sigma(1, n) for n in range(1, N)]
eS = [E2[n] - 11 * (E2[n // 11] if n % 11 == 0 else 0) for n in range(N)]
E4 = [1] + [240 * sigma(3, n) for n in range(1, N)]
E4b = [E4[n // 11] if n % 11 == 0 else 0 for n in range(N)]
E6 = [1] + [-504 * sigma(5, n) for n in range(1, N)]
Delta = shift(euler(1, 24), 1)
gg, ge, ee = mul(g, g), mul(g, eS), mul(eS, eS)
c, al, be = Fr(299, 125), Fr(121, 250), Fr(121, 12000)
F4 = lin((Fr(-1, 120), E4), (-c, gg), (al, ge), (be, ee))
F4W = lin((Fr(-121, 120), E4b), (-c, gg), (al, ge), (be, ee))
G8 = lin((1, mul(g, th(F4))), (-2, mul(F4, th(g))))


def same(a, b):
    return all(a[i] == b[i] for i in range(N))


assert same([1728 * x for x in Delta], lin((1, mul(E4, mul(E4, E4))), (-1, mul(E6, E6))))
assert Delta[:13] == [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920,
                      534612, -370944]
assert same(lin((1, mul(F4, ge)), (-16, mul(gg, ge))),
            lin((-34, mul(F4, gg)), (-61, mul(gg, gg)), (5, G8)))
assert same(lin((2, Delta)),
            lin((-34, mul(mul(F4, F4), gg)), (-485, mul(F4, mul(gg, gg))),
                (1823, mul(gg, mul(gg, gg))), (-1, mul(F4, G8)), (-105, mul(gg, G8))))
A = lin((1, mul(F4, F4)), (-32, mul(F4, gg)), (256, mul(gg, gg)))
assert same(lin((2, mul(A, F4W))),
            lin((32, mul(mul(F4, F4), gg)), (428, mul(F4, mul(gg, gg))),
                (-399, mul(gg, mul(gg, gg))), (-121, mul(gg, G8))))
print(f"three identities and tau(1..12): exact to q^{N - 1}")

# --- the elimination over Q(sqrt(-7)) ---
x, y, s = sp.symbols("x y s")
hs = s ** 2 + 7
red = lambda p: sp.expand(sp.rem(sp.expand(p), hs, s))
nu4, nu6 = red((s - 2) ** 4), red((s - 2) ** 6)
assert (nu4, nu6) == (24 * s - 103, 340 * s + 981)
Ep = -34 * x - 56 + 10 * y
Wn = 16 * x ** 2 + 214 * x - 260 - 121 * y
c_, al_, be_ = sp.Rational(299, 125), sp.Rational(121, 250), sp.Rational(121, 12000)
E1 = y ** 2 + y - (x ** 3 - x ** 2 - 10 * x - 20)
P6 = -17 * x ** 2 - 243 * x + 859 - x * y - 105 * y - nu6
P5 = red((x - 16) ** 2 * x + c_ * (x - 16) ** 2 - al_ * (x - 16) * Ep - be_ * Ep ** 2
         - nu4 / 121 * (Wn + c_ * (x - 16) ** 2 - al_ * (x - 16) * Ep - be_ * Ep ** 2))
r7 = sp.sqrt(-7)
G = sp.groebner([e.subs(s, r7) for e in (E1, P6, P5)], y, x, order="lex",
                domain=sp.QQ.algebraic_field(r7))
print("Groebner basis of (E, P6, P5):", G.exprs)
assert len(G.exprs) == 2
assert sp.simplify(G.exprs[0] - (y + 2 + 2 * r7)) == 0
assert sp.simplify(2 * G.exprs[1] - (2 * x - 1 + r7)) == 0

# --- the value at tau_Q, numerically ---
mp.mp.dps = 40
tq = (-9 + mp.sqrt(7) * 1j) / 22


# truncated q-series converge slowly at tau_Q (|q| ~ 0.47): use the eta product and Lambert series
def eta(t):
    return mp.exp(2j * mp.pi * t / 24) * mp.qp(mp.exp(2j * mp.pi * t))


def E2f(t):
    qq = mp.exp(2j * mp.pi * t)
    return 1 - 24 * mp.nsum(lambda n: n * qq ** n / (1 - qq ** n), [1, mp.inf])


def E4f(t):
    qq = mp.exp(2j * mp.pi * t)
    return 1 + 240 * mp.nsum(lambda n: n ** 3 * qq ** n / (1 - qq ** n), [1, mp.inf])


def Df(F, t, h=mp.mpf("1e-12")):
    return (F(t + h) - F(t - h)) / (2 * h) / (2j * mp.pi)


gf = lambda t: eta(t) ** 2 * eta(11 * t) ** 2
ef = lambda t: E2f(t) - 11 * E2f(11 * t)
F4f = lambda t: (-E4f(t) / 120 - mp.mpf(299) / 125 * gf(t) ** 2 + mp.mpf(121) / 250 * gf(t) * ef(t)
                 + mp.mpf(121) / 12000 * ef(t) ** 2)
mp.mp.dps = 30
X = F4f(tq) / gf(tq) ** 2
G8v = gf(tq) * Df(F4f, tq) - 2 * F4f(tq) * Df(gf, tq)
Y = (G8v / gf(tq) ** 4 - 1) / 2
w = (1 - mp.sqrt(7) * 1j) / 2
print("X(tau_Q) =", X, "  w =", w)
print("Y(tau_Q) =", Y, "  4w - 4 =", 4 * w - 4)
assert abs(X - w) < mp.mpf("1e-15") and abs(Y - (4 * w - 4)) < mp.mpf("1e-8")
print("OK")
