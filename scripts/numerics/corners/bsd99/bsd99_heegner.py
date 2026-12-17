"""The Heegner point of E99 over Q(sqrt -2), its minus part, and the saturation certificate.

Companion to tau-track/TauTrack/Corners/BSD99 (MinusPart99, HeegnerPoint99, TwistedDescent99).
Curves are given by coefficients (no elldata).

Asserted (exact arithmetic only):

  * y_K = (-1/2, 3/2 + 7s/4), s^2 = -2, lies on E99 = [0, 3, -3, 0, -9]; the change of variables
    (u, r, s', t) = (s, -2, 0, 3s) carries E99 to E^(-8) = [0, 0, 0, -12, 38] and sends y_K to
    (-1, 7); conjugation s -> -s sends y_K to -y_K.
  * E^(-8): conductor 6336, root number -1, PARI's ellrank bounds [1, 1] with point (-1, 7);
    #E(F_5) = 5, #E(F_7) = 6.
  * The duplication bounds of MinusPart99.lean: the Bezout cofactors with eps = 42768, the three
    nonnegative-coefficient forms for n = 3 and split point 6, K = 473, and the bound
    Bmax = floor((K (n eps)^9)^(1/27)) = 63; the only x in [-4, 63] with x^3 - 12x + 38 a square
    is x = -1, and the twenty sieve moduli of IntegralPoints.lean certify every other x.
  * Recognition of the analytic Heegner point: the sum of a_n(E99) q^n / n at the Heegner point
    tau = (-116 + sqrt -8)/198 of X_0(99) (form [99, 116, 34]), mapped to E99(C) on the minimal
    model [0, 0, 1, -3, -5], has x-coordinate recognised as 1/2 and y-coordinate as a root of
    8y^2 + 8y + 51 (that is, y = -1/2 +- 7 sqrt(-2)/4); the twisted level-11 sum
    (phi_11(tau + 1/3) - phi_11(tau + 2/3)) / sqrt(-3) is recognised as the same point. The
    recognition (bestappr, algdep) is asserted; the floats themselves are only printed.

Run from the workshop root:
    python -I scripts/numerics/corners/bsd99/bsd99_heegner.py
"""
from fractions import Fraction as Fr
from math import gcd, isqrt

import cypari2
from sympy import Poly, expand, integer_nthroot, symbols

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
pari.set_real_precision(60)

a, b, s, t = symbols('a b s t')

# ---------------------------------------------------------------- the point and the twist map


def reduce_s(expr):
    """Reduce a polynomial in s modulo s^2 + 2."""
    return Poly(expand(expr), s).rem(Poly(s**2 + 2, s)).as_expr()


def weierstrass(c, x, y):
    a1, a2, a3, a4, a6 = c
    return y**2 + a1 * x * y + a3 * y - (x**3 + a2 * x**2 + a4 * x + a6)


E99 = [0, 3, -3, 0, -9]
ET = [0, 0, 0, -12, 38]
xK = Fr(-1, 2)
yK = Fr(3, 2) + Fr(7, 4) * s
assert reduce_s(weierstrass(E99, xK, yK)) == 0
# the change of variables (u, r, s', t) = (s, -2, 0, 3s): (x, y) -> (-2x - 2, -2sy + 3s)
X = reduce_s(-2 * xK - 2)
Y = reduce_s(-2 * s * yK + 3 * s)
assert (X, Y) == (-1, 7)
assert reduce_s(weierstrass(ET, X, Y)) == 0
# the change of variables formulas for C . ET = E99
u, r, sp, tt = s, -2, 0, 3 * s
a1, a2, a3, a4, a6 = ET
new = [
    (a1 + 2 * sp) / u,
    (a2 - sp * a1 + 3 * r - sp**2) / u**2,
    (a3 + r * a1 + 2 * tt) / u**3,
    (a4 - sp * a3 + 2 * r * a2 - (tt + r * sp) * a1 + 3 * r**2 - 2 * sp * tt) / u**4,
    (a6 + r * a4 + r**2 * a2 + r**3 - tt * a3 - tt**2 - r * tt * a1) / u**6,
]
for coeff, target in zip(new, E99):
    num, den = expand(coeff).as_numer_denom()
    assert reduce_s(num - target * den) == 0
# conjugation: (x, y) -> (x, 3 - y) is negation on E99 (a1 = 0, a3 = -3)
assert reduce_s(yK.subs(s, -s) - (3 - yK)) == 0
print("y_K = (-1/2, 3/2 + 7s/4) on E99; psi(y_K) = (-1, 7) on E^(-8); sigma y_K = -y_K")

# ---------------------------------------------------------------- E^(-8)

Et = pari.ellinit(ET)
assert int(pari.ellglobalred(Et)[0]) == 6336
assert int(pari.ellrootno(Et)) == -1
rk = pari.ellrank(Et)
assert int(rk[0]) == 1 and int(rk[1]) == 1
assert int(pari.elltors(Et)[0]) == 1
print("E^(-8): conductor 6336, root number -1, ellrank", rk)
print("canonical height of (-1, 7) (PARI normalisation):", pari.ellheight(Et, [-1, 7]))


def count(c, p):
    a1, a2, a3, a4, a6 = c
    return 1 + sum(1 for x in range(p) for y in range(p)
                   if (y * y + a1 * x * y + a3 * y - x**3 - a2 * x * x - a4 * x - a6) % p == 0)


assert count(ET, 5) == 5 and count(ET, 7) == 6
assert gcd(5 * 5, 7 * 6) == 1

# ---------------------------------------------------------------- duplication bounds

b2, b4, b6, b8 = 0, -24, 152, -144
F = expand(a**4 - b4 * a**2 * b**2 - 2 * b6 * a * b**3 - b8 * b**4)
G = expand(b * (4 * a**3 + b2 * a**2 * b + 2 * b4 * a * b**2 + b6 * b**3))
assert F == a**4 + 24 * a**2 * b**2 - 304 * a * b**3 + 144 * b**4
assert G == 4 * a**3 * b - 48 * a * b**3 + 152 * b**4
eps = 42768
A1 = 42768 * a**3 - 7296 * a**2 * b - 425344 * a * b**2 + 1493248 * b**3
B1 = 1824 * a**3 - 150272 * a**2 * b + 2942720 * a * b**2 - 1414656 * b**3
A2 = 4 * a**2 * b - 64 * b**3
B2 = -a**3 - 20 * a * b**2 + 342 * b**3
assert expand(A1 * F + B1 * G - eps * a**7) == 0
assert expand(A2 * F + B2 * G - eps * b**7) == 0
n0, sp6 = 3, 6
p1 = Poly(expand((n0 * F - a**4 - b**4).subs(a, -s)), s, b)
p2 = Poly(expand(sp6**4 * (n0 * G - a**4 - b**4).subs({a: s, b: (s + t) / sp6})), s, t)
p3 = Poly(expand((n0 * F - a**4 - b**4).subs(a, s + sp6 * b)), s, b)
assert all(c >= 0 for p in (p1, p2, p3) for c in p.coeffs())
assert p1.as_expr() == 431 * b**4 + 912 * b**3 * s + 72 * b**2 * s**2 + 2 * s**4
assert p2.as_expr() == 887 * s**4 + 1820 * s**3 * t + 138 * s**2 * t**2 + 956 * s * t**3 + 455 * t**4
assert p3.as_expr() == 143 * b**4 + 1680 * b**3 * s + 504 * b**2 * s**2 + 48 * b * s**3 + 2 * s**4
K = sum(abs(c) for c in Poly(F, a, b).coeffs())
assert K == 473 and K >= sum(abs(c) for c in Poly(G, a, b).coeffs())
N = K * (n0 * eps)**9
Bmax, _ = integer_nthroot(N, 27)
assert Bmax == 63 and 63**27 <= N < 64**27
print("DupBounds: eps =", eps, " n =", n0, " K =", K, " Bmax =", Bmax)

squares = [x for x in range(-4, Bmax + 1)
           if x**3 - 12 * x + 38 >= 0 and isqrt(x**3 - 12 * x + 38)**2 == x**3 - 12 * x + 38]
assert squares == [-1]
assert all(x**3 - 12 * x + 38 < 0 for x in range(-200, -4))
masks = [(64, 144680414395695635), (63, 288872697407275667), (65, 20863489977805260307),
         (11, 571), (17, 107287), (19, 199411), (23, 340831), (29, 332473075), (31, 303908791),
         (37, 96068509339), (41, 1870503675703), (43, 3678700564051), (47, 4626135339999),
         (53, 5310023542746835), (59, 156326468341437115), (61, 1662926210933060155),
         (67, 61808106872519771731), (71, 20052041432995567487),
         (73, 9059857384996697084767), (79, 89932533647391829339959)]
for q, m in masks:
    assert all((m >> ((r * r) % q)) & 1 for r in range(q))
for x in range(-4, Bmax + 1):
    if x != -1:
        v = x**3 - 12 * x + 38
        assert any(not ((m >> (v % q)) & 1) for q, m in masks)
print("integral points of E^(-8) with |x| <= 63: x = -1 only")

# ---------------------------------------------------------------- the analytic Heegner point

Emin = pari.ellinit([0, 0, 1, -3, -5])
E11 = pari.ellinit([0, -1, 1, -10, -20])
assert int(pari.ellglobalred(Emin)[0]) == 99
assert 116**2 - 4 * 99 * 34 == -8
M = 4000
I, Pi = pari.I(), pari.Pi()
tau = pari('(-116 + sqrt(-8))/198')


def eichler(an, z):
    q = pari.exp(2 * Pi * I * z)
    return sum(an[k - 1] / k * q**k for k in range(1, M + 1))


def recognise(P):
    x, y = P[0], P[1]
    xr = pari.bestappr(pari.real(x), 1000)
    py = pari.algdep(y, 2)
    return xr, py


z99 = eichler(pari.ellan(Emin, M), tau)
P99 = pari.ellztopoint(Emin, z99)
an11 = pari.ellan(E11, M)
ztw = (eichler(an11, tau + pari('1/3')) - eichler(an11, tau + pari('2/3'))) / pari.sqrt(-3)
Ptw = pari.ellztopoint(Emin, ztw)
print("level 99:", P99)
print("twisted level 11:", Ptw)
target = pari('8*x^2 + 8*x + 51')
for P in (P99, Ptw):
    xr, py = recognise(P)
    assert xr == pari('1/2')
    assert py == target or py == -target
print("both recognised as (1/2, -1/2 +- 7 sqrt(-2)/4) on [0, 0, 1, -3, -5],")
print("that is -+y_K on E99 after x -> x - 1, y -> y + 2")
