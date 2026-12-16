"""The exact inputs of BSD for Cremona's 11a2 (`TauTrack/Linkups/{Velu,Curve,Selmer,BSD}11a2.lean`).

Labels (Cremona): E1 = 11a1 = X_0(11): y^2 + y = x^3 - x^2 - 10x - 20 (TauCeti's `curve11a2`);
E2 = 11a2: y^2 + y = x^3 - x^2 - 7820x - 263580 (TauCeti's `curve11a1`, LMFDB 11.a1).

Asserts:
A. Velu's 5-isogeny phi : E1 -> E2 with kernel <(5, 5)> (`Velu11a2.lean`): the Velu sums
   x + sum_{Q != O} (x(R + Q) - x(Q)) and the same for y equal X = NX/D^2, Y = NY/D^3 modulo the
   equation of E1, with D = (x - 5)(x - 16); (X, Y) lies on E2, with the degree-12 cofactor of
   `velu11a2_cleared`; and 2Y + 1 = (2y + 1) dX/dx, i.e. phi^* omega2 = omega1.
B. Torsion of E2 (`Curve11a2.lean`): (2y + 1)^2 | -44 forces y in {0, -1}; x^3 - x^2 - 7820x - 263580
   has no root mod 11; u^3 - 4u^2 - 125120u - 16869104 (u = 4x at a 2-torsion point) none mod 3.
C. Tate's algorithm at 11 for E2: the change (u, r, s, t) = (1, 5, 0, 5) gives a3, a4, a6 divisible
   by 11, b2 prime to 11, Delta = -11: type I1, c11 = 1. Delta(E2) = -11, c4(E2) = 375376 coprime.
D. The real place (`BSD11a2.lean`): q = 102446560248907/10^12 has 4q^3 - 4q^2 - 31280q - 1054319 < 0
   and 3q^2 - 2q - 31281 > 0 (exact rationals).
E. The place 5 (`Selmer11a2.lean`): (2z + 2z^4 + 1)^2 - 5 lies in the ideal (z^4 + z^3 + z^2 + z + 1,
   z^5 - 1) with the cofactors used in Lean; 11^j = 1 + 5u with 5 not dividing u for j = 1..4;
   (1 + 5z)^5 = 1 + 25(z + 10z^2 + 50z^3 + 125z^4 + 125z^5).
F. Calibration (mpmath at 50 digits, asserted to 20): Omega(E2) = Omega(E1)/5, Omega = 2 int_e^oo dx / sqrt(Psi2Sq).
"""

from fractions import Fraction
from math import gcd

from mpmath import mp, mpf, polyroots, quad, inf, sqrt
from sympy import Poly, diff, div, expand, fraction, symbols, together, cancel

x, y, z = symbols("x y z")

# ---------------------------------------------------------------- A. Velu
a1, a2, a3, a4, a6 = 0, -1, 1, -10, -20
f1 = x**3 - x**2 - 10 * x - 20
E1 = y**2 + y - f1
kernel = [(5, 5), (5, -6), (16, 60), (16, -61)]


def add(x1, y1, x2, y2):
    lam = (y1 - y2) / (x1 - x2)
    x3 = lam**2 + a1 * lam - a2 - x1 - x2
    y3 = -(lam * (x3 - x1) + y1) - a1 * x3 - a3
    return x3, y3


Xs, Ys = x, y
for x0, y0 in kernel:
    X3, Y3 = add(x, y, x0, y0)
    Xs += X3 - x0
    Ys += Y3 - y0

D = (x - 5) * (x - 16)
NX = x**5 - 42 * x**4 + 2163 * x**3 - 30420 * x**2 + 170498 * x - 324599
NY = (y * x**6 - 63 * y * x**5 + (y - 781) * x**4 + (1977 * y + 10659) * x**3
      + (7626 * y - 58707) * x**2 + (11654 * y + 207427) * x + (6682 * y - 252659))
X, Y = NX / D**2, NY / D**3


def zero_mod_E1(expr):
    num, _ = fraction(together(expr))
    _, r = div(Poly(expand(num), y), Poly(E1, y))
    return r.is_zero


assert zero_mod_E1(Xs - X), "Velu x-sum"
assert zero_mod_E1(Ys - Y), "Velu y-sum"

cleared = expand(NY**2 + NY * D**3 - (NX**3 - NX**2 * D**2 - 7820 * NX * D**4 - 263580 * D**6))
cof, rem = div(Poly(cleared, y), Poly(E1, y))
assert rem.is_zero
assert cof.as_expr() == expand(
    x**12 - 126 * x**11 + 3971 * x**10 + 3828 * x**9 - 233849 * x**8 - 933614 * x**7
    + 2468741 * x**6 + 29334580 * x**5 + 104249156 * x**4 + 204167436 * x**3
    + 237729580 * x**2 + 155744056 * x + 44649124), "cofactor of velu11a2_cleared"
assert cancel(2 * Y + 1 - (2 * y + 1) * diff(X, x)) == 0, "phi^* omega2 = omega1"
print("A. Velu formulas, E2 equation and phi^* omega2 = omega1: ok")

# ---------------------------------------------------------------- B. torsion
ys = [t for t in range(-10, 10) if (2 * t + 1) ** 2 <= 44 and 44 % (2 * t + 1) ** 2 == 0]
assert ys == [-1, 0]
assert all((t**3 - t**2 - 7820 * t - 263580) % 11 != 0 for t in range(11))
assert all((u**3 - 4 * u**2 - 125120 * u - 16869104) % 3 != 0 for u in range(3))
# u = 4x, y = -1/2: 64 (x^3 - x^2 - 7820x - 263580 + 1/4) = u^3 - 4u^2 - 125120u - 16869104
f2 = x**3 - x**2 - 7820 * x - 263580
assert expand(64 * (f2 + Fraction(1, 4)).subs(x, z / 4)) == expand(
    z**3 - 4 * z**2 - 125120 * z - 16869104)
print("B. Nagell-Lutz exclusions for E2: ok")

# ---------------------------------------------------------------- C. Tate at 11
A = [0, -1, 1, -7820, -263580]


def invariants(a):
    b2 = a[0] ** 2 + 4 * a[1]
    b4 = 2 * a[3] + a[0] * a[2]
    b6 = a[2] ** 2 + 4 * a[4]
    b8 = a[0] ** 2 * a[4] + 4 * a[1] * a[4] - a[0] * a[2] * a[3] + a[1] * a[2] ** 2 - a[3] ** 2
    c4 = b2**2 - 24 * b4
    disc = -(b2**2) * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, c4, disc


def change(a, r, s, t):  # u = 1
    A1, A2, A3, A4, A6 = a
    return [A1 + 2 * s, A2 - s * A1 + 3 * r - s * s, A3 + r * A1 + 2 * t,
            A4 - s * A3 + 2 * r * A2 - (t + r * s) * A1 + 3 * r * r - 2 * s * t,
            A6 + r * A4 + r * r * A2 + r**3 - t * A3 - t * t - r * t * A1]


_, _, _, _, c4, disc = invariants(A)
assert disc == -11 and c4 == 375376
assert gcd(disc, c4) == 1
Ac = change(A, 5, 0, 5)
assert Ac == [0, 14, 11, -7755, -302610]
b2c, *_rest, discc = invariants(Ac)
assert discc == -11 and Ac[2] % 11 == 0 and Ac[3] % 11 == 0 and Ac[4] % 11 == 0 and b2c % 11 != 0
print("C. Delta = -11, c4 = 375376; I1 at 11 after (1, 5, 0, 5): ok")

# ---------------------------------------------------------------- D. real place
q = Fraction(102446560248907, 10**12)
assert 4 * q**3 - 4 * q**2 - 31280 * q - 1054319 < 0
assert 3 * q**2 - 2 * q - 31281 > 0
print("D. root bound e > q and positive quadratic cofactor: ok")

# ---------------------------------------------------------------- E. place 5
lhs = expand((2 * z + 2 * z**4 + 1) ** 2 - 5)
rhs = expand(4 * (z**4 + z**3 + z**2 + z + 1) + (8 + 4 * z**3) * (z**5 - 1))
assert lhs == rhs, "(2z + 2z^4 + 1)^2 = 5 on primitive fifth roots of unity"
for j, u in [(1, 2), (2, 24), (3, 266), (4, 2928)]:
    assert 11**j == 1 + 5 * u and u % 5 != 0
assert expand((1 + 5 * z) ** 5) == expand(1 + 25 * (z + 10 * z**2 + 50 * z**3 + 125 * z**4 + 125 * z**5))
print("E. mu_5(Q_5) = 1 identity; 11^j - 1 = 5u, 5 does not divide u; (1 + 5z)^5: ok")

# ---------------------------------------------------------------- F. periods (calibration)
mp.dps = 50


def omega(coeffs):
    b2, b4, b6, *_ = invariants(coeffs)
    psi = [4, b2, 2 * b4, b6]
    roots = polyroots(psi, maxsteps=200, extraprec=200)
    e = max(r.real for r in roots if abs(r.imag) < mpf(10) ** -30)
    g = lambda t: 1 / sqrt(4 * t**3 + b2 * t**2 + 2 * b4 * t + b6)
    # substitute t = e + s^2 to remove the endpoint singularity
    return 2 * quad(lambda s: 2 * s * g(e + s * s), [0, 1, 10, inf])


O1, O2 = omega([0, -1, 1, -10, -20]), omega(A)
assert abs(O1 - 5 * O2) < mpf(10) ** -20, (O1, O2)
print("F. Omega(E1) =", mp.nstr(O1, 20), " Omega(E2) =", mp.nstr(O2, 20), " ratio 5: ok")
