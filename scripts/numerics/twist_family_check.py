#!/usr/bin/env python3
"""
Checks for the twists by -8 of 17a1 and 19a1 (tau-track/TauTrack/TwistFamily/, docs/TWIST-FAMILY.md).

M17 : y^2 = x^3 - 44x + 7120          (Lean: HeegnerBridge.Instances.M17)
M19 : y^2 = x^3 - 2x^2 - 36x + 118    (Lean: HeegnerBridge.Instances.M19)

Exact assertions (integers, rationals, finite fields; PARI's exact algorithms):
 1. quadTwist(E, -2) = <0, D b2, 0, 8 D^2 b4, 16 D^3 b6> and the changes of variables
    <1, -2, 0, 0> . quadTwist(17a1, -2) = M17,  <2, 0, 0, 0> . quadTwist(19a1, -2) = M19,
    and over F_p the model identities used in LFunction17/19.lean:
    twist_{0,2}(17a1) = <1, 2, 0, 0> . M17,  twist_{0,2}(19a1) = <1/2, 0, 0, 0> . M19.
 2. Invariants: Delta, c4, c6 of M17, M19, 17a1, 19a1; valuations at 2 and at N.
 3. PARI: M is isomorphic over Q to elltwist(E, -8); conductors 1088 = 2^6 17, 1216 = 2^6 19;
    the models are globally minimal; Kodaira symbols and Tamagawa numbers; root numbers
    w(E) = +1, w(M) = -1; torsion; chi_{-8}(-N) = -1.
 4. a_n(M) = chi_{-8}(n) a_n(E) for every n <= 2000 (ellan), a_p(E) relation at bad primes.
 5. The Heegner hypothesis for K = Q(sqrt -2): N splits in K.
 6. Points: Pm17 = (-3, 85) on M17 of infinite order; G19 = (9, 19) on M19, 2 G19 = (17/4, 19/8),
    3 G19 = (1, 9); #M19(F_3) = 6 and 3 (G19 mod 3) != 0, so G19 is not 2-divisible;
    PARI's ellsaturation confirms the saturation of <Pm17> and <G19>.

Printed, not asserted (floating point): analytic ranks and L'(M, 1), real periods, regulators,
the BSD quotient.
"""
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
pari.allocatemem(512 * 10**6)

CURVE_17A1 = [1, -1, 1, -1, -14]
CURVE_19A1 = [0, 1, 1, -9, -15]
M17 = [0, 0, 0, -44, 7120]
M19 = [0, -2, 0, -36, 118]


def invariants(c):
    a1, a2, a3, a4, a6 = [Fraction(x) for x in c]
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    return dict(b2=b2, b4=b4, b6=b6, c4=c4, c6=c6, delta=delta)


def quad_twist(c, D):
    """HeegnerBridge.BaseOne.quadTwist: <0, D b2, 0, 8 D^2 b4, 16 D^3 b6>."""
    inv = invariants(c)
    return [Fraction(0), D * inv["b2"], Fraction(0), 8 * D * D * inv["b4"], 16 * D ** 3 * inv["b6"]]


def quadratic_twist_of(c, t, n):
    """TauCeti WeierstrassCurve.quadraticTwistOf t n."""
    a1, a2, a3, a4, a6 = [Fraction(x) for x in c]
    d = t * t - 4 * n
    return [t * a1, d * a2 - n * a1 * a1, d * t * a3,
            d * d * a4 - 2 * d * n * a1 * a3, d ** 3 * a6 - d * d * n * a3 * a3]


def variable_change(c, u, r, s, t):
    """Mathlib's C . W for C = <u, r, s, t>."""
    a1, a2, a3, a4, a6 = [Fraction(x) for x in c]
    u, r, s, t = Fraction(u), Fraction(r), Fraction(s), Fraction(t)
    return [(a1 + 2 * s) / u,
            (a2 - s * a1 + 3 * r - s * s) / u ** 2,
            (a3 + r * a1 + 2 * t) / u ** 3,
            (a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t) / u ** 4,
            (a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1) / u ** 6]


def vp(n, p):
    n = abs(int(n))
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def chi8(n):
    return int(pari.kronecker(-8, n))


# ---- elliptic curve arithmetic over Q (affine, Fractions) ----

def on_curve(c, P):
    a1, a2, a3, a4, a6 = [Fraction(x) for x in c]
    x, y = P
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def ec_add(c, P, Q):
    a1, a2, a3, a4, a6 = [Fraction(x) for x in c]
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and y1 + y2 + a1 * x2 + a3 == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return (x3, y3)


def ec_mul(c, n, P):
    R = None
    for _ in range(n):
        R = ec_add(c, R, P)
    return R


# ---- arithmetic over F_p ----

def count_affine(c, p):
    a1, a2, a3, a4, a6 = [x % p for x in c]
    return sum(1 for x in range(p) for y in range(p)
               if (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0)


def add_mod(c, P, Q, p):
    a1, a2, a3, a4, a6 = [x % p for x in c]
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2 + a1 * x2 + a3) % p == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) * pow(2 * y1 + a1 * x1 + a3, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    nu = (y1 - lam * x1) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    y3 = (-(lam + a1) * x3 - nu - a3) % p
    return (x3, y3)


checks = 0


def check(cond, msg):
    global checks
    assert cond, msg
    checks += 1


# 1. Models
qt17 = quad_twist(CURVE_17A1, -2)
qt19 = quad_twist(CURVE_19A1, -2)
check(qt17 == [0, 6, 0, -32, 7040], "quadTwist 17a1")
check(qt19 == [0, -8, 0, -576, 7552], "quadTwist 19a1")
check(variable_change(qt17, 1, -2, 0, 0) == M17, "changeM17_smul")
check(variable_change(qt19, 2, 0, 0, 0) == M19, "changeM19_smul")
check(quadratic_twist_of(CURVE_17A1, 0, 2) == variable_change(M17, 1, 2, 0, 0),
      "quadraticTwistOf_curve17a1_map")
check(quadratic_twist_of(CURVE_19A1, 0, 2) == variable_change(M19, Fraction(1, 2), 0, 0, 0),
      "quadraticTwistOf_curve19a1_map")
for c in (CURVE_17A1, CURVE_19A1):
    check(quad_twist(c, -2) == quadratic_twist_of(c, 0, 2), "quadTwist = quadraticTwistOf 0 (-D)")

# 2. Invariants
i17, i19 = invariants(M17), invariants(M19)
e17, e19 = invariants(CURVE_17A1), invariants(CURVE_19A1)
check(i17["delta"] == -21894529024 == -(2 ** 18) * 17 ** 4, "Delta(M17)")
check(i19["delta"] == -438976 == -(2 ** 6) * 19 ** 3, "Delta(M19)")
check(e17["delta"] == -83521 == -(17 ** 4), "Delta(17a1)")
check(e19["delta"] == -6859 == -(19 ** 3), "Delta(19a1)")
check(i17["c4"] == 2112 and i17["c6"] == -6151680, "c4, c6 of M17")
check(i19["c4"] == 1792 and i19["c6"] == -80704, "c4, c6 of M19")
check((vp(i17["delta"], 2), vp(i17["c4"], 2), vp(i17["c6"], 2)) == (18, 6, 9), "2-adic M17")
check((vp(i19["delta"], 2), vp(i19["c4"], 2)) == (6, 8), "2-adic M19 (additive, 2^12 does not divide Delta)")
check(vp(i17["delta"], 17) == 4 and i17["c4"] % 17 != 0, "M17 multiplicative at 17")
check(vp(i19["delta"], 19) == 3 and i19["c4"] % 19 != 0, "M19 multiplicative at 19")

# 3. PARI
E = {17: pari.ellinit(CURVE_17A1), 19: pari.ellinit(CURVE_19A1)}
M = {17: pari.ellinit(M17), 19: pari.ellinit(M19)}
for N in (17, 19):
    tw = pari.elltwist(E[N], -8)
    check(pari.ellisisom(tw, M[N]) != 0, f"M{N} is the twist of {N}a1 by -8")
    gr = pari.ellglobalred(M[N])
    check(int(gr[0]) == 64 * N, f"conductor of M{N}")
    check(int(gr[1][0]) == 1, f"M{N} is a global minimal model (u = 1 to PARI's reduced model)")
    check(int(pari.ellrootno(E[N])) == 1, f"w({N}a1) = +1")
    check(int(pari.ellrootno(M[N])) == -1, f"w(M{N}) = -1")
    check(chi8(-N) == -1, f"chi_-8(-{N}) = -1")
    check(chi8(N) == 1, f"{N} splits in Q(sqrt -2)")
    check(int(pari.ellak(E[N], N)) == 1, f"a_{N}({N}a1) = 1 (Fricke sign -1)")
lr17_2 = pari.elllocalred(M[17], 2)
lr19_2 = pari.elllocalred(M[19], 2)
lr17_17 = pari.elllocalred(M[17], 17)
lr19_19 = pari.elllocalred(M[19], 19)
check(int(lr17_2[0]) == 6 and int(lr17_2[1]) == -12 and int(lr17_2[3]) == 2, "M17 at 2: f = 6, I8*, c = 2")
check(int(lr19_2[0]) == 6 and int(lr19_2[1]) == 2 and int(lr19_2[3]) == 1, "M19 at 2: f = 6, II, c = 1")
check(int(lr17_17[1]) == 8 and int(lr17_17[3]) == 4, "M17 at 17: I4, c = 4")
check(int(lr19_19[1]) == 7 and int(lr19_19[3]) == 3, "M19 at 19: I3, c = 3")
check(int(pari.elltors(M[17])[0]) == 2, "#M17(Q)_tors = 2")
check(int(pari.elltors(M[19])[0]) == 1, "M19(Q)_tors = 0")

# 4. Coefficients
NMAX = 2000
for N in (17, 19):
    an_E = [int(a) for a in pari.ellan(E[N], NMAX)]
    an_M = [int(a) for a in pari.ellan(M[N], NMAX)]
    check(all(an_M[n - 1] == chi8(n) * an_E[n - 1] for n in range(1, NMAX + 1)),
          f"a_n(M{N}) = chi_-8(n) a_n({N}a1), n <= {NMAX}")
    check(all(an_M[2 ** k - 1] == 0 for k in range(1, 11)), f"a_(2^k)(M{N}) = 0")

# 5. Heegner hypothesis (also checked above): every prime dividing N splits in Q(sqrt -2)
check(int(pari.kronecker(-8, 17)) == 1 and int(pari.kronecker(-8, 19)) == 1, "Heegner hypothesis")

# 6. Points
Pm17 = (Fraction(-3), Fraction(85))
T2 = (Fraction(-20), Fraction(0))
G19 = (Fraction(9), Fraction(19))
check(on_curve(M17, Pm17) and on_curve(M17, T2), "Pm17, T2 on M17")
check(on_curve(M19, G19), "G19 on M19")
check(ec_mul(M19, 2, G19) == (Fraction(17, 4), Fraction(19, 8)), "2 G19 = Pm19")
check(ec_mul(M19, 3, G19) == (Fraction(1), Fraction(9)), "3 G19 = (1, 9)")
check(int(pari.ellorder(M[17], [-3, 85])) == 0, "Pm17 has infinite order")
check(int(pari.ellorder(M[19], [9, 19])) == 0, "G19 has infinite order")
check(count_affine(M19, 3) + 1 == 6, "#M19(F_3) = 6")
G3 = (9 % 3, 19 % 3)
R = None
for _ in range(3):
    R = add_mod(M19, R, G3, 3)
check(R is not None, "3 (G19 mod 3) != 0")
check(count_affine(M17, 3) + 1 == 4, "#M17(F_3) = 4")
sat17 = pari.ellsaturation(M[17], [[-3, 85]], 100)
sat19 = pari.ellsaturation(M[19], [[9, 19]], 100)
check(list(sat17[0]) == [-3, 85], "<Pm17> saturated (PARI, primes < 100)")
check(list(sat19[0]) == [9, 19], "<G19> saturated (PARI, primes < 100)")

print(f"{checks} exact checks")

# ---- printed, not asserted ----
pari.default("realprecision", 38)
GEN = {17: [-3, 85], 19: [9, 19]}
for N in (17, 19):
    ar = pari.ellanalyticrank(M[N])
    bsd = pari.ellbsd(M[N])
    reg = pari.ellheight(M[N], GEN[N])
    print(f"M{N}: analytic rank {ar[0]}, L'(M{N}, 1) = {ar[1]}")
    print(f"    Omega c / T^2 (PARI ellbsd) = {bsd}, regulator = {reg}")
    print(f"    L'(M{N}, 1) / (Omega c R / T^2) = {ar[1] / (bsd * reg)}")
print("ALL CHECKS PASSED")
