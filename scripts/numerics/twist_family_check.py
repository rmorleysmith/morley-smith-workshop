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
 7. Minimality of M17 at 2: the congruence check modulo 8 of Minimal17.lean (M17_mod_eight).
 8. The rational certificates of Deriv19.lean / Deriv17.lean, in the same exact arithmetic as Lean:
    a_1..a_25 (ellan), enclosures of sqrt(N'), x = 2 pi/sqrt(N'), 1/x, e^{-x} (Taylor bound with
    remainder, Mathlib's pi and log 2 bounds), the chord lower bound for J(x), the tangent upper
    bounds for J(mx) where a_m < 0, and tail - negative terms < J(x).
 9. ShaTwo19.lean: theta = (4T^2 + 9T - 120)/19 generates the cubic field of discriminant -76,
    (theta + 3)^2 (4 theta + 3) = 19 (theta + 1)^2, the norms, the Hensel root theta_q = 4 mod 19,
    f = (T - 3)(T - 9)^2 mod 19, v_19(ev(4 theta + 3)) = 1.
10. Deriv37.lean: the certificate for L'(f_37, 1) != 0 (a_1 = 1, a_2 = -2, M = 2, e^{-x} as the
    square of e^{-x/2}).
11. The 3-isogeny class of M19 (docs/TWIST-FAMILY.md 4.3): W2 = twist of 19a3 by -8, kernel
    fields Q(sqrt -2) and Q(sqrt 6), no rational 3-torsion in the class, Tamagawa numbers, the
    Cohen-Pazuki form y^2 = X^3 - 2(4X - 19)^2, local squares, class numbers, and the
    non-cube facts at 19 and at 3 used in the plan for Sha(M19)[3].

Printed, not asserted (floating point): analytic ranks and L'(M, 1), real periods, regulators,
the BSD quotient.
"""
import math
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

# 7. Minimality of M17 at 2 (Minimal17.lean): no (r, s, t) with u = 2 makes the model integral.
#    With a1 = a3 = 0: a2' = 3r - s^2, a4' = -44 + 3r^2 - 2st; 4 | a2' and 16 | a4' are impossible,
#    already modulo 8 (M17_mod_eight).
check(all((-44 + 3 * r * r) % 8 != 0
          for r in range(8) for s in range(8) if (3 * r - s * s) % 4 == 0), "M17_mod_eight")

# 8. The certificates of Deriv19.lean / Deriv17.lean (exact rational arithmetic, as in Lean).
#    x = 2 pi / sqrt(N'), N' = 64 N; J(y) = int_1^oo log t e^{-yt} dt; L'(M, 1) = 2x sum a_m J(mx).
PI_LO, PI_HI = Fraction(3141592, 10 ** 6), Fraction(3141593, 10 ** 6)   # Real.pi_gt_d6, pi_lt_d6
LOG2_LO, LOG2_HI = Fraction(6931471803, 10 ** 10), Fraction(6931471808, 10 ** 10)  # log_two_*_d9


def exp_taylor(x, n=8):
    """Real.exp_bound: |exp x - sum_{k<n} x^k/k!| <= |x|^n (n+1)/(n! n)."""
    s = sum(x ** k / math.factorial(k) for k in range(n))
    err = abs(x) ** n * Fraction(n + 1) / (math.factorial(n) * n)
    return s - err, s + err


def chord_low(u, u_, q, q_, k):
    c = 2 ** k
    return q ** c * (k * u + u * u / c) - q_ ** (2 * c) * ((k + 1) * u_ + u_ * u_ / c)


A_TAN = {1: Fraction(0), 2: Fraction(193148, 10 ** 6), 4: Fraction(636295, 10 ** 6)}
check(LOG2_HI - 1 + Fraction(1, 2) <= A_TAN[2] and 2 * LOG2_HI - 1 + Fraction(1, 4) <= A_TAN[4],
      "A2, A4 bound log a - 1 + 1/a")
L2 = Fraction(693147, 10 ** 6)
check(L2 <= LOG2_LO, "l2 <= log 2")

CERT = {
    19: dict(v=[0, 1, 0, -2, 0, -3, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 0, -3, 0, 1, 0, -2, 0, 0, 0, 4],
             sq=(Fraction(3487119, 10 ** 5), Fraction(348712, 10 ** 4)),
             x=(Fraction(1801826, 10 ** 7), Fraction(1801828, 10 ** 7)),
             u=(Fraction(554991, 10 ** 5), Fraction(554993, 10 ** 5)),
             q=(Fraction(835116, 10 ** 6), Fraction(835119, 10 ** 6)),
             tan={3: 4, 5: 2, 17: 1, 21: 1}),
    17: dict(v=[0, 1, 0, 0, 0, 2, 0, -4, 0, -3, 0, 0, 0, 2, 0, 0, 0, 1, 0, -4, 0, 0, 0, -4, 0, -1],
             sq=(Fraction(3298484, 10 ** 5), Fraction(3298485, 10 ** 5)),
             x=(Fraction(1904869, 10 ** 7), Fraction(1904871, 10 ** 7)),
             u=(Fraction(524969, 10 ** 5), Fraction(524971, 10 ** 5)),
             q=(Fraction(826555, 10 ** 6), Fraction(826558, 10 ** 6)),
             tan={7: 2, 9: 2, 19: 1, 23: 1, 25: 1}),
}
K_CERT = 25
for N, d in CERT.items():
    Np = 64 * N
    an_M = [int(a) for a in pari.ellan(M[N], K_CERT)]
    check(d["v"][1:] == an_M, f"v{N} = a_1..a_25(M{N})")
    s_lo, s_hi = d["sq"]
    check(s_lo ** 2 < Np < s_hi ** 2, f"sqrt({Np}) enclosure")
    x_lo, x_hi = d["x"]
    check(x_lo * s_hi < 2 * PI_LO and 2 * PI_HI < x_hi * s_lo, f"x{N} enclosure")
    u, u_ = d["u"]
    check(u * x_hi <= 1 <= u_ * x_lo, f"1/x{N} enclosure")
    q, q_ = d["q"]
    check(q <= exp_taylor(-x_hi)[0] and exp_taylor(-x_lo)[1] <= q_ and q_ < 1, f"e^-x{N} enclosure")
    S = sum(chord_low(u, u_, q, q_, k) for k in range(5))
    check(S >= 0, f"chordLow{N} >= 0")
    ell = L2 * S
    U = {m: q_ ** m * (A_TAN[a] * u_ / m + u_ ** 2 / (a * m * m)) for m, a in d["tan"].items()}
    check(all(m in U for m in range(2, K_CERT + 1) if d["v"][m] < 0), f"every a_m < 0 has a tangent ({N})")
    neg = sum(min(d["v"][m], 0) * U.get(m, 0) for m in range(2, K_CERT + 1))
    tail = u_ ** 2 * q_ ** (K_CERT + 1) / (1 - q_)
    check(tail - neg < ell, f"cert{N}")
    print(f"M{N}: N' = {Np}, J(x) >= {float(ell):.6f}, tail <= {float(tail):.6f}, "
          f"negative terms <= {float(-neg):.6f}")

# 9. ShaTwo19.lean: the 2-Selmer group of M19 through the cubic field of discriminant -76.
#    f = T^3 - 2T^2 - 36T + 118, g = X^3 + 2X^2 + 4X + 2 (Cubic76), theta = (4T^2 + 9T - 120)/19.
Tq = pari("Mod(T, T^3 - 2*T^2 - 36*T + 118)")
th = (4 * Tq ** 2 + 9 * Tq - 120) / 19
check(th ** 3 + 2 * th ** 2 + 4 * th + 2 == 0, "g(theta) = 0 in Q[T]/(f)")
check(-4 * th ** 2 - 5 * th - 8 == Tq, "T = -4 theta^2 - 5 theta - 8")
check(int(pari.poldisc("T^3 - 2*T^2 - 36*T + 118")) == -(2 ** 2) * 19 ** 3, "disc f = -2^2 19^3")
thx = pari("Mod(x, x^3 + 2*x^2 + 4*x + 2)")
check((thx + 3) ** 2 * (4 * thx + 3) == 19 * (thx + 1) ** 2, "(theta + 3)^2 (4 theta + 3) = 19 (theta + 1)^2")
check([int(pari.norm(e)) for e in (thx + 3, 4 * thx + 3, thx + 1, thx)] == [19, 19, 1, -2],
      "N(theta + 3) = N(4 theta + 3) = 19, N(theta + 1) = 1, N(theta) = -2")
check((4 ** 3 + 2 * 16 + 4 * 4 + 2) % 19 == 0 and (3 * 16 + 4 * 4 + 4) % 19 != 0,
      "theta_q = 4 is a simple root of g mod 19 (Hensel)")
tq = next(t for t in range(4, 361, 19) if (t ** 3 + 2 * t * t + 4 * t + 2) % 361 == 0)
check(all((t ** 3 - 2 * t * t - 36 * t + 118 - (t - 3) * (t - 9) ** 2) % 19 == 0 for t in range(19))
      and (3 * 9 - 4 * 3 - 36) % 19 != 0, "f = (T - 3)(T - 9)^2 mod 19, f'(3) a unit")
check((4 * tq + 3) % 19 == 0 and (4 * tq + 3) % 361 != 0 and (tq + 3) % 19 != 0,
      "v_19(ev(4 theta + 3)) = 1 and ev(theta + 3) is a unit (theta_q mod 361)")
check(int(pari.ellrank(M[19])[1]) == 1, "2-Selmer bound of PARI's ellrank: rank <= 1 for M19")

# 10. Deriv37.lean: the certificate for L'(f_37, 1) != 0 (37a1, root number -1, a_1 = 1, a_2 = -2).
E37 = pari.ellinit([0, 0, 1, -1, 0])
check(int(pari.ellrootno(E37)) == -1, "w(37a1) = -1")
check([int(a) for a in pari.ellan(E37, 2)] == [1, -2], "a_1(37a1) = 1, a_2(37a1) = -2")
s_lo, s_hi = Fraction(608276, 10 ** 5), Fraction(608277, 10 ** 5)
check(s_lo ** 2 < 37 < s_hi ** 2, "sqrt 37 enclosure")
x_lo, x_hi = Fraction(10329, 10 ** 4), Fraction(1033, 10 ** 3)
check(x_lo * s_hi < 2 * PI_LO and 2 * PI_HI < x_hi * s_lo, "x37 enclosure")
u, u_ = Fraction(968, 10 ** 3), Fraction(9682, 10 ** 4)
check(u * x_hi <= 1 <= u_ * x_lo, "1/x37 enclosure")
c0, c1 = Fraction(5966, 10 ** 4), Fraction(59664, 10 ** 5)
check(c0 <= exp_taylor(-x_hi / 2)[0] and exp_taylor(-x_lo / 2)[1] <= c1, "e^{-x/2} enclosure")
q, q_ = Fraction(3559, 10 ** 4), Fraction(356, 10 ** 3)
check(q <= c0 ** 2 and c1 ** 2 <= q_, "e^{-x} = (e^{-x/2})^2 enclosure")
S37 = sum(chord_low(u, u_, q, q_, k) for k in range(5))
check(S37 >= 0, "chordLow37 >= 0")
ell37 = L2 * S37
U2 = q_ ** 2 * (u_ ** 2 / 4)
tail37 = u_ ** 2 * q_ ** 3 / (1 - q_)
check(tail37 + 2 * U2 < ell37, "cert37")
print(f"37a1: J(x) >= {float(ell37):.6f}, tail <= {float(tail37):.6f}, 2 J(2x) <= {float(2 * U2):.6f}")

# 11. The 3-isogeny class of M19 (docs/TWIST-FAMILY.md, 4.3). W2 : y^2 = x^3 - 2x^2 + 4x - 2.
W2 = [0, -2, 0, 4, -2]
EW2 = pari.ellinit(W2)
E19a3 = pari.ellinit([0, 1, 1, 1, 0])
check(pari.ellisisom(pari.elltwist(E19a3, -8), EW2) != 0, "W2 is the twist of 19a3 by -8")
check(int(pari.ellglobalred(EW2)[0]) == 1216 and invariants(W2)["delta"] == -(2 ** 6) * 19,
      "W2: conductor 1216, Delta = -2^6 19")
check(int(pari.elllocalred(EW2, 19)[3]) == 1 and int(pari.elllocalred(EW2, 2)[3]) == 1, "c_19(W2) = c_2(W2) = 1")
check(int(pari.elltors(EW2)[0]) == 1, "W2(Q)_tors = 0")
iso = pari.ellisomat(M[19])
check(sorted(int(d) for d in iso[1][0]) == [1, 3, 3] and sorted(int(d) for d in iso[1][1]) == [1, 3, 9],
      "isogeny class of M19: two 3-isogenies, one 9-isogeny")
check(all(int(pari.elltors(pari.ellinit(iso[0][i][0]))[0]) == 1 for i in range(3)),
      "no curve in the class has rational 3-torsion")
# M19 in Cohen-Pazuki form: X = x + 10 gives y^2 = X^3 - 2 (4X - 19)^2; kernel point (0, 19 sqrt -2).
check(all((X - 10) ** 3 - 2 * (X - 10) ** 2 - 36 * (X - 10) + 118 == X ** 3 - 2 * (4 * X - 19) ** 2
          for X in range(-5, 6)), "M19 : y^2 = X^3 - 2(4X - 19)^2, X = x + 10")
check(0 ** 3 - 2 * 0 ** 2 + 4 * 0 - 2 == -2, "W2: x = 0 gives y^2 = -2, kernel point (0, sqrt -2)")
check(pari.poldegree(pari.gcd(pari.elldivpol(EW2, 3), pari("x"))) == 1, "x = 0 is a root of psi_3(W2)")
# Local squares: sqrt -2 in Q_3 and Q_19, not in Q_2; sqrt 6 in Q_19, not in Q_2, Q_3.
check(pari.issquare(pari("Mod(-2, 3)")) and pari.issquare(pari("Mod(-2, 19)"))
      and not pari.issquare(pari("Mod(-2, 8)")) and int(pari.kronecker(6, 19)) == 1,
      "local squares of -2 and 6")
# Arithmetic of Q(sqrt -2) and Q(sqrt 6).
check(int(pari.qfbclassno(-8)) == 1 and int(pari.quadclassunit(24)[0]) == 1, "h(Q(sqrt -2)) = h(Q(sqrt 6)) = 1")
check(1 + 2 == 3 and 1 + 2 * 9 == 19 and 25 - 6 == 19 and 25 - 24 == 1,
      "3 = (1 + sqrt -2)(1 - sqrt -2), 19 = (1 + 3 sqrt -2)(1 - 3 sqrt -2) = (5 + sqrt 6)(5 - sqrt 6), N(5 + 2 sqrt 6) = 1")
cubes19 = {pow(t, 3, 19) for t in range(1, 19)}
s = 6  # 6^2 = 36 = -2 mod 19
check(s * s % 19 == 17 and all((1 + e * s) * pow(1 - e * s, -1, 19) % 19 not in cubes19 for e in (1, -1)),
      "(1 + sqrt -2)/(1 - sqrt -2) is not a cube in Q_19")
r = 5  # 5^2 = 25 = 6 mod 19
check(r * r % 19 == 6 and all((5 + 2 * e * r) % 19 not in cubes19 for e in (1, -1)),
      "5 + 2 sqrt 6 is not a cube in Q_19")
nf6 = pari.nfinit("y^2 - 6")
pr3 = pari.idealprimedec(nf6, 3)[0]
eps6, rho6 = pari("Mod(5 + 2*y, y^2 - 6)"), pari("Mod((5 + y)/(5 - y), y^2 - 6)")
check(all(int(pari.nfislocalpower(nf6, pr3, pari.lift(eps6 ** a * rho6 ** b), 3)) == 0
          for a in range(3) for b in range(3) if (a, b) != (0, 0)),
      "<5 + 2 sqrt 6, (5 + sqrt 6)/(5 - sqrt 6)> injects into Q_3(sqrt 6)^x / cubes (PARI)")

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
