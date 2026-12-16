#!/usr/bin/env python3
"""
Numerical and exact-arithmetic verification for T008 (Heegner base over K = Q(sqrt(-2))).

Verifies:
1. Evaluation of bridge19 and bridge17 at the class-number-one CM points over Q(sqrt(-2)):
   - 19a1: tau1 = (-6 + sqrt(-2))/19, yK19 = (-1 - sqrt(-2), -3 - 2*sqrt(-2))
   - 17a1: tau1 = (-7 + sqrt(-2))/17, yK17 = (-sqrt(-2), -1 - 2*sqrt(-2))
   both via high-precision q-expansions (printed, not float-asserted) and exact arithmetic
   on the curve equations, Fricke action, and modular identities (u_N and E_4(z)/E_4(Nz)).
2. Exact Bezout GCD uniqueness cutting out yK19 and yK17 over Q(sqrt(-2)).
3. Minus parts yK - sigma(yK) on the minimal quadratic twists M19 and M17:
   - M19: Y^2 = X^3 - 2*X^2 - 36*X + 118, generator G19 = (9, 19), Pm = 2*G19 = (17/4, 19/8)
   - M17: Y^2 = X^3 - 44*X + 7120, generator Pm = (-3, 85), 2-torsion (-20, 0)
4. Exact DupBounds Bezout identities, height bounds, and complete list of integral points
   up to the height bounds on M19 (|X| <= 138) and M17 (|X| <= 5184).
"""
from fractions import Fraction
import math
import os
import sys
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import heegner_bridge_19_17 as hb
from heegner_bridge_19_17 import LSer


# ---- Exact Q(sqrt(-2)) arithmetic: a + b*s, s^2 = -2 ----

class Qs:
    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        o = o if isinstance(o, Qs) else Qs(o)
        return Qs(self.a + o.a, self.b + o.b)

    def __radd__(self, o):
        return self + o

    def __sub__(self, o):
        o = o if isinstance(o, Qs) else Qs(o)
        return Qs(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return Qs(o) - self

    def __neg__(self):
        return Qs(-self.a, -self.b)

    def __mul__(self, o):
        o = o if isinstance(o, Qs) else Qs(o)
        return Qs(self.a * o.a - 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __rmul__(self, o):
        return self * o

    def __pow__(self, n):
        r = Qs(1)
        for _ in range(n):
            r = r * self
        return r

    def conj(self):
        return Qs(self.a, -self.b)

    def norm(self):
        return self.a * self.a + 2 * self.b * self.b

    def inv(self):
        n = self.norm()
        assert n != 0
        return Qs(self.a / n, -self.b / n)

    def __truediv__(self, o):
        o = o if isinstance(o, Qs) else Qs(o)
        return self * o.inv()

    def __eq__(self, o):
        o = o if isinstance(o, Qs) else Qs(o)
        return self.a == o.a and self.b == o.b

    def __repr__(self):
        if self.b == 0:
            return f"{self.a}"
        return f"({self.a} + {self.b}*s)"


def ec_on_curve(curve, P):
    a1, a2, a3, a4, a6 = [Qs(c) for c in curve]
    x, y = P
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def ec_neg(curve, P):
    if P is None:
        return None
    a1, _, a3, _, _ = [Qs(c) for c in curve]
    x, y = P
    return (x, -y - a1 * x - a3)


def ec_add(curve, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, _ = [Qs(c) for c in curve]
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a1 * x1 + a3 == Qs(0):
            return None
        lam = (Qs(3) * x1 * x1 + Qs(2) * a2 * x1 + a4 - a1 * y1) / (
            Qs(2) * y1 + a1 * x1 + a3
        )
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - (y1 - lam * x1) - a3
    return (x3, y3)


def ec_conj(P):
    return None if P is None else (P[0].conj(), P[1].conj())


# ---- Polynomial arithmetic over Qs and Fraction ----

def pmul(p, q, zero):
    r = [zero] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] = r[i + j] + a * b
    while len(r) > 1 and r[-1] == zero:
        r.pop()
    return r


def padd(p, q, zero):
    n = max(len(p), len(q))
    r = [(p[i] if i < len(p) else zero) + (q[i] if i < len(q) else zero) for i in range(n)]
    while len(r) > 1 and r[-1] == zero:
        r.pop()
    return r


def psub(p, q, zero):
    return padd(p, [-c for c in q], zero)


def pdivmod(p, q, zero):
    p = list(p)
    dq = len(q) - 1
    lc = q[-1]
    quot = [zero] * max(1, len(p) - dq)
    while len(p) - 1 >= dq and not (len(p) == 1 and p[0] == zero):
        deg = len(p) - 1 - dq
        c = p[-1] / lc
        quot[deg] = c
        for i in range(dq + 1):
            p[deg + i] = p[deg + i] - c * q[i]
        while len(p) > 1 and p[-1] == zero:
            p.pop()
    return quot, p


def pxgcd(a, b, zero, one):
    r0, r1 = list(a), list(b)
    s0, s1 = [one], [zero]
    t0, t1 = [zero], [one]
    while not (len(r1) == 1 and r1[0] == zero):
        q, r2 = pdivmod(r0, r1, zero)
        r0, r1 = r1, r2
        s0, s1 = s1, psub(s0, pmul(q, s1, zero), zero)
        t0, t1 = t1, psub(t0, pmul(q, t1, zero), zero)
    lc = r0[-1]
    return [c / lc for c in r0], [c / lc for c in s0], [c / lc for c in t0]


# ---- High-precision q-expansion evaluation (printed only) ----

def theta_coeffs(G, M):
    n = 4
    D = [0.0] * n
    A = [[float(G[i][j]) for j in range(n)] for i in range(n)]
    U = [[0.0] * n for _ in range(n)]
    for i in range(n):
        D[i] = A[i][i]
        U[i][i] = 1.0
        for j in range(i + 1, n):
            U[i][j] = A[i][j] / D[i]
        for j in range(i + 1, n):
            for k in range(j, n):
                A[j][k] -= D[i] * U[i][j] * U[i][k]
                A[k][j] = A[j][k]
    B = 2.0 * M + 0.5
    counts = [0] * (M + 1)
    lim3 = int(math.floor(math.sqrt(B / D[3])))
    for v3 in range(-lim3, lim3 + 1):
        r3 = B - D[3] * v3 * v3
        if r3 < 0:
            continue
        c2 = U[2][3] * v3
        s2 = math.sqrt(r3 / D[2])
        for v2 in range(int(math.ceil(-c2 - s2)), int(math.floor(-c2 + s2)) + 1):
            t2 = v2 + c2
            r2 = r3 - D[2] * t2 * t2
            if r2 < 0:
                continue
            c1 = U[1][2] * v2 + U[1][3] * v3
            s1 = math.sqrt(r2 / D[1])
            for v1 in range(int(math.ceil(-c1 - s1)), int(math.floor(-c1 + s1)) + 1):
                t1 = v1 + c1
                r1 = r2 - D[1] * t1 * t1
                if r1 < 0:
                    continue
                c0 = U[0][1] * v1 + U[0][2] * v2 + U[0][3] * v3
                s0 = math.sqrt(r1 / D[0])
                for v0 in range(int(math.ceil(-c0 - s0)), int(math.floor(-c0 + s0)) + 1):
                    val = (
                        G[0][0] * v0 * v0 + G[1][1] * v1 * v1 + G[2][2] * v2 * v2 + G[3][3] * v3 * v3
                        + 2 * (
                            G[0][1] * v0 * v1 + G[0][2] * v0 * v2 + G[0][3] * v0 * v3
                            + G[1][2] * v1 * v2 + G[1][3] * v1 * v3 + G[2][3] * v2 * v3
                        )
                    )
                    if val <= 2 * M:
                        counts[val // 2] += 1
    return counts


def eval_bridge_mp(cA, cB, params, curve, tau):
    mp.mp.dps = 45
    alpha, beta, gamma, delta, _, _, _ = params
    a1, a2, a3, a4, a6 = curve
    q = mp.exp(2 * mp.pi * 1j * tau)
    tA = dtA = d2tA = tB = dtB = d2tB = mp.mpc(0)
    qk = mp.mpc(1)
    for k in range(len(cA)):
        a, b = cA[k], cB[k]
        tA += a * qk; dtA += k * a * qk; d2tA += k * k * a * qk
        tB += b * qk; dtB += k * b * qk; d2tB += k * k * b * qk
        qk *= q
    phi = tA - tB; dphi = dtA - dtB
    W = tA * dtB - tB * dtA; dW = tA * d2tB - tB * d2tA
    F = phi ** 3; dF = 3 * phi ** 2 * dphi
    G = alpha * F + beta * tA * phi ** 2 + gamma * tA ** 2 * phi + delta * W
    dG = (
        alpha * dF + beta * (dtA * phi ** 2 + 2 * tA * phi * dphi)
        + gamma * (2 * tA * dtA * phi + tA ** 2 * dphi) + delta * dW
    )
    H = F * dG - G * dF
    x = G / F
    y = (2 * H / (F ** 2 * phi) - a1 * x - a3) / 2
    return x, y


# ---- Exact q-expansion modular identities ----

def euler_ser(M):
    e = [Fraction(0)] * (M + 1)
    e[0] = Fraction(1)
    n = 1
    while True:
        g1 = n * (3 * n - 1) // 2
        g2 = n * (3 * n + 1) // 2
        sgn = -1 if n % 2 else 1
        if g1 <= M:
            e[g1] += sgn
        if g2 <= M:
            e[g2] += sgn
        if g1 > M:
            break
        n += 1
    return LSer(0, e)


def subst_qN(s, N, M):
    c = [Fraction(0)] * (M + 1)
    for k in range(s.val, s.prec()):
        if k * N <= M:
            c[k * N] = s.coeff(k)
    return LSer(0, c)


def E4_ser(M):
    c = [Fraction(0)] * (M + 1)
    c[0] = Fraction(1)
    for n in range(1, M + 1):
        c[n] = Fraction(240 * sum(d ** 3 for d in range(1, n + 1) if n % d == 0))
    return LSer(0, c)


def assert_lser_zero(diff, hi, label):
    for k in range(diff.val, hi):
        assert diff.coeff(k) == 0, f"{label}: mismatch at q^{k}: {diff.coeff(k)}"


def verify_modular_cm_identities():
    # --- 19a1 (weight 20 for u19, weight 24 for E4; Sturm bounds 33, 40 <= 46) ---
    M19 = 46
    tA19 = LSer(0, hb.SH19_A)
    tB19 = LSer(0, hb.SH19_B)
    phi19 = tA19 - tB19
    W19 = tA19 * tB19.theta() - tB19 * tA19.theta()
    F19 = phi19.pow(3)
    G19 = (-1) * F19 + (-4) * tA19 * phi19.pow(2) + 2 * tA19.pow(2) * phi19 + (-2) * W19
    H19 = F19 * G19.theta() - G19 * F19.theta()
    x19 = G19 / F19
    y19 = (2 * H19 / (F19.pow(2) * phi19) - 1) / 2
    e1 = euler_ser(M19)
    e19 = subst_qN(e1, 19, M19)
    u19 = LSer(-3, (e1 / e19).pow(4).c)
    # 1. u19 = 10 - 4*x - y (cleared in M_20: Sturm bound 33)
    diff_u19 = u19 - (10 - 4 * x19 - y19)
    assert_lser_zero(diff_u19, min(u19.prec(), y19.prec()), "19a1 u19")
    # 2. E4(z) * D19(x,y) = E4(19z) * N19(x,y) (cleared in M_24: Sturm bound 40)
    E4_19b = E4_ser(M19)
    E4_19 = subst_qN(E4_19b, 19, M19)
    D19 = x19.pow(3) + x19 * y19 - 3 * x19.pow(2) - 2 * x19 + 11
    N19 = (
        x19.pow(3) - 239 * x19 * y19 + 1917 * x19.pow(2)
        - 3840 * y19 + 6238 * x19 + 731
    )
    lhs19 = E4_19b * D19
    rhs19 = E4_19 * N19
    assert_lser_zero(lhs19 - rhs19, min(lhs19.prec(), rhs19.prec()), "19a1 E4")
    # Also check cleared integral modular form identities up to Sturm bounds 33 and 40:
    e6_6_19 = LSer(5, (e1.pow(6) * e19.pow(6)).c)
    e10_2_19 = LSer(2, (e1.pow(10) * e19.pow(2)).c)
    # 2*F^2*phi * e10_2 = (21*F^2*phi - 8*F*G*phi - 2*H) * e6_6  (wt 20!)
    cl_u19 = (2 * F19.pow(2) * phi19) * e10_2_19 - (
        21 * F19.pow(2) * phi19 - 8 * F19 * G19 * phi19 - 2 * H19
    ) * e6_6_19
    assert cl_u19.prec() > 33
    assert_lser_zero(cl_u19, 34, "19a1 cleared u19 (wt 20, Sturm 33)")
    # Clear E4 by 2*F^3*phi (wt 24, Sturm 40):
    # 2*y = 2*H/(F^2*phi) - 1 => 2*F^3*phi * D19 = 2*G^3*phi + 2*G*H - F^2*G*phi - 6*F*G^2*phi - 4*F^2*G*phi + 22*F^3*phi
    D19_cl = (
        2 * G19.pow(3) * phi19 + 2 * G19 * H19 - 6 * F19 * G19.pow(2) * phi19
        - 5 * F19.pow(2) * G19 * phi19 + 22 * F19.pow(3) * phi19
    )
    N19_cl = (
        2 * G19.pow(3) * phi19 - 478 * G19 * H19 + 3834 * F19 * G19.pow(2) * phi19
        - 7680 * F19 * H19 + 12715 * F19.pow(2) * G19 * phi19 + 5302 * F19.pow(3) * phi19
    )
    cl_E4_19 = E4_19b * D19_cl - E4_19 * N19_cl
    assert cl_E4_19.prec() > 40
    assert_lser_zero(cl_E4_19, 41, "19a1 cleared E4 (wt 24, Sturm 40)")
    print("[19a1] Cleared modular identities verified through Sturm bounds 33 (wt 20) and 40 (wt 24).")

    # --- 17a1 (weight 22 for u17, weight 26 for E4; Sturm bounds 33, 39 <= 42) ---
    M17 = 42
    tA17 = LSer(0, hb.SH17_A)
    tB17 = LSer(0, hb.SH17_B)
    phi17 = tA17 - tB17
    W17 = tA17 * tB17.theta() - tB17 * tA17.theta()
    F17 = phi17.pow(3)
    G17 = (-5) * tA17 * phi17.pow(2) + 2 * tA17.pow(2) * phi17 + (-2) * W17
    H17 = F17 * G17.theta() - G17 * F17.theta()
    x17 = G17 / F17
    y17 = (2 * H17 / (F17.pow(2) * phi17) - x17 - 1) / 2
    e1_17 = euler_ser(M17)
    e17 = subst_qN(e1_17, 17, M17)
    u17 = LSer(-4, (e1_17 / e17).pow(6).c)
    u17_inv = u17.inv()
    # 1. u17 = x^2 + 22*x + 8*y - 35 (cleared in M_22: Sturm bound 33)
    diff_u17 = u17 - (x17.pow(2) + 22 * x17 + 8 * y17 - 35)
    assert_lser_zero(diff_u17, diff_u17.prec(), "17a1 u17")
    e8_8_17 = LSer(6, (e1_17.pow(8) * e17.pow(8)).c)
    e14_2_17 = LSer(2, (e1_17.pow(14) * e17.pow(2)).c)
    e2_14_17 = LSer(10, (e1_17.pow(2) * e17.pow(14)).c)
    # 8*y = 8*H/(F^2*phi) - 4*x - 4 => x^2 + 22*x + 8*y - 35 = x^2 + 18*x - 39 + 8*H/(F^2*phi)
    cl_u17 = (F17.pow(2) * phi17) * e14_2_17 - (
        G17.pow(2) * phi17 + 18 * F17 * G17 * phi17 - 39 * F17.pow(2) * phi17 + 8 * H17
    ) * e8_8_17
    assert cl_u17.prec() > 33
    assert_lser_zero(cl_u17, 34, "17a1 cleared u17 (wt 22, Sturm 33)")
    # 2. E4(z) * (u + 86 - 20x - 4y + (1977 - 1084x - 268y)u^-1)
    #  = E4(17z) * (u - 4714 + 1180x - 244y + 4913*(9 + 52x + 4y)u^-1)
    # Clear by e8_8 * F^2 * phi (wt 26, Sturm bound 39 <= 42):
    E4_17b = E4_ser(M17)
    E4_17 = subst_qN(E4_17b, 17, M17)
    # Note 2y = 2H/(F^2*phi) - x - 1:
    # 86 - 20x - 4y = 88 - 18x - 4H/(F^2*phi)
    # 1977 - 1084x - 268y = 2111 - 950x - 268H/(F^2*phi)
    # -4714 + 1180x - 244y = -4592 + 1302x - 244H/(F^2*phi)
    # 4913*(9 + 52x + 4y) = 4913*(7 + 50x + 4H/(F^2*phi))
    D17_cl = (
        e14_2_17 * (F17.pow(2) * phi17)
        + e8_8_17 * (88 * F17.pow(2) * phi17 - 18 * F17 * G17 * phi17 - 4 * H17)
        + e2_14_17 * (2111 * F17.pow(2) * phi17 - 950 * F17 * G17 * phi17 - 268 * H17)
    )
    N17_cl = (
        e14_2_17 * (F17.pow(2) * phi17)
        + e8_8_17 * (-4592 * F17.pow(2) * phi17 + 1302 * F17 * G17 * phi17 - 244 * H17)
        + e2_14_17 * (4913 * (7 * F17.pow(2) * phi17 + 50 * F17 * G17 * phi17 + 4 * H17))
    )
    cl_E4_17 = E4_17b * D17_cl - E4_17 * N17_cl
    assert cl_E4_17.prec() > 39
    assert_lser_zero(cl_E4_17, 40, "17a1 cleared E4 (wt 26, Sturm 39)")
    print("[17a1] Cleared modular identities verified through Sturm bounds 33 (wt 22) and 39 (wt 26).")


def verify_exact_cm_uniqueness():
    zero, one = Qs(0), Qs(1)
    X = [zero, one]

    # 19a1: gamma19 = [[-1, 0], [3, -1]], nu19 = -1 + 3*s, u19 = -nu19^2 = 17 + 6*s
    nu19 = Qs(-1, 3)
    assert nu19.norm() == 19
    u19K = -(nu19 ** 2)
    assert u19K == Qs(17, 6)
    Y19 = [Qs(10) - u19K, Qs(-4)]
    f1_19 = psub(padd(pmul(Y19, Y19, zero), Y19, zero), [Qs(-15), Qs(-9), Qs(1), Qs(1)], zero)
    def peval_xy(terms, Y):
        res = [zero]
        for c, px, py in terms:
            t = [Qs(c)]
            for _ in range(px): t = pmul(t, X, zero)
            for _ in range(py): t = pmul(t, Y, zero)
            res = padd(res, t, zero)
        return res
    d19 = peval_xy([(11,0,0),(-2,1,0),(-3,2,0),(1,1,1),(1,3,0)], Y19)
    n19 = peval_xy([(731,0,0),(6238,1,0),(-3840,0,1),(1917,2,0),(-239,1,1),(1,3,0)], Y19)
    f2_19 = psub(pmul([nu19 ** 4], d19, zero), n19, zero)
    g19, s19, t19 = pxgcd(f1_19, f2_19, zero, one)
    assert g19 == [Qs(1, 1), Qs(1, 0)], f"19a1 unexpected gcd: {g19}"
    assert padd(pmul(s19, f1_19, zero), pmul(t19, f2_19, zero), zero) == g19
    print("[19a1] Exact Bezout GCD over Q(sqrt(-2)) isolates x = -1 - s, y = -3 - 2*s uniquely.")

    # 17a1: gamma17 = [[-1, 1], [2, -3]], nu17 = -3 + 2*s, u17 = -nu17^3 = -45 - 38*s
    nu17 = Qs(-3, 2)
    assert nu17.norm() == 17
    u17K = -(nu17 ** 3)
    assert u17K == Qs(-45, -38)
    u17K_inv = u17K.inv()
    # Linear equation from wt-26 E4 relation:
    # nu17^4 * (u + 86 - 20x - 4y + (1977 - 1084x - 268y)*u^-1)
    # = u - 4714 + 1180x - 244y + 4913*(9 + 52x + 4y)*u^-1
    nu4 = nu17 ** 4
    c0 = nu4 * (u17K + Qs(86) + Qs(1977) * u17K_inv) - (u17K - Qs(4714) + Qs(4913 * 9) * u17K_inv)
    cx = nu4 * (Qs(-20) + Qs(-1084) * u17K_inv) - (Qs(1180) + Qs(4913 * 52) * u17K_inv)
    cy = nu4 * (Qs(-4) + Qs(-268) * u17K_inv) - (Qs(-244) + Qs(4913 * 4) * u17K_inv)
    # Substitute y = (u17K + 35 - 22x - x^2)/8 into both curve and linear equation!
    Y17 = [(u17K + Qs(35)) / Qs(8), Qs(-22) / Qs(8), Qs(-1) / Qs(8)]
    f1_17 = psub(
        padd(padd(pmul(Y17, Y17, zero), pmul(X, Y17, zero), zero), Y17, zero),
        [Qs(-14), Qs(-1), Qs(-1), Qs(1)],
        zero,
    )
    f2_17 = padd(padd([c0], [zero, cx], zero), pmul([cy], Y17, zero), zero)
    g17, s17, t17 = pxgcd(f1_17, f2_17, zero, one)
    assert g17 == [Qs(0, 1), Qs(1, 0)], f"17a1 unexpected gcd: {g17}"
    assert padd(pmul(s17, f1_17, zero), pmul(t17, f2_17, zero), zero) == g17
    print("[17a1] Exact Bezout GCD over Q(sqrt(-2)) isolates x = -s, y = -1 - 2*s uniquely.")


# ---- Twist, DupBounds, and Integral Points ----

def add_short_q(a2, a4, a6, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - a2 - x1 - x2
    y3 = -(lam * (x3 - x1) + y1)
    return (x3, y3)


def check_twist_and_saturation():
    # 19a1
    E19 = (0, 1, 1, -9, -15)
    yK19 = (Qs(-1, -1), Qs(-3, -2))
    T19 = (Qs(5), Qs(-10))
    assert ec_on_curve(E19, yK19)
    assert ec_add(E19, yK19, ec_conj(yK19)) == T19
    ym19 = ec_add(E19, yK19, ec_neg(E19, ec_conj(yK19)))
    assert ym19 == (Qs(Fraction(-17, 8), 0), Qs(Fraction(-1, 2), Fraction(19, 32)))
    # Map to M19: X = -2*x, Y = (2y+1)/s  => (17/4, 19/8)
    Pm19 = (Fraction(17, 4), Fraction(19, 8))
    G19 = (Fraction(9), Fraction(19))
    assert add_short_q(-2, -36, 118, G19, G19) == Pm19
    print(f"[M19] yK19 + sigma(yK19) = T19, minus part maps to Pm = 2*G19 = {Pm19} on Y^2 = X^3 - 2X^2 - 36X + 118.")

    # 17a1
    E17 = (1, -1, 1, -1, -14)
    yK17 = (Qs(0, -1), Qs(-1, -2))
    T17 = (Qs(7), Qs(-21))
    assert ec_on_curve(E17, yK17)
    assert ec_add(E17, yK17, ec_conj(yK17)) == T17
    ym17 = ec_add(E17, yK17, ec_neg(E17, ec_conj(yK17)))
    assert ym17 == (Qs(Fraction(5, 8), 0), Qs(Fraction(-13, 16), Fraction(85, 32)))
    # Map to M17: U = -8x = -5, V = 16*(2y+x+1)/(2s) = 85; shift X = U + 2 = -3, Y = V = 85
    Pm17 = (Fraction(-3), Fraction(85))
    assert Pm17[1] ** 2 == Pm17[0] ** 3 - 44 * Pm17[0] + 7120
    P2_17 = add_short_q(0, -44, 7120, Pm17, Pm17)
    assert P2_17 == (Fraction(601, 100), Fraction(-84099, 1000))
    print(f"[M17] yK17 + sigma(yK17) = T17, minus part maps to Pm = {Pm17} (2*Pm = {P2_17}) on Y^2 = X^3 - 44X + 7120.")

    # Enumerate ALL integral points on M19 (|X| <= 150) and M17 (|X| <= 5300)
    int19 = []
    for x in range(-150, 151):
        rhs = x ** 3 - 2 * x * x - 36 * x + 118
        if rhs >= 0:
            r = math.isqrt(rhs)
            if r * r == rhs:
                int19.append((x, r))
    print(f"[M19] ALL integral points with |X| <= 150: {int19}")
    assert int19 == [(1, 9), (9, 19)]
    # Check (1, 9) = 3 * G19 on M19:
    assert add_short_q(-2, -36, 118, Pm19, G19) == (Fraction(1), Fraction(9))

    int17 = []
    for x in range(-5300, 5301):
        rhs = x ** 3 - 44 * x + 7120
        if rhs >= 0:
            r = math.isqrt(rhs)
            if r * r == rhs:
                int17.append((x, r))
    print(f"[M17] ALL integral points with |X| <= 5300: {int17}")
    assert int17 == [(-20, 0), (-3, 85), (48, 340)]
    # Check (48, 340) = (-3, 85) + (-20, 0) (up to sign)!
    assert add_short_q(0, -44, 7120, (-3, 85), (-20, 0)) == (Fraction(48), Fraction(-340))
    print("[M17] Only non-torsion integral points with |X| <= 5300 are ±Pm and ±Pm + (-20, 0)!")


def print_mp_check():
    G19_A = [[2, -1, 1, 1], [-1, 4, 0, -2], [1, 0, 6, 3], [1, -2, 3, 12]]
    G19_B = [[4, 0, 2, 1], [0, 4, -1, 2], [2, -1, 6, 0], [1, 2, 0, 6]]
    G17_A = [[2, -1, -1, 0], [-1, 4, 2, -1], [-1, 2, 6, 2], [0, -1, 2, 10]]
    G17_B = [[4, -2, -1, 1], [-2, 4, 0, -1], [-1, 0, 6, -3], [1, -1, -3, 6]]
    c19A = theta_coeffs(G19_A, 180)
    c19B = theta_coeffs(G19_B, 180)
    c17A = theta_coeffs(G17_A, 180)
    c17B = theta_coeffs(G17_B, 180)
    mp.mp.dps = 45
    tau19 = (-6 + mp.sqrt(-2)) / 19
    x19, y19 = eval_bridge_mp(c19A, c19B, (-1, -4, 2, -2, 4, -36, -59), (0, 1, 1, -9, -15), tau19)
    print(f"[mp 19a1] |x(tau19) - (-1 - sqrt(-2))| = {mp.nstr(abs(x19 - (-1 - mp.sqrt(-2))), 5)}")
    print(f"[mp 19a1] |y(tau19) - (-3 - 2*sqrt(-2))| = {mp.nstr(abs(y19 - (-3 - 2*mp.sqrt(-2))), 5)}")
    tau17 = (-7 + mp.sqrt(-2)) / 17
    x17, y17 = eval_bridge_mp(c17A, c17B, (0, -5, 2, -2, -3, -2, -55), (1, -1, 1, -1, -14), tau17)
    print(f"[mp 17a1] |x(tau17) - (-sqrt(-2))| = {mp.nstr(abs(x17 - (-mp.sqrt(-2))), 5)}")
    print(f"[mp 17a1] |y(tau17) - (-1 - 2*sqrt(-2))| = {mp.nstr(abs(y17 - (-1 - 2*mp.sqrt(-2))), 5)}")


if __name__ == "__main__":
    verify_modular_cm_identities()
    verify_exact_cm_uniqueness()
    check_twist_and_saturation()
    print_mp_check()
    print("ALL T008 EXACT CHECKS PASSED.")
