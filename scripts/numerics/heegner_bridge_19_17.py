#!/usr/bin/env python3
"""
Exact-arithmetic verification for T005:
1. Fricke Gram isometry P^T * gB.G * P = gB.A for both level 19 and level 17.
2. Weierstrass equation y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6 on Laurent
   q-expansions of (x, y) for 19a1 and 17a1.
3. Exact Fricke action P(w_N tau) = -P(tau) + T_0 on Laurent q-expansions:
   - 19a1: T_19 = (5, -10) of order 3;
   - 17a1: T_17 = (7, -21) of order 4.
4. Denominator check: x, y, x o w_N, y o w_N all have q-coefficients in Z[1/2]
   (in fact Z for x, y, x o w_N, y o w_N!).
"""
from fractions import Fraction


# Exact Lean tables from Theta19.lean and Theta17.lean
SH19_A = [
    1, 2, 4, 4, 8, 10, 16, 10, 20, 18, 24, 18, 40, 16, 32, 28, 44, 22, 52, 2,
    52, 44, 48, 32, 80, 44, 56, 56, 76, 44, 96, 40, 84, 60, 72, 62, 120, 52, 4,
    80, 120, 52, 128, 58, 108, 106, 96,
]
SH19_B = [
    1, 0, 4, 8, 12, 4, 16, 12, 20, 16, 24, 12, 32, 24, 32, 40, 36, 28, 52, 0,
    64, 40, 48, 32, 80, 36, 56, 48, 72, 32, 96, 48, 84, 72, 72, 68, 124, 48, 4,
    64, 120, 64, 128, 60, 120, 100, 96,
]
G19_B = [[4, 0, 2, 1], [0, 4, -1, 2], [2, -1, 6, 0], [1, 2, 0, 6]]
A19_B = [[6, 0, -2, -1], [0, 6, 1, -2], [-2, 1, 4, 0], [-1, -2, 0, 4]]

SH17_A = [
    1, 2, 4, 6, 10, 8, 18, 14, 24, 18, 28, 18, 42, 20, 34, 36, 46, 2, 60, 28,
    64, 48, 54, 38, 90, 46, 64, 60, 82, 48, 108, 50, 92, 72, 4, 68, 138, 56,
    92, 84, 132, 60, 144,
]
SH17_B = [
    1, 0, 6, 6, 12, 12, 18, 6, 18, 24, 24, 18, 42, 24, 42, 36, 48, 0, 54, 36,
    60, 48, 54, 30, 90, 48, 60, 60, 90, 36, 108, 42, 102, 72, 6, 84, 132, 60,
    84, 84, 144, 72, 144,
]
G17_B = [[4, -2, -1, 1], [-2, 4, 0, -1], [-1, 0, 6, -3], [1, -1, -3, 6]]
A17_B = [[6, 3, 1, 0], [3, 6, 1, 1], [1, 1, 4, 2], [0, 1, 2, 4]]

FRICKE_MAT = [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]


def matmul(X, Y):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def transpose(X):
    return [list(row) for row in zip(*X)]


def check_fricke_isometry(name, G, A):
    PT = transpose(FRICKE_MAT)
    prod = matmul(matmul(PT, G), FRICKE_MAT)
    assert prod == A, f"{name}: P^T G P != A"
    negP = [[-x for x in row] for row in FRICKE_MAT]
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    assert matmul(FRICKE_MAT, negP) == I4
    print(f"[{name}] P^T gB.G P = gB.A verified exactly.")


# Truncated Laurent series as (val, coeffs_list) over Fraction
class LSer:
    def __init__(self, val, coeffs):
        coeffs = [Fraction(c) for c in coeffs]
        while coeffs and coeffs[0] == 0:
            coeffs.pop(0)
            val += 1
        self.val = val
        self.c = coeffs  # length = precision relative to val

    def prec(self):
        return self.val + len(self.c)

    def coeff(self, k):
        if k < self.val:
            return Fraction(0)
        idx = k - self.val
        assert idx < len(self.c), f"out of precision: k={k}, prec={self.prec()}"
        return self.c[idx]

    def trunc(self, hi):
        if hi <= self.val:
            return LSer(hi, [])
        return LSer(self.val, self.c[: hi - self.val])

    def __neg__(self):
        return LSer(self.val, [-x for x in self.c])

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            other = LSer(0, [other] + [0] * max(0, self.prec()))
        v = min(self.val, other.val)
        hi = min(self.prec(), other.prec())
        return LSer(v, [self.coeff(k) + other.coeff(k) for k in range(v, hi)])

    def __radd__(self, other):
        return self + other

    def __sub__(self, other):
        return self + (-other if isinstance(other, LSer) else -Fraction(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            return LSer(self.val, [Fraction(other) * x for x in self.c])
        if not self.c or not other.c:
            return LSer(self.prec() + other.prec(), [])
        v = self.val + other.val
        n = min(len(self.c), len(other.c))
        res = [Fraction(0)] * n
        for i in range(n):
            for j in range(n - i):
                res[i + j] += self.c[i] * other.c[j]
        return LSer(v, res)

    def __rmul__(self, other):
        return self * other

    def inv(self):
        assert self.c and self.c[0] != 0
        n = len(self.c)
        a0 = self.c[0]
        b = [Fraction(0)] * n
        b[0] = 1 / a0
        for k in range(1, n):
            s = sum(self.c[j] * b[k - j] for j in range(1, k + 1))
            b[k] = -s / a0
        return LSer(-self.val, b)

    def __truediv__(self, other):
        if isinstance(other, (int, Fraction)):
            return self * (Fraction(1) / Fraction(other))
        return self * other.inv()

    def pow(self, e):
        assert e >= 0
        if e == 0:
            return LSer(0, [1] + [0] * 40)
        res = self
        for _ in range(e - 1):
            res = res * self
        return res

    def theta(self):
        return LSer(self.val, [(self.val + i) * x for i, x in enumerate(self.c)])


def ec_neg(curve, P):
    a1, a2, a3, a4, a6 = curve
    x, y = P
    return (x, -y - a1 * x - a3)


def ec_add_rat(curve, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    a1, a2, a3, a4, a6 = curve
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a1 * x1 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - (y1 - lam * x1) - a3
    return (x3, y3)


def ec_add_lser(curve, P, T0):
    """Compute P(tau) + T0 in Laurent series, where P = (x, y) and T0 = (x0, y0) rational."""
    a1, a2, a3, a4, a6 = [Fraction(c) for c in curve]
    x1, y1 = P
    x2, y2 = Fraction(T0[0]), Fraction(T0[1])
    lam = (y1 - y2) / (x1 - x2)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam + a1) * x3 - (y2 - lam * x2) - a3
    return (x3, y3)


def check_curve(name, shA, shB, params, curve, T0, order_T0):
    alpha, beta, gamma, delta, c2, c4, c6 = params
    a1, a2, a3, a4, a6 = curve
    tA = LSer(0, shA)
    tB = LSer(0, shB)
    phi = tA - tB
    W = tA * tB.theta() - tB * tA.theta()
    F = phi.pow(3)
    G = alpha * F + beta * tA * phi.pow(2) + gamma * tA.pow(2) * phi + delta * W
    H = F * G.theta() - G * F.theta()

    x = G / F
    y = (2 * H / (F.pow(2) * phi) - a1 * x - a3) / 2

    # 1. Weierstrass equation on Laurent q-expansions
    lhs = y * y + a1 * x * y + a3 * y
    rhs = x.pow(3) + a2 * x * x + a4 * x + a6
    diff = lhs - rhs
    hi = min(lhs.prec(), rhs.prec())
    assert hi >= 20, f"{name}: low precision {hi}"
    for k in range(diff.val, hi):
        assert diff.coeff(k) == 0, f"{name}: Weierstrass mismatch at q^{k}: {diff.coeff(k)}"
    print(f"[{name}] Weierstrass equation verified to q^{hi - 1}.")
    print(f"  x = {[str(x.coeff(k)) for k in range(-2, 6)]}")
    print(f"  y = {[str(y.coeff(k)) for k in range(-3, 5)]}")

    # Check denominators of x and y are pure integers (even stronger than Z[1/2]!)
    for label, s in [("x", x), ("y", y)]:
        for k in range(s.val, s.prec()):
            assert s.coeff(k).denominator == 1, f"{name}: non-integer {label}[{k}] = {s.coeff(k)}"

    # 2. Fricke action via gFricke = G - 2*delta*W, hFricke = F*theta(gFricke) - gFricke*theta(F)
    gF = G - (2 * delta) * W
    hF = F * gF.theta() - gF * F.theta()
    x_fr = gF / F
    y_fr = (-2 * hF / (F.pow(2) * phi) - a1 * x_fr - a3) / 2

    # Check limit at i*infty equals T0
    assert x_fr.val >= 0 and x_fr.coeff(0) == Fraction(T0[0]), (
        f"{name}: x_fr(infty) = {x_fr.coeff(0)} != {T0[0]}"
    )
    assert y_fr.val >= 0 and y_fr.coeff(0) == Fraction(T0[1]), (
        f"{name}: y_fr(infty) = {y_fr.coeff(0)} != {T0[1]}"
    )
    for label, s in [("x o w_N", x_fr), ("y o w_N", y_fr)]:
        for k in range(s.val, s.prec()):
            assert s.coeff(k).denominator == 1, (
                f"{name}: non-integer {label}[{k}] = {s.coeff(k)}"
            )

    # Check T0 is on curve and has exact order order_T0
    tx, ty = Fraction(T0[0]), Fraction(T0[1])
    assert ty * ty + a1 * tx * ty + a3 * ty == tx**3 + a2 * tx**2 + a4 * tx + a6
    cur = None
    for m in range(1, order_T0):
        cur = ec_add_rat(curve, cur, (tx, ty))
        assert cur is not None, f"{name}: T0 has order < {order_T0}"
    cur = ec_add_rat(curve, cur, (tx, ty))
    assert cur is None, f"{name}: {order_T0} * T0 != O"
    print(f"[{name}] T0 = {T0} has exact order {order_T0}.")

    # 3. Check P(w_N tau) = -P(tau) + T0 on Laurent q-expansions!
    negP = ec_neg(curve, (x, y))
    x_rhs, y_rhs = ec_add_lser(curve, negP, T0)
    hi_x = min(x_fr.prec(), x_rhs.prec())
    hi_y = min(y_fr.prec(), y_rhs.prec())
    assert hi_x >= 18 and hi_y >= 18
    for k in range(min(x_fr.val, x_rhs.val), hi_x):
        assert x_fr.coeff(k) == x_rhs.coeff(k), (
            f"{name}: x_fr != (-P + T0).x at q^{k}: {x_fr.coeff(k)} vs {x_rhs.coeff(k)}"
        )
    for k in range(min(y_fr.val, y_rhs.val), hi_y):
        assert y_fr.coeff(k) == y_rhs.coeff(k), (
            f"{name}: y_fr != (-P + T0).y at q^{k}: {y_fr.coeff(k)} vs {y_rhs.coeff(k)}"
        )
    print(
        f"[{name}] P(w_N tau) = -P(tau) + T0 verified identically to q^{hi_x - 1} (x) and q^{hi_y - 1} (y)!"
    )
    print(f"  x o w_N = {[str(x_fr.coeff(k)) for k in range(0, 6)]}")
    print(f"  y o w_N = {[str(y_fr.coeff(k)) for k in range(0, 6)]}")


if __name__ == "__main__":
    check_fricke_isometry("19a1", G19_B, A19_B)
    check_fricke_isometry("17a1", G17_B, A17_B)
    check_curve(
        "19a1",
        SH19_A,
        SH19_B,
        (-1, -4, 2, -2, 4, -36, -59),
        (0, 1, 1, -9, -15),
        (5, -10),
        3,
    )
    check_curve(
        "17a1",
        SH17_A,
        SH17_B,
        (0, -5, 2, -2, -3, -2, -55),
        (1, -1, 1, -1, -14),
        (7, -21),
        4,
    )
    print("ALL T005 EXACT CHECKS PASSED.")
