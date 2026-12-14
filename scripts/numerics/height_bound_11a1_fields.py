"""Certificates for the non-divisibility of the minus parts of the Heegner points of 11a1 over
Q(sqrt(-19)) and Q(sqrt(-43)).

Witness for tau-track/TauTrack/Index11/{MinusPartFields, HeightBoundFields, IntegralPointsNeg19,
IntegralPointsNeg43, IntegralPointsNeg172, AllPrimesNeg19, AllPrimesNeg43}.lean. Exact
integer/rational arithmetic; every claim is asserted.

Models, for D = -19, -43 (D = 1 mod 4):
  W_D  : V^2 = U^3 - 4D U^2 - 160 D^2 U - 1264 D^3            (tau-track `twistModel D`),
  M_D  : y^2 + y = x^3 - D x^2 - 10 D^2 x - (79 D^3 + 1)/4      (minimal; U = 4x, V = 8y + 4),
  W_4D : the same as W_D with (U, V) -> (4U, 8V)               (`twistModel (4 D)`; U = 16x).

1. The minus part T_D of the Heegner point (heegner_level11_fields.py) is 2 G_D:
     G_-19 = (-171, -3971) on W_-19,   G_-43 = (-2967/4, -20339/8) on W_-43
   (= (-2967, -20339) on W_-172).
2. Torsion: #W_D(F_3) = 3 and #W_D(F_5) = 5 (D = -19), 7 (D = -43): 3*3 and 5*5, 5*7 coprime.
3. Duplication forms of M_D, F(a,b) = a^4 - b4 a^2 b^2 - 2 b6 a b^3 - b8 b^4 and
   G(a,b) = b (4 a^3 + b2 a^2 b + 2 b4 a b^2 + b6 b^3):
   * cofactors with A F + B G = eps a^7, A' F + B' G = eps b^7, eps = 11^5 |D|^6;
   * n, sp with n F - a^4 - b^4 >= 0 for a <= 0 and a >= sp b, n G - a^4 - b^4 >= 0 for
     0 <= a <= sp b (b > 0), by nonnegative-coefficient forms;
   * K = max of the sums of |coefficients| of F and of G;
   * B = floor((H(2G)^3 K (n eps)^16)^(1/48)): if m R = G with m >= 2 then H(x_M(R)) <= B.
4. Sieve (the twenty moduli of Index11/IntegralPoints.lean): the integers A in the stated range
   at which the cubic of the model is a square modulo all moduli, each a true square:
     W_-19 on [lo, 4 B_19]:  {-171};   W_-43 on [lo, B_43]: none;   W_-172 on [lo, B_43]: {-2967}.
   (The Lean files sieve the odd integers only for W_-43 and W_-172; the even residues of the
   x-coordinate on W_-172 are excluded 2-adically, see AllPrimesNeg43.lean.)
Run: ~/Math/.venv/bin/python height_bound_11a1_fields.py
"""
from fractions import Fraction as Fr
from math import comb, gcd, isqrt

from sympy import factorint, integer_nthroot

MODS = [64, 63, 65, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]


# --- models ---
def W(D):
    return (0, -4 * D, 0, -160 * D * D, -1264 * D ** 3)


def Mn(D):
    assert (79 * D ** 3 + 1) % 4 == 0
    return (0, -D, 1, -10 * D * D, -(79 * D ** 3 + 1) // 4)


def binv(a1, a2, a3, a4, a6):
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return b2, b4, b6, b8


def disc(m):
    b2, b4, b6, b8 = binv(*m)
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


# --- group law over Q (general Weierstrass model) ---
def on(m, P):
    a1, a2, a3, a4, a6 = m
    x, y = P
    return y * y + a1 * x * y + a3 * y == x ** 3 + a2 * x * x + a4 * x + a6


def add(m, P, Q):
    a1, a2, a3, a4, a6 = m
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 + a1 * x2 + a3 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam + a1 * lam - a2 - x1 - x2
    y3 = -(lam * (x3 - x1) + y1) - a1 * x3 - a3
    return (x3, y3), lam


def count(m, p):
    a1, a2, a3, a4, a6 = m
    return 1 + sum(1 for x in range(p) for y in range(p)
                   if (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0)


# --- duplication forms: lists of coefficients of a^(4-i) b^i ---
def FG(m):
    b2, b4, b6, b8 = binv(*m)
    return [1, 0, -b4, -2 * b6, -b8], [0, 4, b2, 2 * b4, b6]


def polymul(P, Q):
    out = [0] * (len(P) + len(Q) - 1)
    for i, x in enumerate(P):
        for j, y in enumerate(Q):
            out[i + j] += x * y
    return out


def solve_rat(cols, rhs):
    n = len(rhs)
    M = [[Fr(cols[j][i]) for j in range(n)] + [Fr(rhs[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                M[r] = [v - M[r][c] * w for v, w in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def cofactors(m):
    """eps and cubic forms (A, B), (A', B') with A F + B G = eps a^7, A' F + B' G = eps b^7."""
    F, G = FG(m)
    unit = lambda i: [1 if j == i else 0 for j in range(4)]
    cols = [polymul(unit(i), F) for i in range(4)] + [polymul(unit(i), G) for i in range(4)]
    sol = {}
    for name, idx in (('a', 0), ('b', 7)):
        z = solve_rat(cols, [1 if i == idx else 0 for i in range(8)])
        e = 1
        for v in z:
            e = e * v.denominator // gcd(e, v.denominator)
        sol[name] = (e, z)
    eps = sol['a'][0] * sol['b'][0] // gcd(sol['a'][0], sol['b'][0])
    out = {}
    for name in 'ab':
        z = [int(v * eps) for v in sol[name][1]]
        A, B = z[:4], z[4:]
        tgt = [0] * 8
        tgt[0 if name == 'a' else 7] = eps
        assert [x + y for x, y in zip(polymul(A, F), polymul(B, G))] == tgt
        out[name] = (A, B)
    return eps, out


def sub_neg(Q):          # a = -s: coefficients of s^(4-i) b^i
    return [Q[i] * (-1) ** (4 - i) for i in range(5)]


def sub_shift(Q, sp):    # a = s + sp b: coefficients of s^(4-j) b^j
    out = [0] * 5
    for i in range(5):
        for k in range(5 - i):
            out[i + k] += Q[i] * comb(4 - i, k) * sp ** k
    return out


def sub_mid(Q, sp):      # a = s, sp b = s + t, times sp^4: coefficients of s^(4-j) t^j
    out = [0] * 5
    for i in range(5):
        for k in range(i + 1):
            out[k] += Q[i] * comb(i, k) * sp ** (4 - i)
    return out


def arch(m, n, sp):
    F, G = FG(m)
    QF = [n * c for c in F]
    QG = [n * c for c in G]
    for Q in (QF, QG):
        Q[0] -= 1
        Q[4] -= 1
    P1, P2, P3 = sub_neg(QF), sub_mid(QG, sp), sub_shift(QF, sp)
    return all(c >= 0 for c in P1 + P2 + P3), P1, P2, P3


def search(m, nmax=400, spmax=20000):
    for n in range(2, nmax):
        if not all(c >= 0 for c in arch(m, n, 1)[1]):
            continue
        for sp in range(1, spmax):
            if arch(m, n, sp)[0]:
                return n, sp
    raise ValueError


# --- sieve ---
def mask(q):
    r = 0
    for i in range(q):
        r |= 1 << (i * i % q)
    return r


MASKS = {q: mask(q) for q in MODS}


def survivors(a2, a4, a6, lo, hi):
    out = []
    for x in range(lo, hi + 1):
        v = ((x + a2) * x + a4) * x + a6
        if all((MASKS[q] >> (v % q)) & 1 for q in MODS):
            assert v >= 0 and isqrt(v) ** 2 == v, (x, v)
            out.append(x)
    return out


def lower_end(a2, a4, a6):
    """The least integer lo with cubic(lo) >= 0 (the cubic is negative below it)."""
    f = lambda x: ((x + a2) * x + a4) * x + a6
    lo = 0
    while f(lo - 1) >= 0 or f(lo) < 0:
        lo -= 1
    assert all(f(x) < 0 for x in range(lo - 100000, lo))
    return lo


def neg_below(a2, a4, a6, lo):
    """Coefficients c with cubic(lo - 1 - t) = -(t^3 + c2 t^2 + c1 t + c0), all positive."""
    x0 = lo - 1
    c2 = -(3 * x0 + a2)
    c1 = 3 * x0 * x0 + 2 * a2 * x0 + a4
    c0 = -(x0 ** 3 + a2 * x0 * x0 + a4 * x0 + a6)
    assert c2 > 0 and c1 > 0 and c0 > 0
    return c2, c1, c0


DATA = {  # D: (T on W_D, G on W_D)
    -19: ((Fr(1065, 4), Fr(33517, 8)), (Fr(-171), Fr(-3971))),
    -43: ((Fr(769209, 16), Fr(675794317, 64)), (Fr(-2967, 4), Fr(-20339, 8))),
}


def constants(D):
    m = Mn(D)
    F, G = FG(m)
    eps, co = cofactors(m)
    n, sp = search(m)
    K = max(sum(abs(c) for c in F), sum(abs(c) for c in G))
    T = DATA[D][0]
    H2G = max(abs((T[0] / 4).numerator), (T[0] / 4).denominator)
    N = H2G ** 3 * K * (n * eps) ** 16
    B, _ = integer_nthroot(N, 48)
    assert B ** 48 <= N < (B + 1) ** 48
    return dict(m=m, F=F, G=G, eps=eps, co=co, n=n, sp=sp, K=K, H2G=H2G, B=B, arch=arch(m, n, sp))


if __name__ == "__main__":
    for D in (-19, -43):
        T, Gp = DATA[D]
        w = W(D)
        print("=" * 20, "D =", D)
        # 1. G, 2G = T
        assert on(w, T) and on(w, Gp)
        dbl, lam = add(w, Gp, Gp)
        assert dbl == T
        print("G =", Gp, " 2G = T =", T, " tangent slope", lam)
        # models
        m = Mn(D)
        assert disc(m) == -11 ** 5 * D ** 6 and disc(w) == -11 ** 5 * (4 * D) ** 6
        gm = (Gp[0] / 4, (Gp[1] - 4) / 8)
        assert on(m, gm)
        print("M_D =", m, " G on M_D:", gm, " 2G on M_D: x =", T[0] / 4)
        # 2. torsion
        c3, c5 = count(w, 3), count(w, 5)
        assert gcd(3 * c3, 5 * c5) == 1
        print("#W_D(F_3) =", c3, " #W_D(F_5) =", c5)
        # 3. height constants on M_D
        c = constants(D)
        assert c["eps"] == 11 ** 5 * abs(D) ** 6
        print("F =", c["F"], " G =", c["G"])
        print("eps =", c["eps"], factorint(c["eps"]), " n =", c["n"], " split =", c["sp"],
              " K =", c["K"])
        for name in "ab":
            print(f"  eps*{name}^7: A =", c["co"][name][0], " B =", c["co"][name][1])
        ok, P1, P2, P3 = c["arch"]
        assert ok
        print("  a = -s:", P1, "\n  a = s, sp b = s + t:", P2, "\n  a = s + sp b:", P3)
        print("H(2G) =", c["H2G"], " B =", c["B"])
        B = c["B"]
        # 4. sieves
        a2, a4, a6 = w[1], w[3], w[4]
        loW = lower_end(a2, a4, a6)
        if D == -19:
            hi = 4 * B
            s = survivors(a2, a4, a6, loW, hi)
            print("W_D cubic, squares on", (loW, hi), ":", s, " negative below:",
                  neg_below(a2, a4, a6, loW))
            assert s == [-171]
        else:
            s = survivors(a2, a4, a6, loW, B)
            print("W_D cubic, squares on", (loW, B), ":", s, " negative below:",
                  neg_below(a2, a4, a6, loW))
            assert s == []
            w4 = W(4 * D)
            b2_, b4_, b6_ = w4[1], w4[3], w4[4]
            loW4 = lower_end(b2_, b4_, b6_)
            s = survivors(b2_, b4_, b6_, loW4, B)
            print("W_4D cubic, squares on", (loW4, B), ":", s, " negative below:",
                  neg_below(b2_, b4_, b6_, loW4))
            assert s == [-2967]
            # the 2-adic cases for an integral point (A, Y) of W_4D
            f4 = lambda x: ((x + b2_) * x + b4_) * x + b6_
            assert all(f4(A) % 16 == 8 for A in range(2, 4000, 4))          # A = 2 mod 4
            assert all(f4(A) % 1024 == 512 for A in range(8, 40000, 16))    # A = 8 mod 16
            assert all(f4(A) % 8192 == 5120 for A in range(0, 400000, 16))  # A = 0 mod 16
            fw = lambda x: ((x + a2) * x + a4) * x + a6
            assert all(f4(4 * A) == 64 * fw(A) for A in range(-50, 50))
    print("OK")
