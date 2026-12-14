#!/usr/bin/env python3
"""Recompute every number quoted in paper.tex and assert it.

Run:  python scripts/check_tables.py        (needs numpy and mpmath)

Nothing here is a proof. The statements are proved in Lean; this script is an
independent recomputation of the tables, the finite identities and, in
floating point, the central-value ratio of Theorem 4.
"""
import itertools
import math
from collections import defaultdict
from fractions import Fraction

import mpmath as mp
import numpy as np

checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


# ---------------------------------------------------------------- Gram matrices
R1 = np.array([[2, -1, 1, 1], [-1, 2, -1, -1], [1, -1, 22, -10], [1, -1, -10, 22]])
R2 = np.array([[2, -1, -1, 0], [-1, 6, 1, 1], [-1, 1, 18, 3], [0, 1, 3, 6]])
I12 = np.array([[6, 3, 0, -2], [3, 6, -2, 0], [0, -2, 8, -4], [-2, 0, -4, 8]])
GC = np.array([[2, 1, 0, 1], [1, 8, 1, 4], [0, 1, 10, -2], [1, 4, -2, 12]])
GD = np.array([[4, -1, -1, 0], [-1, 4, 2, 1], [-1, 2, 6, -2], [0, 1, -2, 20]])
GRAMS = {"R1": R1, "R2": R2, "I12": I12, "C": GC, "D": GD}

for name, G in GRAMS.items():
    ok((G == G.T).all() and all(G[i, i] % 2 == 0 for i in range(4)), f"{name} even symmetric")
    ok(np.linalg.eigvalsh(G)[0] > 0, f"{name} positive definite")
for name in ("R1", "R2", "I12"):
    ok(round(np.linalg.det(GRAMS[name])) == 1024, f"det {name} = 32^2")
for name in ("C", "D"):
    ok(round(np.linalg.det(GRAMS[name])) == 1369, f"det {name} = 37^2")

MAXNORM = 112  # vectors x with x^T G x <= MAXNORM are enumerated


def shells(G, bound):
    lam = np.linalg.eigvalsh(G)[0]
    r = int(math.sqrt(bound / lam)) + 1
    rng = np.arange(-r, r + 1)
    X = np.array(np.meshgrid(rng, rng, rng, rng, indexing="ij")).reshape(4, -1).T
    q = np.einsum("ij,jk,ik->i", X, G, X)
    out = defaultdict(list)
    for x, v in zip(X[q <= bound], q[q <= bound]):
        out[int(v)].append(x)
    return out


V = {name: shells(G, MAXNORM) for name, G in GRAMS.items()}


def r1(name, m):
    """Number of x with x^T G x = m."""
    return len(V[name].get(m, []))


def r2(name, T):
    """Number of pairs (x1, x2) with Gram matrix T."""
    a, b, c = T[0][0], T[0][1], T[1][1]
    assert max(a, c) <= MAXNORM
    A = np.array(V[name].get(a, [])).reshape(-1, 4)
    B = np.array(V[name].get(c, [])).reshape(-1, 4)
    if len(A) == 0 or len(B) == 0:
        return 0
    return int(((A @ GRAMS[name] @ B.T) == b).sum())


def tred(D):
    b = abs(D) % 2
    return [[2, b], [b, (abs(D) + b * b) // 2]]


# ------------------------------------------------- unit counts and short vectors
ok([r1("R1", 2), r1("R2", 2), r1("I12", 2)] == [6, 2, 0], "norm-1 elements at level 32")
ok([r1("C", 2), r1("D", 2), r1("C", 4)] == [2, 0, 0], "short vectors at level 37")

# ------------------------------------------------------------- degree-one thetas
NQ = 40  # q-expansion precision for degree one


def theta(name):
    return [1 if m == 0 else r1(name, 2 * m) for m in range(NQ + 1)]


def eta_product(terms, n):
    """q-expansion of prod_m prod_(d,e) (1 - q^(d m))^e, without the q^(1/24) factors."""
    s = [0] * (n + 1)
    s[0] = 1
    for d, e in terms:
        for m in range(1, n // d + 1):
            for _ in range(e):
                for k in range(n, d * m - 1, -1):
                    s[k] -= s[k - d * m]
    return s


f32 = [0] + eta_product([(4, 2), (8, 2)], 12000)[:-1]  # eta(4z)^2 eta(8z)^2 = q prod(...)
t1, t2, t12 = theta("R1"), theta("R2"), theta("I12")
ok(all(3 * t2[m] == t1[m] + 2 * t12[m] for m in range(NQ + 1)), "3 theta_R2 = theta_R1 + 2 theta_I12")
ok(all(t1[m] - t12[m] == 6 * f32[m] for m in range(NQ + 1)), "(theta_R1 - theta_I12)/6 = f32")

# Gaussian description of f32: sum of alpha over alpha = 1 mod (2+2i).
gauss = [0] * 201
for x in range(-16, 17):
    for y in range(-16, 17):
        n = x * x + y * y
        if 0 < n <= 200 and (x - 1 + y) % 4 == 0 and (y - x + 1) % 4 == 0:
            gauss[n] += x  # the imaginary parts cancel in conjugate pairs
ok(gauss == f32[:201], "f32 = sum over primary Gaussian integers")

# ------------------------------------------------ Tunnell's weight-3/2 series g1
NT = 400
g = [0] + eta_product([(8, 1), (16, 1)], NT)[:-1]  # eta(8z) eta(16z) = q prod(...)
th2 = [0] * (NT + 1)
for k in range(-20, 21):
    if 2 * k * k <= NT:
        th2[2 * k * k] += 1
g1 = [sum(g[i] * th2[n - i] for i in range(n + 1)) for n in range(NT + 1)]


def ternary(n, c):
    cnt = 0
    r = math.isqrt(n) + 1
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            t = n - x * x - 2 * y * y
            if t >= 0 and t % c == 0:
                z = math.isqrt(t // c)
                if z * z * c == t:
                    cnt += 1 if z == 0 else 2
    return cnt


def A(n):
    return ternary(n, 8)


def B(n):
    return ternary(n, 32)


ok(all(2 * g1[n] == 2 * B(n) - A(n) for n in range(1, NT + 1, 2)), "2 c_n = 2B(n) - A(n), n odd")


def squarefree(n):
    return all(n % (p * p) for p in range(2, math.isqrt(n) + 1))


# ----------------------------------------------- Table 1 and the level-32 relations
table1 = {3: (4, 4, 2, 0, 2), 11: (12, 4, 0, 2, -2), 19: (12, 4, 0, 2, -2),
          219: (48, 24, 6, 6, 0), 27: (16, 8, 2, 2, 0)}
for n in range(3, 220, 8):
    T = tred(-n)
    reps = [r2(k, T) for k in ("R1", "R2", "I12")]
    ok(reps[0] % 6 == 0 and reps[1] % 2 == 0 and reps[2] == 0, f"unit factorisation at n={n}")
    e1, e2 = reps[0] // 6, reps[1] // 2
    a32 = Fraction(reps[0] - 3 * reps[1] + 2 * reps[2], 6)
    ok(a32 == e1 - e2, f"a32(T_red(-{n})) = e1 - e2")
    ok(A(n) == 2 * e1 + 6 * e2 and B(n) == 2 * e1 + 2 * e2, f"A, B against e1, e2 at n={n}")
    ok(n > NT or g1[n] == e1 - e2, f"c_n = e1 - e2 at n={n}")
    r3 = sum(1 for x in range(-15, 16) for y in range(-15, 16) for z in range(-15, 16)
             if x * x + y * y + z * z == n)
    ok(r3 == 2 * A(n), f"r_3(n) = 2 A(n) at n={n}")
    if n in table1:
        ok((A(n), B(n), e1, e2, e1 - e2) == table1[n], f"Table 1 row n={n}")
ok(Fraction(r2("R1", [[2, 1], [1, 2]]) - 3 * r2("R2", [[2, 1], [1, 2]]) + 2 * r2("I12", [[2, 1], [1, 2]]), 6) == 2,
   "a32([[2,1],[1,2]]) = 2")
ok(Fraction(55, 4) ** 2 + Fraction(1752, 55) ** 2 == Fraction(7633, 220) ** 2
   and Fraction(55, 4) * Fraction(1752, 55) / 2 == 219, "right triangle of area 219")

# ---------------------------- central values in floating point (Theorem 4, numerically)
mp.mp.dps = 30


def jacobi(a, n):
    a %= n
    t = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


def central_value(n):
    """L(E_n, 1) for squarefree n = 3 mod 8: conductor 32 n^2, root number +1."""
    sqN = mp.sqrt(32) * n
    M = int(sqN * 50 / (2 * mp.pi)) + 10
    assert M < len(f32)
    return 2 * mp.fsum(jacobi(m, n) * f32[m] / mp.mpf(m) * mp.exp(-2 * mp.pi * m / sqN)
                       for m in range(1, M + 1) if f32[m])


ok(f32[1:18] == [1, 0, 0, 0, -2, 0, 0, 0, -3, 0, 0, 0, 6, 0, 0, 0, 2], "first coefficients of f32")
L3 = central_value(3)
ok(abs(L3) > 1, "L(E_3, 1) is not zero")
TWISTS = [m for m in range(11, 220, 8) if squarefree(m)]
ok(len(TWISTS) == 22, "22 squarefree n = 3 mod 8 with 11 <= n <= 219")
ok(abs(L3 - mp.mpf("1.51384563480")) < mp.mpf(10) ** -11, "L(E_3, 1)")
for n in TWISTS:
    ratio = mp.sqrt(n) * central_value(n) / (mp.sqrt(3) * L3)
    ok(abs(ratio - mp.mpf(2 * B(n) - A(n)) ** 2 / 16) < mp.mpf(10) ** -15, f"central-value ratio at n={n}")

# ------------------------------------------------------------------- level 37


def reduced_forms(D):
    """Gauss-reduced positive definite even 2x2 matrices [[2a, b], [b, 2c]], b^2 - 4ac = D."""
    out = []
    for a in range(1, math.isqrt(abs(D) // 3) + 2):
        for b in range(-a, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a or b == -a or (a == c and b < 0):
                continue
            out.append([[2 * a, b], [b, 2 * c]])
    return out


def w(T):
    a, b, c = T[0][0] // 2, T[0][1], T[1][1] // 2
    if a == c and b == 0:
        return 4
    if a == b == c:
        return 6
    return 2


def a37(T):
    return Fraction(r2("C", T) - r2("D", T), 2)


HEEGNER = [-3, -4, -7, -8, -11, -19, -43, -67, -163]
singletons = [D for D in range(-200, 0) if len(reduced_forms(D)) == 1]
ok(singletons == sorted(HEEGNER), "singleton reduced sets for |D| <= 200 are the nine Heegner D")
for D in HEEGNER:
    ok(r2("C", tred(D)) == 0 and r2("D", tred(D)) == 0, f"both counts vanish at D={D}")

termwise_nonzero = 0
for D in range(-100, 0):
    forms = reduced_forms(D)
    ok(sum(a37(T) / w(T) for T in forms) == 0, f"orbital sum vanishes at D={D}")
    termwise_nonzero += any(a37(T) != 0 for T in forms)
ok(termwise_nonzero > 0, "the vanishing is not termwise")

f15 = reduced_forms(-15)
ok(sorted(map(str, f15)) == sorted(map(str, [[[2, 1], [1, 8]], [[4, 1], [1, 4]]])), "Red(-15)")
T0, T1 = [[2, 1], [1, 8]], [[4, 1], [1, 4]]
ok([r2("C", T0), r2("D", T0), r2("C", T1), r2("D", T1)] == [4, 0, 0, 4], "Table 2, D = -15")
ok(a37(T0) / w(T0) - a37(T1) / w(T1) == 2, "character sum at D = -15")
f23 = reduced_forms(-23)
U0, U1, U2 = [[2, 1], [1, 12]], [[4, 1], [1, 6]], [[4, -1], [-1, 6]]
ok(sorted(map(str, f23)) == sorted(map(str, [U0, U1, U2])), "Red(-23)")
ok([r2("C", U0), r2("D", U0), r2("C", U1), r2("D", U1), r2("C", U2), r2("D", U2)] == [4, 0, 0, 2, 0, 2],
   "Table 2, D = -23")
# with 1 + omega + omega^2 = 0 and equal weights on U1, U2: x0 + (omega + omega^2) x1 = x0 - x1
ok(a37(U0) / w(U0) - a37(U1) / w(U1) == Fraction(3, 2) and a37(U1) == a37(U2), "character sum at D = -23")

# ---------------------------------------------------------------- Klein quadric
IDX = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def wedge2(G):
    return np.array([[G[a, c] * G[b, d] - G[a, d] * G[b, c] for (c, d) in IDX] for (a, b) in IDX])


def plucker(X):
    return np.array([X[0][a] * X[1][b] - X[0][b] * X[1][a] for (a, b) in IDX])


# kappa(p01, p02, p03, p12, p13, p23) = (p01, p03, -p13, p02, -p12, p23)
K = np.zeros((6, 6), dtype=int)
K[0, 0] = 1; K[1, 2] = 1; K[2, 4] = -1; K[3, 1] = 1; K[4, 3] = -1; K[5, 5] = 1
PF = np.zeros((6, 6), dtype=int)  # pf(p) = p01 p23 - p02 p13 + p03 p12 = p^T PF p / 2
PF[0, 5] = PF[5, 0] = 1; PF[1, 4] = PF[4, 1] = -1; PF[2, 3] = PF[3, 2] = 1
ok(round(np.linalg.det(K)) == -1, "det kappa = -1")
ok((np.linalg.matrix_power(K, 4) == np.eye(6)).all() and not (np.linalg.matrix_power(K, 2) == np.eye(6)).all(),
   "kappa has order 4")
ok((K.T @ PF @ K == PF).all(), "kappa preserves the Pfaffian form")
ok((K.T @ wedge2(GD) @ K == wedge2(GC)).all(), "kappa^T Lambda^2(G_D) kappa = Lambda^2(G_C)")
rng = np.random.default_rng(0)
for _ in range(200):
    X = rng.integers(-5, 6, size=(2, 4))
    p = plucker(X)
    ok(p @ PF @ p == 0, "Pluecker vectors lie on the Klein quadric")
    for G in (GC, GD, R1):
        ok(round(np.linalg.det(X @ G @ X.T)) == p @ wedge2(G) @ p, "Cauchy-Binet")

# ------------------------------------------------- duality (Proposition 15 of the paper)
# The Hodge star on Lambda^2 Z^4: (p01, p02, p03, p12, p13, p23) -> (p23, -p13, p12, p03, -p02, p01).
STAR = PF
ok(round(np.linalg.det(STAR)) == -1 and (STAR.T @ PF @ STAR == PF).all(), "star is improper and preserves pf")


def rescaled_dual(G, N):
    adj = np.rint(np.linalg.inv(G) * np.linalg.det(G)).astype(int)
    d = round(np.linalg.det(G))
    ok(d == N * N and (adj * N % d == 0).all(), "N G^{-1} is integral")
    return adj * N // d


for name, N in (("R1", 32), ("R2", 32), ("I12", 32), ("C", 37), ("D", 37)):
    G = GRAMS[name]
    H = rescaled_dual(G, N)
    ok(all(H[i, i] % 2 == 0 for i in range(4)), f"N G^-1 is even for {name}")
    ok((STAR @ wedge2(G) @ STAR == wedge2(H)).all(), f"Lambda^2(N G^-1) = star Lambda^2(G) star for {name}")

# G_D is the rescaled dual of G_C, through the signed permutation g.
g = np.array([[0, 0, 0, -1], [0, 0, -1, 0], [-1, 0, 0, 0], [0, 1, 0, 0]])
ok(round(np.linalg.det(g)) == 1 and (g.T @ rescaled_dual(GC, 37) @ g == GD).all(), "G_D = g^T (37 G_C^-1) g")
ok((-np.rint(np.linalg.inv(wedge2(g))).astype(int) @ STAR == K).all(), "kappa = -(Lambda^2 g)^-1 star")
ok(r1("C", 74) == 0, "37 is not a reduced norm from the order of G_C")


def isometry(H, G):
    """An integer matrix h with h^T H h = G, found by backtracking over short vectors of H."""
    sh = shells(H, int(max(np.diag(G))))
    cols = []

    def rec(i):
        if i == 4:
            return True
        for v in sh.get(int(G[i, i]), []):
            if all(int(cols[j] @ H @ v) == G[j, i] for j in range(i)):
                cols.append(v)
                if rec(i + 1):
                    return True
                cols.pop()
        return False

    return np.array(cols).T if rec(0) else None


# At level 32 each of the three lattices is isometric to its rescaled dual; at level 37 the
# dual exchanges G_C and G_D, and G_C is not isometric to its dual.
for name in ("R1", "R2", "I12"):
    G = GRAMS[name]
    h = isometry(rescaled_dual(G, 32), G)
    ok(h is not None and abs(round(np.linalg.det(h))) == 1 and (h.T @ rescaled_dual(G, 32) @ h == G).all(),
       f"{name} is isometric to its rescaled dual")
ok(isometry(rescaled_dual(GC, 37), GD) is not None, "the dual of G_C is isometric to G_D")
ok(isometry(rescaled_dual(GD, 37), GC) is not None, "the dual of G_D is isometric to G_C")
ok(isometry(rescaled_dual(GC, 37), GC) is None, "G_C is not isometric to its dual")

print(f"all {checks} checks passed")
