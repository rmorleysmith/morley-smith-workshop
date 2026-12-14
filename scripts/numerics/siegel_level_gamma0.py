"""Checks for TauTrack/SiegelLevel: the theta series of degree n on Gamma_0^(n)(N).

Exact part (integers and fractions.Fraction, asserted):

 1. Products of the generators of `SiegelLevel.gens n N` (translations gT S, gU U V, lower translations
    gL (N S), diagonal embeddings dEmb sigma of Gamma_0(N)^n) are symplectic with C = 0 mod N, and det D is
    multiplicative modulo N on them (`detDHom`).
 2. The phase lemma behind `weylH_mv_of_mem_Gamma0`: for gamma = (A B; C D) in Gamma_0^(n)(N), a lattice of
    level dividing N with Gram matrix G, and p in (L^dual)^n: C p lies in L^n and <A p, C p> is an even integer.
    Hence W(A p, C p) = W(A p, 0) with no phase.
 3. `weilTSiegel_eq_id_of_dvd`: for S symmetric, sum_ij N S_ij <p_i, p_j> is an even integer on (L^dual)^n.
 4. The clearing step `reachN_clear_one` of the generation theorem: a transvection, two elements of Gamma_0(N)
    embedded at k and at l, and the inverse transvection send (a, c) with a_k = 0, c_l = 0, gcd(a_l, N) = 1,
    N | c_k to (a with a_l replaced by gcd(a_l, c_k), c with c_k = 0).

Floating part (printed, not asserted): for L = Z^2 with Gram [[2, 1], [1, 6]] (level 11, rank 2, k = 1,
chi_L = (./11)) and gamma in Gamma_0^(2)(11), the residual of
    Theta(gamma Z) = chi_L(det D) det(C Z + D) Theta(Z)        (`siegelTheta_smul_eq_nebentypus`).

Run: ~/Math/.venv/bin/python scripts/numerics/siegel_level_gamma0.py
"""
import random
from fractions import Fraction
from math import gcd

random.seed(20261214)


# ---------- integer matrices ----------
def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def zeros(n):
    return [[0] * n for _ in range(n)]


def blocks(A, B, C, D):
    n = len(A)
    return [A[i] + B[i] for i in range(n)] + [C[i] + D[i] for i in range(n)]


def split(M):
    n = len(M) // 2
    return ([r[:n] for r in M[:n]], [r[n:] for r in M[:n]], [r[:n] for r in M[n:]], [r[n:] for r in M[n:]])


def det(M):
    M = [[Fraction(x) for x in r] for r in M]
    n, d = len(M), Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None:
            return 0
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    assert d.denominator == 1
    return int(d)


def is_symplectic(M):
    n = len(M) // 2
    J = blocks(zeros(n), [[-x for x in r] for r in ident(n)], ident(n), zeros(n))
    return mat_mul(mat_mul(transpose(M), J), M) == J


def rand_sym(n, r=3):
    S = zeros(n)
    for i in range(n):
        for j in range(i, n):
            S[i][j] = S[j][i] = random.randint(-r, r)
    return S


def rand_unimodular(n):
    U = ident(n)
    for _ in range(6):
        i, j = random.sample(range(n), 2) if n > 1 else (0, 0)
        if i != j:
            E = ident(n)
            E[i][j] = random.randint(-2, 2)
            U = mat_mul(U, E)
    if random.random() < 0.5:
        U[0] = [-x for x in U[0]]
    return U


def inv_unimodular(U):
    n = len(U)
    A = [[Fraction(x) for x in U[i]] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0)
        A[i], A[p] = A[p], A[i]
        A[i] = [x / A[i][i] for x in A[i]]
        for r in range(n):
            if r != i:
                A[r] = [x - A[r][i] * y for x, y in zip(A[r], A[i])]
    V = [[x for x in r[n:]] for r in A]
    assert all(x.denominator == 1 for r in V for x in r)
    return [[int(x) for x in r] for r in V]


def gT(S):
    n = len(S)
    return blocks(ident(n), S, zeros(n), ident(n))


def gU(U):
    n = len(U)
    return blocks(U, zeros(n), zeros(n), transpose(inv_unimodular(U)))


def gL(S):
    n = len(S)
    return blocks(ident(n), zeros(n), S, ident(n))


def rand_gamma0_sl2(N):
    """A random element (a b; c d) of Gamma_0(N)."""
    while True:
        c = N * random.randint(-3, 3)
        d = random.randint(-9, 9)
        if gcd(c, d) == 1:
            break
    # a d - b c = 1
    g, x, y = ext_gcd(d, -c)
    a, b = x * g, y * g  # g = +-1
    assert a * d - b * c == 1
    t = random.randint(-2, 2)
    return (a + t * c, b + t * d, c, d)


def ext_gcd(a, b):
    if b == 0:
        return (abs(a), (1 if a >= 0 else -1), 0)
    g, x, y = ext_gcd(b, a % b)
    return (g, y, x - (a // b) * y)


def dEmb(sig):
    n = len(sig)
    diag = lambda v: [[v[i] if i == j else 0 for j in range(n)] for i in range(n)]
    return blocks(diag([s[0] for s in sig]), diag([s[1] for s in sig]),
                  diag([s[2] for s in sig]), diag([s[3] for s in sig]))


def rand_generator(n, N):
    t = random.randint(0, 3)
    if t == 0:
        return gT(rand_sym(n))
    if t == 1:
        return gU(rand_unimodular(n))
    if t == 2:
        return gL([[N * x for x in r] for r in rand_sym(n, 2)])
    return dEmb([rand_gamma0_sl2(N) for _ in range(n)])


def rand_gamma0(n, N, length=5):
    M = ident(2 * n)
    for _ in range(length):
        M = mat_mul(M, rand_generator(n, N))
    return M


# ---------- 1. membership and det D ----------
for n, N in [(2, 11), (2, 37), (3, 11), (2, 4), (3, 6)]:
    for _ in range(60):
        g1, g2 = rand_gamma0(n, N), rand_gamma0(n, N)
        for g in (g1, g2):
            assert is_symplectic(g)
            assert all(x % N == 0 for r in split(g)[2] for x in r)
        d1, d2, d12 = det(split(g1)[3]), det(split(g2)[3]), det(split(mat_mul(g1, g2))[3])
        assert (d12 - d1 * d2) % N == 0
        assert gcd(d1, N) == 1

# ---------- 2, 3. the phase lemma ----------
# (Gram matrix G, level N): the binary form of discriminant -11, the quaternary forms gram1 (level 11) and
# gramA-like data are read from the Lean files in the corpus; here two small independent examples.
LATTICES = [
    ([[2, 1], [1, 6]], 11),
    ([[2, 0, 1, 0], [0, 2, 0, 1], [1, 0, 6, 0], [0, 1, 0, 6]], 11),  # gram1 of GrossZagier/Brandt11.lean
    ([[2, 1], [1, 2]], 3),
    ([[2, 0], [0, 2]], 4),
]


def solve(G, m):
    """G^{-1} m over Q."""
    r = len(G)
    A = [[Fraction(x) for x in G[i]] + [Fraction(m[i])] for i in range(r)]
    for i in range(r):
        p = next(q for q in range(i, r) if A[q][i] != 0)
        A[i], A[p] = A[p], A[i]
        A[i] = [x / A[i][i] for x in A[i]]
        for q in range(r):
            if q != i:
                A[q] = [x - A[q][i] * y for x, y in zip(A[q], A[i])]
    return [A[i][r] for i in range(r)]


def inner(G, x, y):
    return sum(x[i] * G[i][j] * y[j] for i in range(len(G)) for j in range(len(G)))


for G, N in LATTICES:
    r = len(G)
    # the level divides N: N <x, x> is even on the dual lattice (checked on the dual basis and sums)
    dual_basis = [solve(G, [int(i == j) for j in range(r)]) for i in range(r)]
    for _ in range(40):
        co = [random.randint(-3, 3) for _ in range(r)]
        x = [sum(co[i] * dual_basis[i][t] for i in range(r)) for t in range(r)]
        v = N * inner(G, x, x)
        assert v.denominator == 1 and v % 2 == 0
    for n in (2, 3):
        for _ in range(40):
            g = rand_gamma0(n, N)
            A, B, C, D = split(g)
            p = []
            for _i in range(n):
                co = [random.randint(-3, 3) for _ in range(r)]
                p.append([sum(co[i] * dual_basis[i][t] for i in range(r)) for t in range(r)])
            mv = lambda M: [[sum(M[i][j] * p[j][t] for j in range(n)) for t in range(r)] for i in range(n)]
            Ap, Cp = mv(A), mv(C)
            assert all(c.denominator == 1 for row in Cp for c in row)            # C p in L^n
            ip = sum(inner(G, Ap[i], Cp[i]) for i in range(n))
            assert ip.denominator == 1 and ip % 2 == 0                           # <A p, C p> in 2Z
            S = rand_sym(n)
            q = sum(N * S[i][j] * inner(G, p[i], p[j]) for i in range(n) for j in range(n))
            assert q.denominator == 1 and q % 2 == 0                             # T(N S) = id


# ---------- 4. the clearing step ----------
def sl2_clear(N, x, y):
    """sigma in Gamma_0(N) with sigma (x, y) = (gcd(x, y), 0), for gcd(x, N) = 1 and N | y."""
    g, A, B = ext_gcd(x, y)
    if g == 0:
        return (1, 0, 0, 1), 0
    xp, yp = x // g, y // g
    assert A * x + B * y == g and yp % N == 0 and A * xp + B * yp == 1
    return (A, B, -yp, xp), g


for N in (4, 11, 12, 37):
    for _ in range(300):
        n = random.randint(2, 4)
        k, l = random.sample(range(n), 2)
        a = [random.randint(-20, 20) for _ in range(n)]
        c = [random.randint(-20, 20) for _ in range(n)]
        a[k], c[l] = 0, 0
        c[k] = N * random.randint(-6, 6)
        if gcd(a[l], N) != 1:
            continue
        a0, c0 = list(a), list(c)
        # transvection: a += a_l e_k, c -= c_k e_l
        a[k] += a[l]
        c[l] -= c[k]
        (s00, s01, s10, s11), g1 = sl2_clear(N, a[k], c[k])
        a[k], c[k] = s00 * a[k] + s01 * c[k], s10 * a[k] + s11 * c[k]
        (t00, t01, t10, t11), g2 = sl2_clear(N, a[l], c[l])
        a[l], c[l] = t00 * a[l] + t01 * c[l], t10 * a[l] + t11 * c[l]
        # inverse transvection: a -= a_l e_k, c += c_k e_l
        a[k] -= a[l]
        c[l] += c[k]
        g = gcd(a0[l], c0[k])
        assert g1 == g and g2 == g and gcd(g, N) == 1
        expect_a, expect_c = list(a0), list(c0)
        expect_a[l], expect_c[k] = g, 0
        assert a == expect_a and c == expect_c

print("exact checks passed")

# ---------- floating residual (printed only) ----------
try:
    import numpy as np
except ImportError:
    np = None

if np is not None:
    G = np.array([[2.0, 1.0], [1.0, 6.0]])
    N, k = 11, 1
    chi = lambda d: 0 if d % 11 == 0 else (1 if pow(d % 11, 5, 11) == 1 else -1)

    def theta(Z, bound=20):
        rng = np.arange(-bound, bound + 1)
        X = np.array(np.meshgrid(rng, rng, rng, rng, indexing="ij")).reshape(4, -1).astype(float)
        x1, x2 = X[:2], X[2:]
        g11 = np.einsum("it,ij,jt->t", x1, G, x1)
        g12 = np.einsum("it,ij,jt->t", x1, G, x2)
        g22 = np.einsum("it,ij,jt->t", x2, G, x2)
        return np.exp(1j * np.pi * (g11 * Z[0, 0] + 2 * g12 * Z[0, 1] + g22 * Z[1, 1])).sum()

    Z = np.array([[0.11 + 0.31j, 0.05 + 0.02j], [0.05 + 0.02j, -0.2 + 0.43j]])
    worst = 0.0
    for sig in ([(6, 1, 11, 2), (1, 0, 0, 1)], [(1, 0, 11, 1), (6, 1, 11, 2)], [(-1, 0, 0, -1), (1, 1, 0, 1)]):
        g = mat_mul(mat_mul(gT([[1, 1], [1, 0]]), dEmb(sig)), gU([[1, 1], [0, 1]]))
        assert is_symplectic(g) and all(x % N == 0 for r in split(g)[2] for x in r)
        A, B, C, D = (np.array(b, dtype=complex) for b in split(g))
        den = C @ Z + D
        gZ = (A @ Z + B) @ np.linalg.inv(den)
        lhs = theta(gZ)
        rhs = chi(det(split(g)[3])) * np.linalg.det(den) ** k * theta(Z)
        res = abs(lhs - rhs) / abs(rhs)
        worst = max(worst, res)
        print("sigma =", sig, " chi(det D) =", chi(det(split(g)[3])), " relative residual =", f"{res:.2e}")
    print("largest relative residual:", f"{worst:.2e}")
