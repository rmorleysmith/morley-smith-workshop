"""Exact arithmetic in the definite quaternion algebra ramified at p and infinity.

Elements of B = (-a, -b)_Q are 4-tuples of Fractions in the basis 1, i, j, k = ij with
i^2 = -a, j^2 = -b.  A lattice is a tuple of four basis elements in row Hermite normal form
(canonical, so lattices can be compared with ==).

Provides: a maximal order (Pizer's bases for p = 3 mod 4 and p = 5 mod 8), left ideal classes
by 2-neighbours with an exact isomorphism test, right orders, unit counts, the two-sided prime
above p and the permutation w it induces, the lattices I_i^{-1} I_j with their even Gram
matrices (form 2 nrd(x) / nrd(I_i^{-1} I_j), determinant p^2), Brandt matrices, and Gross's
ternary lattices S_i = {2z - tr z : z in O_i}.

PARI (cypari2) is used for LLL (qflllgram) and short vectors (qfminim with flag 2, exact).
Nothing is floating point.
"""
from fractions import Fraction as Fr
from itertools import product
from math import gcd

import cypari2

pari = cypari2.Pari()
try:
    pari.allocatemem(1500 * 10**6, silent=True)
except TypeError:
    pari.allocatemem(1500 * 10**6)


def pmat(M):
    """Integer (or rational) Python matrix -> PARI t_MAT."""
    r, c = len(M), len(M[0])
    return pari.matrix(r, c, [M[i][j] for i in range(r) for j in range(c)])


def from_pmat(P):
    r, c = int(pari.matsize(P)[0]), int(pari.matsize(P)[1])
    return [[int(P[i, j]) for j in range(c)] for i in range(r)]


# ---------------------------------------------------------------- the algebra

class Alg:
    def __init__(self, a, b):
        self.a, self.b = a, b

    def mul(self, x, y):
        a, b = self.a, self.b
        return (x[0]*y[0] - a*x[1]*y[1] - b*x[2]*y[2] - a*b*x[3]*y[3],
                x[0]*y[1] + x[1]*y[0] + b*(x[2]*y[3] - x[3]*y[2]),
                x[0]*y[2] + x[2]*y[0] + a*(x[3]*y[1] - x[1]*y[3]),
                x[0]*y[3] + x[3]*y[0] + x[1]*y[2] - x[2]*y[1])

    def nrd(self, x):
        return x[0]**2 + self.a*x[1]**2 + self.b*x[2]**2 + self.a*self.b*x[3]**2

    def trd(self, x):
        return 2*x[0]

    def tr_pair(self, x, y):
        """trd(x conj(y)) = nrd(x + y) - nrd(x) - nrd(y)."""
        return 2*(x[0]*y[0] + self.a*x[1]*y[1] + self.b*x[2]*y[2] + self.a*self.b*x[3]*y[3])


def conj(x):
    return (x[0], -x[1], -x[2], -x[3])


# ---------------------------------------------------------------- lattices

def _lcm(a, b):
    return a*b // gcd(a, b)


def lat(gens, rank=4):
    """Canonical basis of the Z-span of gens (rank `rank`), via PARI's mathnf."""
    gens = [tuple(Fr(c) for c in g) for g in gens]
    d = 1
    for g in gens:
        for c in g:
            d = _lcm(d, c.denominator)
    cols = [[int(c*d) for c in g] for g in gens]
    # PARI works with columns: matrix 4 x n
    M = pari.matrix(4, len(cols), [cols[j][i] for i in range(4) for j in range(len(cols))])
    H = pari.mathnf(M)
    n = int(pari.matsize(H)[1])
    assert n == rank, ("rank", n, rank)
    basis = []
    for j in range(n):
        basis.append(tuple(Fr(int(H[i, j]), d) for i in range(4)))
    return tuple(basis)


def lat_mul(B, L1, L2):
    return lat([B.mul(x, y) for x in L1 for y in L2])


def lat_conj(L):
    return lat([conj(x) for x in L])


def lat_scale(L, c):
    c = Fr(c)
    return lat([tuple(c*u for u in x) for x in L])


def lat_sum(L1, L2):
    return lat(list(L1) + list(L2))


def qgcd(vals):
    vals = [Fr(v) for v in vals if v != 0]
    d = 1
    for v in vals:
        d = _lcm(d, v.denominator)
    g = 0
    for v in vals:
        g = gcd(g, int(v*d))
    return Fr(g, d)


def lat_nrd(B, L):
    """Reduced norm of a lattice: generator of the Z-module spanned by nrd(x), x in L."""
    return qgcd([B.nrd(x) for x in L] + [B.tr_pair(x, y) for x in L for y in L])


def lat_inv(B, L):
    return lat_scale(lat_conj(L), 1 / lat_nrd(B, L))


def right_order(B, L):
    return lat_mul(B, lat_inv(B, L), L)


def left_order(B, L):
    return lat_mul(B, L, lat_inv(B, L))


def gram(B, L, scale=1):
    return [[B.tr_pair(x, y) * scale for y in L] for x in L]


def int_gram(B, L, scale=1):
    G = gram(B, L, scale)
    assert all(Fr(v).denominator == 1 for r in G for v in r)
    return [[int(v) for v in r] for r in G]


def lll_gram(G):
    """(G', U) with G' = U^T G U LLL-reduced (PARI qflllgram), U unimodular integer."""
    P = pmat(G)
    U = pari.qflllgram(P)
    G2 = pari.mattranspose(U) * P * U
    return from_pmat(G2), from_pmat(U)


def count_norm(G, value):
    """Number of x in Z^n with x^T G x = value (G positive definite integral), exact."""
    return sum(1 for _, q in short_vectors(G, value) if q == value)


def short_vectors(G, bound):
    """All x (both signs, excluding 0) with x^T G x <= bound, as (x, q) pairs; exact."""
    n = len(G)
    res = pari.qfminim(pmat(G), bound, None, 2)
    V = res[2]
    m = int(pari.matsize(V)[1]) if n else 0
    out = []
    for j in range(m):
        x = tuple(int(V[i, j]) for i in range(n))
        q = sum(x[i]*G[i][k]*x[k] for i in range(n) for k in range(n))
        assert 0 < q <= bound
        out.append((x, q))
        out.append((tuple(-c for c in x), q))
    return out


# ---------------------------------------------------------------- maximal orders

def _is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def aux_prime(p):
    """Pizer's auxiliary prime for p = 1 mod 4: the least prime l = 3 mod 4 with (p/l) = -1, and
    the least c >= 0 with l | c^2 p + 1 (TernarySplit/PizerAux.lean: l = 4s + 3, c^2 p + 1 = l t)."""
    assert p % 4 == 1
    ell = 3
    while not (_is_prime(ell) and pow(p, (ell - 1) // 2, ell) == ell - 1):
        ell += 4
    c = next(c for c in range(ell) if (c * c * p + 1) % ell == 0)
    return ell, c


def maximal_order(p):
    """Pizer's maximal order of the algebra ramified at p and infinity (p odd):
    p = 3 mod 4: B = (-1, -p), O = <(1 + j)/2, (i + k)/2, j, k>;
    p = 5 mod 8: B = (-2, -p), O = <(1 + j + k)/2, (i + 2j + k)/4, j, k>;
    p = 1 mod 8: B = (-p, -l) with the auxiliary prime l of `aux_prime`,
                 O = <(1 + j)/2, (i + k)/2, (j + c k)/l, k> (PizerAux.lean)."""
    h = Fr(1, 2)
    if p % 4 == 3:
        B = Alg(1, p)
        O = lat([(h, 0, h, 0), (0, h, 0, h), (0, 0, 1, 0), (0, 0, 0, 1)])
    elif p % 8 == 5:
        B = Alg(2, p)
        q = Fr(1, 4)
        O = lat([(h, 0, h, h), (0, q, h, q), (0, 0, 1, 0), (0, 0, 0, 1)])
    elif p % 8 == 1:
        ell, c = aux_prime(p)
        B = Alg(p, ell)
        O = lat([(h, 0, h, 0), (0, h, 0, h), (0, 0, Fr(1, ell), Fr(c, ell)), (0, 0, 0, 1)])
    else:
        raise NotImplementedError("p = 2 is not covered (Hurwitz order: TernarySplit/Hurwitz.lean)")
    return B, O


def check_maximal_order(B, O, p):
    one = (Fr(1), Fr(0), Fr(0), Fr(0))
    assert lat(list(O) + [one]) == O, "1 not in O"
    assert lat_mul(B, O, O) == O, "not closed under multiplication"
    G = int_gram(B, O)
    det = int(pari.matdet(pmat(G)))
    assert det == p*p, ("discriminant", det)
    return True


def norm_ideals(B, O, ell):
    """Left O-ideals of reduced norm ell (ell prime, unramified)."""
    res = set()
    for c in product(range(ell), repeat=4):
        if not any(c):
            continue
        x = tuple(sum(c[i]*O[i][k] for i in range(4)) for k in range(4))
        if B.nrd(x) % ell != 0:
            continue
        I = lat([B.mul(o, x) for o in O] + [tuple(ell*u for u in o) for o in O])
        if lat_nrd(B, I) == ell:
            res.add(I)
    return sorted(res)


def normalized_gram(B, L):
    """Even Gram matrix of the form 2 nrd(x)/nrd(L) on L (LLL-reduced) and the basis change."""
    n = lat_nrd(B, L)
    G = int_gram(B, L, 1/n)
    return lll_gram(G)


def is_equivalent(B, I, J):
    """J = I x for some x in B^x (I, J left ideals of the same order)."""
    M = lat_mul(B, lat_inv(B, I), J)
    G, _ = normalized_gram(B, M)
    return count_norm(G, 2) > 0


def unit_count(B, O):
    G, _ = normalized_gram(B, O)
    return count_norm(G, 2)


def ideal_classes(B, O, p, ell=2):
    """Left O-ideal class representatives I_0 = O, I_1, ... (BFS over ell-neighbours)."""
    reps = [O]
    i = 0
    while i < len(reps):
        I = reps[i]
        Or = right_order(B, I)
        for J in norm_ideals(B, Or, ell):
            K = lat_mul(B, I, J)
            if not any(is_equivalent(B, R, K) for R in reps):
                reps.append(K)
        i += 1
    return reps


def class_index(B, reps, K):
    hits = [k for k, R in enumerate(reps) if is_equivalent(B, R, K)]
    assert len(hits) == 1, hits
    return hits[0]


def radical_prime(B, O, p):
    """The two-sided ideal P of O of reduced norm p (radical of the trace form mod p)."""
    G = [[int(v) % p for v in r] for r in gram(B, O)]
    K = pari.matker(pari.matrix(4, 4, [pari.Mod(G[i][j], p) for i in range(4) for j in range(4)]))
    m = int(pari.matsize(K)[1])
    xs = []
    for c in range(m):
        coef = [int(pari.lift(K[i, c])) for i in range(4)]
        xs.append(tuple(sum(coef[i]*O[i][k] for i in range(4)) for k in range(4)))
    P = lat(xs + [tuple(p*u for u in o) for o in O])
    assert lat_nrd(B, P) == p
    assert lat_mul(B, P, P) == lat_scale(O, p)
    assert lat_mul(B, O, P) == P and lat_mul(B, P, O) == P
    return P


def gross_lattice(B, O):
    """S = {2z - trd(z) : z in O}, rank 3; returned with its Gram matrix of trd(x conj y)."""
    gens = [tuple(2*z[k] - (B.trd(z) if k == 0 else 0) for k in range(4)) for z in O]
    gens = [g for g in gens if any(g)]
    S = lat(gens + [(0, 0, 0, 0)], rank=3)
    G = int_gram(B, S)
    return S, G


class Level:
    """All the quaternionic data at a prime p."""

    def __init__(self, p):
        self.p = p
        B, O = maximal_order(p)
        check_maximal_order(B, O, p)
        self.B, self.O = B, O
        self.reps = ideal_classes(B, O, p)
        h = self.h = len(self.reps)
        self.norms = [lat_nrd(B, I) for I in self.reps]
        self.right_orders = [right_order(B, I) for I in self.reps]
        for I, Or in zip(self.reps, self.right_orders):
            assert left_order(B, I) == O
            check_maximal_order(B, Or, p)
        self.units = [unit_count(B, Or) for Or in self.right_orders]   # |O_i^x|
        self.w = [Fr(u, 2) for u in self.units]                        # w_i = |O_i^x|/2
        self.mass = sum(1 / x for x in self.w)
        P = radical_prime(B, O, p)
        self.wperm = [class_index(B, self.reps, lat_mul(B, P, I)) for I in self.reps]
        self._gram = {}

    def lattice(self, i, j):
        """I_i^{-1} I_j."""
        return lat_mul(self.B, lat_inv(self.B, self.reps[i]), self.reps[j])

    def gram(self, i, j):
        """Even Gram matrix (LLL-reduced) of I_i^{-1} I_j with 2 nrd / nrd(I_i^{-1} I_j)."""
        if (i, j) not in self._gram:
            G, _ = normalized_gram(self.B, self.lattice(i, j))
            self._gram[(i, j)] = G
        return self._gram[(i, j)]

    def theta_counts(self, i, j, nmax):
        """r(n) = #{x in I_i^{-1} I_j : normalized nrd(x) = n}, n = 0..nmax."""
        G = self.gram(i, j)
        r = [0]*(nmax + 1)
        r[0] = 1
        for _, q in short_vectors(G, 2*nmax):
            r[q // 2] += 1
        return r

    def brandt(self, m):
        """B(m)_{ij} = #{J subset I_i of norm m nrd(I_i), J ~ I_j}
                     = #{x in I_j^{-1} I_i : normalized nrd = m} / |O_j^x|."""
        h = self.h
        M = [[0]*h for _ in range(h)]
        for i in range(h):
            for j in range(h):
                cnt = count_norm(self.gram(j, i), 2*m)
                v = Fr(cnt, self.units[j])
                assert v.denominator == 1
                M[i][j] = int(v)
        return M

    def gross_lattices(self):
        return [gross_lattice(self.B, Or) for Or in self.right_orders]
