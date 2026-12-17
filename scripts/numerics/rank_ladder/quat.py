"""Exact arithmetic in the definite quaternion algebra B_{p,oo} for the rank-ladder probe (docs/RANK-BEYOND-THREE.md).

Elements of B = (a, b)_Q are 4-tuples of Fractions on the basis 1, i, j, k = ij (i^2 = a, j^2 = b). Lattices are
given by a Z-basis of four elements. The maximal orders are Pizer's (Pizer, J. Algebra 64 (1980), Prop. 5.2):

    p = 3 (mod 4):  B = (-1, -p),  O = <1, i, (1 + j)/2, (i + k)/2>;
    p = 5 (mod 8):  B = (-2, -p),  O = <(1 + j + k)/2, (i + 2j + k)/4, j, k>;
    p = 1 (mod 8):  B = (-p, -q),  q = 3 (mod 4) prime with (p/q) = -1,  O = <(1 + j)/2, (i + k)/2, (j + c k)/q, k>,
                    where q | c^2 p + 1.

`maximal_order(p)` checks that the lattice is a ring containing 1 whose trace form trd(x y-bar) has determinant p^2,
which characterises the maximal orders of B_{p,oo}.

Types (isomorphism classes of maximal orders, i.e. left ideal classes up to the mirror at prime level) are found by
2-neighbours (or 3-neighbours at p = 2), and identified by the isometry class of the norm form (PARI qfisom).
"""
from fractions import Fraction as Fr
from math import gcd

import cypari2

pari = cypari2.Pari()
pari.allocatemem(4 * 10 ** 8)


class Alg:
    def __init__(self, a, b):
        self.a, self.b = a, b

    def mul(self, x, y):
        a, b = self.a, self.b
        x0, x1, x2, x3 = x
        y0, y1, y2, y3 = y
        return (x0 * y0 + a * x1 * y1 + b * x2 * y2 - a * b * x3 * y3,
                x0 * y1 + x1 * y0 - b * x2 * y3 + b * x3 * y2,
                x0 * y2 + x2 * y0 + a * x1 * y3 - a * x3 * y1,
                x0 * y3 + x3 * y0 + x1 * y2 - x2 * y1)

    @staticmethod
    def conj(x):
        return (x[0], -x[1], -x[2], -x[3])

    def nrd(self, x):
        a, b = self.a, self.b
        return x[0] ** 2 - a * x[1] ** 2 - b * x[2] ** 2 + a * b * x[3] ** 2

    @staticmethod
    def trd(x):
        return 2 * x[0]

    def bil(self, x, y):
        """trd(x y-bar)."""
        return 2 * self.mul(x, self.conj(y))[0]


def _lcm(a, b):
    return a * b // gcd(a, b)


def span(elts):
    """A Z-basis (4 elements) of the lattice spanned by elts (assumed of full rank)."""
    den = 1
    for x in elts:
        for t in x:
            den = _lcm(den, Fr(t).denominator)
    M = pari.matrix(4, len(elts), [int(Fr(x[r]) * den) for r in range(4) for x in elts])
    H = pari.mathnf(M)
    assert int(pari.matsize(H)[1]) == 4, "lattice not of full rank"
    return [tuple(Fr(int(H[r, c]), den) for r in range(4)) for c in range(4)]


def covol(L):
    """|det| of the basis matrix (coordinates on 1, i, j, k)."""
    M = pari.matrix(4, 4, [pari(str(L[c][r])) for r in range(4) for c in range(4)])
    return abs(Fr(str(pari.matdet(M))))


def gram(A, L):
    return [[A.bil(x, y) for y in L] for x in L]


def prod(A, L1, L2):
    return span([A.mul(x, y) for x in L1 for y in L2])


def is_ring(A, L):
    """1 in L and L L subset of L."""
    sp = span(list(L) + [(Fr(1), Fr(0), Fr(0), Fr(0))])
    if covol(sp) != covol(L):
        return False
    return covol(span(list(L) + [A.mul(x, y) for x in L for y in L])) == covol(L)


def coords(L, x):
    """Coordinates of x on the basis L (Fractions)."""
    M = pari.matrix(4, 4, [pari(str(L[c][r])) for r in range(4) for c in range(4)])
    v = pari.matsolve(M, pari.matrix(4, 1, [pari(str(t)) for t in x]))
    return [Fr(str(v[r, 0])) for r in range(4)]


def maximal_order(p):
    if p % 4 == 3:
        A = Alg(-1, -p)
        O = [(1, 0, 0, 0), (0, 1, 0, 0), (Fr(1, 2), 0, Fr(1, 2), 0), (0, Fr(1, 2), 0, Fr(1, 2))]
    elif p % 8 == 5:
        A = Alg(-2, -p)
        O = [(Fr(1, 2), 0, Fr(1, 2), Fr(1, 2)), (0, Fr(1, 4), Fr(1, 2), Fr(1, 4)), (0, 0, 1, 0), (0, 0, 0, 1)]
    else:
        q = 3
        while not (q % 4 == 3 and int(pari.isprime(q)) and int(pari.kronecker(p, q)) == -1):
            q += 1
        c = next(c for c in range(q) if (c * c * p + 1) % q == 0)
        A = Alg(-p, -q)
        O = [(Fr(1, 2), 0, Fr(1, 2), 0), (0, Fr(1, 2), 0, Fr(1, 2)), (0, 0, Fr(1, q), Fr(c, q)), (0, 0, 0, 1)]
    O = span([tuple(Fr(t) for t in x) for x in O])
    assert is_ring(A, O), p
    G = gram(A, O)
    assert int(pari.matdet(pari.matrix(4, 4, [int(G[r][c]) for r in range(4) for c in range(4)]))) == p * p, p
    return A, O


def nrd_ideal(A, O, J):
    """Reduced norm of a left O-ideal J: [O : J] = nrd(J)^2."""
    r = covol(J) / covol(O)
    n = Fr(int(pari.sqrtint(r.numerator)), int(pari.sqrtint(r.denominator)))
    assert n * n == r
    return n


def right_order(A, O, J):
    """O_R(J) = J-bar J / nrd(J) for an invertible left O-ideal J."""
    n = nrd_ideal(A, O, J)
    R = span([tuple(t / n for t in A.mul(A.conj(x), y)) for x in J for y in J])
    assert is_ring(A, R)
    return R


def int_gram(A, L, scale=Fr(1)):
    G = gram(A, L)
    H = [[G[r][c] / scale for c in range(4)] for r in range(4)]
    assert all(h.denominator == 1 for row in H for h in row)
    return pari.matrix(4, 4, [int(H[r][c]) for r in range(4) for c in range(4)])


class TypeBook:
    """Isometry classes of norm forms of maximal orders, with a cheap invariant (theta series) and qfisom."""

    def __init__(self, nterms=12):
        self.reps, self.inv, self.nterms = [], [], nterms

    def invariant(self, G):
        return tuple(int(t) for t in pari.qfrep(G, self.nterms, 1))

    def identify(self, G, add=True):
        """The index of the type of the order with norm-form Gram matrix G. The Gram matrix is LLL-reduced first. Once
        the list of types is complete (add=False), an invariant shared with exactly one type decides; otherwise
        qfisom decides."""
        U = pari.qflllgram(G)
        G = pari.mattranspose(U) * G * U
        iv = self.invariant(G)
        cand = [t for t, ivt in enumerate(self.inv) if ivt == iv]
        if not add and len(cand) == 1:
            return cand[0]
        for t in cand:
            if pari.qfisom(self.reps[t], G) != 0:
                return t
        if not add:
            return None
        self.reps.append(G)
        self.inv.append(iv)
        return len(self.reps) - 1


def neighbours(A, O, ell):
    """The ell + 1 orders O_R(O x + ell O) for x in O with ell | nrd(x), x not in ell O."""
    out, seen = [], set()
    rng = range(ell)
    for c0 in rng:
        for c1 in rng:
            for c2 in rng:
                for c3 in rng:
                    if (c0, c1, c2, c3) == (0, 0, 0, 0):
                        continue
                    x = tuple(sum(cc * O[t][r] for cc, t in zip((c0, c1, c2, c3), range(4))) for r in range(4))
                    if A.nrd(x) % ell:
                        continue
                    J = span([A.mul(e, x) for e in O] + [tuple(ell * t for t in e) for e in O])
                    if nrd_ideal(A, O, J) != ell:
                        continue
                    key = tuple(tuple(t) for t in J)
                    if key in seen:
                        continue
                    seen.add(key)
                    out.append((J, right_order(A, O, J)))
    assert len(out) == ell + 1, (len(out), ell)
    return out


def all_types(p):
    """Representatives of the types of maximal orders of B_{p,oo}, with |O^x| and whether the type is 'doubled'
    (one left ideal class) or not (two classes, exchanged by the mirror).  Checked against Eichler's mass formula."""
    A, O = maximal_order(p)
    ell = 2 if p != 2 else 3
    book = TypeBook()
    orders = []
    queue = [O]
    while queue:
        R = queue.pop()
        G = int_gram(A, R)
        t = book.identify(G)
        if t < len(orders):
            continue
        units = int(pari.qfminim(G, 2)[0])
        doubled = int(pari.qfauto(G)[0]) == 2 * units * units
        orders.append((R, units, doubled))
        for _, R2 in neighbours(A, R, ell):
            queue.append(R2)
    mass = sum(Fr(1 if d else 2, u) for _, u, d in orders)
    assert mass == Fr(p - 1, 24), (p, mass)
    return A, orders, book
