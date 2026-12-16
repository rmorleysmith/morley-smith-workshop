"""The four curves E x 0, 0 x E, Delta, Gamma on E x E at the corners of the modular triangle.

Recomputes, from first principles and in exact arithmetic, the lattice facts formalised in
tau-track/TauTrack/Corners/FourCurves/:

* H^2 = Lambda^2 Z^4 with the cup product, read off x ^ y in the complex orientation e1 e3 e2 e4,
  is even, unimodular, of signature (3, 3), and x.x = -2 Pf(x) (the Klein quadric).
* For tau with A tau^2 + B tau + C = 0 and tau' in Q(tau), the Hodge classes of E_tau x E_tau' are the
  integral x with int_x dz1 ^ dz2 = 0 (dz1(e1) = -tau, dz1(e3) = 1, dz2(e2) = -tau', dz2(e4) = 1),
  computed in Q(tau) with basis (1, tau). Graph classes are (e1 + alpha e1) ^ (e3 + alpha e3).
* Principal CM points tau^2 + b tau + c = 0: the four curves are a Z-basis of NS, Gram determinant
  b^2 - 4c, T = NS^perp ~ 2[1, b, c], [Lambda^2 Z^4 : NS + T] = |D|, NS^v/NS = T^v/T (Smith forms).
* The corners: i (D = -4; T = <2>^2, Z/2 x Z/2) and rho (D = -3; T = A_2, Z/3).
* Shioda-Mitani (1974): E_tau x E_{a tau + b} has T ~ 2[a, b, c] for every a > 0, b^2 < 4ac.
* Self-products E_tau x E_tau with tau a root of a primitive [a, b, c] have T ~ 2 Q^2 (class-group
  square); in the united shape (a, B, aC), gcd(a, B) = 1, T = 2(a^2, B, C) exactly; at D = -20,
  Q = [2, 2, 3] gives T ~ 2[1, 0, 5], not 2Q.
* Stabilisers: S, ST, (ST)^2 fix i, rho, rho; u = cz + d is an automorphism; Delta.Gamma = 2 - tr.
* Contrast: an automorphism outside Z exists only at D = -3, -4.
Every check is an exact assertion over Z or Q.

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/corners/fourcurves/fourcurves.py
"""
from fractions import Fraction as Fr
from itertools import permutations, product
import cypari2

pari = cypari2.Pari()

# S42 order of Plucker coordinates: 12, 13, 14 | 34, 24, 23
IDX = [(1, 2), (1, 3), (1, 4), (3, 4), (2, 4), (2, 3)]
ORIENT = (1, 3, 2, 4)  # the complex orientation e1 ^ e3 ^ e2 ^ e4


def perm_sign(p):
    p = list(p)
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                s = -s
    return s


POS = {v: k for k, v in enumerate(ORIENT)}


def inter(x, y):
    """Coefficient of e1 ^ e3 ^ e2 ^ e4 in x ^ y."""
    tot = 0
    for a, (i, j) in enumerate(IDX):
        for b, (k, l) in enumerate(IDX):
            if len({i, j, k, l}) == 4:
                tot += x[a] * y[b] * perm_sign([POS[i], POS[j], POS[k], POS[l]])
    return tot


def wedge(u, v):
    return [u[i - 1] * v[j - 1] - u[j - 1] * v[i - 1] for (i, j) in IDX]


def gram(vs):
    return [[inter(x, y) for y in vs] for x in vs]


def mat(rows):
    return pari.matrix(len(rows), len(rows[0]), [e for r in rows for e in r])


def det(rows):
    return int(pari.matdet(mat(rows)))


def snf(rows):
    return sorted(int(e) for e in pari.matsnf(mat(rows)) if int(e) != 1)


# ---------- 1. H^2 = Lambda^2 Z^4 ----------
E = [[int(i == k) for i in range(6)] for k in range(6)]
G6 = gram(E)
assert det(G6) == -1, "unimodular"
assert all(G6[i][i] % 2 == 0 for i in range(6)), "even"
sig = pari.qfsign(mat(G6))
assert [int(sig[0]), int(sig[1])] == [3, 3], "signature (3,3)"
for x in product(range(-2, 3), repeat=6):
    if sum(map(abs, x)) > 4:
        continue
    pf = x[0] * x[3] - x[1] * x[4] + x[2] * x[5]
    assert inter(x, x) == -2 * pf, "x.x = -2 Pf(x)"
print("H^2: even, unimodular, signature (3,3), x.x = -2 Pf(x): ok")


# ---------- Q(tau) arithmetic ----------
class QT:
    """r0 + r1 tau with A tau^2 + B tau + C = 0."""

    def __init__(self, A, B, C, r0, r1):
        self.A, self.B, self.C = A, B, C
        self.r = (Fr(r0), Fr(r1))

    def __add__(self, o):
        return QT(self.A, self.B, self.C, self.r[0] + o.r[0], self.r[1] + o.r[1])

    def __neg__(self):
        return QT(self.A, self.B, self.C, -self.r[0], -self.r[1])

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        a0, a1 = self.r
        b0, b1 = o.r
        t2 = a1 * b1  # coefficient of tau^2
        c0 = a0 * b0 - t2 * Fr(self.C, self.A)
        c1 = a0 * b1 + a1 * b0 - t2 * Fr(self.B, self.A)
        return QT(self.A, self.B, self.C, c0, c1)

    def iszero(self):
        return self.r == (0, 0)


def omega_matrix(A, B, C, tp):
    """Rows: coefficients of 1 and tau of int_{e_ij} dz1 ^ dz2, for the six e_ij."""
    one = QT(A, B, C, 1, 0)
    tau = QT(A, B, C, 0, 1)
    zero = QT(A, B, C, 0, 0)
    dz1 = [-tau, zero, one, zero]
    dz2 = [zero, -tp, zero, one]
    cols = [dz1[i - 1] * dz2[j - 1] - dz1[j - 1] * dz2[i - 1] for (i, j) in IDX]
    den = 1
    for c in cols:
        for r in c.r:
            den = den * r.denominator // pari.gcd(den, r.denominator)
    return [[int(c.r[k] * den) for c in cols] for k in range(2)]


def int_kernel(rows):
    K = pari.matkerint(mat(rows))
    return [[int(K[i, j]) for i in range(K.nrows())] for j in range(K.ncols())]


def ns_basis(A, B, C, tp):
    return int_kernel(omega_matrix(A, B, C, tp))


def perp(basis):
    return int_kernel([[inter(v, e) for e in E] for v in basis])


def same_lattice(b1, b2):
    return pari.mathnf(pari.mattranspose(mat(b1))) == pari.mathnf(pari.mattranspose(mat(b2)))


def graph_class(p, q, r, s):
    """Graph of alpha with 1 -> p + q tau', tau -> r + s tau' (S51's v = (p, q, r, s))."""
    # e3 <-> 1, e1 <-> -tau; e4 <-> 1, e2 <-> -tau'
    ae3 = [0, -q, 0, p]
    ae1 = [0, s, 0, -r]
    u = [1 + ae1[0], ae1[1], ae1[2], ae1[3]]
    v = [ae3[0], ae3[1], 1 + ae3[2], ae3[3]]
    return wedge(u, v)


def is_hom(A, B, C, tp, v):
    p, q, r, s = v
    one = QT(A, B, C, 1, 0)
    tau = QT(A, B, C, 0, 1)
    lhs = (QT(A, B, C, p, 0) + QT(A, B, C, q, 0) * tp) * tau
    rhs = QT(A, B, C, r, 0) + QT(A, B, C, s, 0) * tp
    return (lhs - rhs).iszero()


def gl2_class(a, b, c):
    """Reduced forms of [a, b, c] and [a, -b, c]: the GL_2(Z)-class of a positive definite form."""
    g = int(pari.gcd(pari.gcd(a, b), c))
    f1 = pari.qfbred(pari.Qfb(a // g, b // g, c // g))
    f2 = pari.qfbred(pari.Qfb(a // g, -b // g, c // g))
    return g, frozenset([str(f1), str(f2)])


def form_of(Tb):
    T = gram(Tb)
    assert T[0][0] % 2 == 0 and T[1][1] % 2 == 0
    return T[0][0] // 2, T[0][1], T[1][1] // 2


EX0 = wedge([1, 0, 0, 0], [0, 0, 1, 0])  # e1 ^ e3
OXE = wedge([0, 1, 0, 0], [0, 0, 0, 1])  # e2 ^ e4

# ---------- 2. Principal CM points ----------
count = 0
for c in range(1, 41):
    for b in range(-12, 13):
        D = b * b - 4 * c
        if D >= 0:
            continue
        tp = QT(1, b, c, 0, 1)  # tau' = tau
        NS = ns_basis(1, b, c, tp)
        assert len(NS) == 4
        diag = graph_class(1, 0, 0, 1)
        gtau = graph_class(0, 1, -c, -b)
        assert is_hom(1, b, c, tp, (0, 1, -c, -b)) and is_hom(1, b, c, tp, (1, 0, 0, 1))
        four = [EX0, OXE, diag, gtau]
        assert same_lattice(four, NS), "the four curves are a Z-basis of NS"
        G4 = gram(four)
        assert G4 == [[0, 1, 1, c], [1, 0, 1, 1], [1, 1, 0, 1 + b + c], [c, 1, 1 + b + c, 0]]
        assert det(G4) == D
        T = perp(NS)
        assert len(T) == 2
        assert gl2_class(*form_of(T)) == gl2_class(1, b, c), "T ~ 2[1, b, c]"
        assert abs(det(NS + T)) == -D, "[Lambda^2 : NS + T] = |D|"
        assert snf(G4) == snf(gram(T)), "NS^v/NS = T^v/T"
        count += 1
print(f"principal CM points: {count} pairs (b, c), all checks ok")

# ---------- 3. The corners ----------
for (b, c, Dexp, snfexp, Tform) in [(0, 1, -4, [2, 2], [[2, 0], [0, 2]]), (1, 1, -3, [3], [[2, 1], [1, 2]])]:
    tp = QT(1, b, c, 0, 1)
    NS = ns_basis(1, b, c, tp)
    four = [EX0, OXE, graph_class(1, 0, 0, 1), graph_class(0, 1, -c, -b)]
    assert det(gram(four)) == Dexp and snf(gram(four)) == snfexp
    tr = [[0, 0, 1, -b, 0, -1], [1, 0, 0, -c, 0, 0]]  # tr1, tr2 of PrincipalCM
    assert same_lattice(tr, perp(NS)) and gram(tr) == Tform
print("corners: i gives det -4, Z/2 x Z/2, T = <2>^2; rho gives det -3, Z/3, T = A_2: ok")

# ---------- 4. Shioda-Mitani ----------
count = 0
for a in range(1, 13):
    for c in range(1, 13):
        for b in range(-12, 13):
            D = b * b - 4 * a * c
            if D >= 0:
                continue
            tp = QT(a, b, c, b, a)  # tau' = a tau + b
            NS = ns_basis(a, b, c, tp)
            assert len(NS) == 4
            T = perp(NS)
            u = [[0, 0, -a, 0, 0, 1], [-1, 0, -b, c, 0, 0]]
            assert same_lattice(u, T) and gram(u) == [[2 * a, b], [b, 2 * c]], "T = 2[a, b, c]"
            assert abs(det(NS + T)) == -D
            count += 1
print(f"Shioda-Mitani: T(E_tau x E_(a tau + b)) = 2[a, b, c] for {count} forms (primitive or not): ok")

# ---------- 5. Self-products carry Q^2 ----------
count = 0
first_bad = -10**9
for D in range(-3, -401, -1):
    if D % 4 not in (0, 1):
        continue
    forms = [(a, b, (b * b - D) // (4 * a)) for a in range(1, 13) for b in range(-a + 1, a + 1)
             if (b * b - D) % (4 * a) == 0]
    forms = [(a, b, c) for (a, b, c) in forms if a <= c and not (a == c and b < 0)]
    forms = [(a, b, c) for (a, b, c) in forms if int(pari.gcd(pari.gcd(a, b), c)) == 1]
    assert len(forms) == int(pari.qfbclassno(D)), "all reduced primitive forms listed"
    for (a, b, c) in forms:
        tp = QT(a, b, c, 0, 1)  # tau' = tau
        NS = ns_basis(a, b, c, tp)
        T = perp(NS)
        q2 = pari.qfbred(pari.Qfb(a, b, c) ** 2)
        assert gl2_class(*form_of(T)) == gl2_class(int(q2[0]), int(q2[1]), int(q2[2])), (D, a, b, c)
        # T = 2Q as lattices iff [Q]^3 = 1 (Q^2 = Q or Q^2 = Q^-1)
        cube_trivial = int(pari.qfbred(pari.Qfb(a, b, c) ** 3)[0]) == 1
        if (gl2_class(*form_of(T)) == gl2_class(a, b, c)) != cube_trivial:
            raise AssertionError((D, a, b, c))
        if not cube_trivial:
            first_bad = max(first_bad, D)
        count += 1
assert int(pari.qfbred(pari.Qfb(2, 1, 3) ** 3)[0]) == 1 and int(pari.qfbclassno(-23)) == 3
assert first_bad == -15, "the smallest |D| with T(E_tau x E_tau) not 2Q is 15, Q = [2, 1, 2]"
print(f"self-products: T(E_tau x E_tau) ~ 2 Q^2 for {count} primitive reduced forms, |D| <= 400;")
print("  isometric to 2Q iff [Q]^3 = 1 (e.g. [2, 1, 3] at D = -23); first failure D = -15: ok")

# the united shape of SelfProduct.lean: f = (a, B, aC), gcd(a, B) = 1, T = 2(a^2, B, C) on the nose
count = 0
for a in range(1, 9):
    for B in range(-10, 11):
        for C in range(1, 12):
            if B * B - 4 * a * a * C >= 0 or int(pari.gcd(a, B)) != 1:
                continue
            NS = ns_basis(a, B, a * C, QT(a, B, a * C, 0, 1))
            v2 = [0, 0, a, -B, 0, -a]
            v1 = [1, 0, 0, -C, 0, 0]
            assert same_lattice([v2, v1], perp(NS))
            assert gram([v2, v1]) == [[2 * a * a, B], [B, 2 * C]]
            q2 = pari.qfbred(pari.Qfb(a, B, a * C) ** 2)
            assert gl2_class(a * a, B, C) == gl2_class(int(q2[0]), int(q2[1]), int(q2[2]))
            count += 1
print(f"united self-products: T = 2(a^2, B, C) = 2 (f o f) for {count} forms (a, B, aC): ok")

# the D = -20 example of ShiodaMitani.lean
tp = QT(2, 2, 3, 0, 1)
NS = ns_basis(2, 2, 3, tp)
T = perp(NS)
w1 = [0, 0, 1, -1, 0, -1]
w2 = [2, 0, 0, -3, 0, 0]
assert same_lattice([w1, w2], T)
assert gram([w1, w2]) == [[2, 2], [2, 12]]
w21 = [y - x for x, y in zip(w1, w2)]
assert gram([w1, w21]) == [[2, 0], [0, 10]]
assert int(pari.qfminim(mat([[4, 2], [2, 6]]))[1]) == 4  # 2Q has minimum 4
assert int(pari.qfminim(mat(gram(T)))[1]) == 2  # T has a vector of norm 2
assert int(pari.qfbclassno(-20)) == 2
print("D = -20, Q = [2, 2, 3]: T(E_tau x E_tau) = <2> + <10> = 2[1, 0, 5], minimum 2; 2Q has minimum 4: ok")

# ---------- 6. Class number one ----------
table = {-3: (1, 1), -4: (0, 1), -7: (1, 2), -8: (0, 2), -11: (1, 3), -19: (1, 5), -43: (1, 11),
         -67: (1, 17), -163: (1, 41)}
for D, (b, c) in table.items():
    assert int(pari.qfbclassno(D)) == 1 and b * b - 4 * c == D
    NS = ns_basis(1, b, c, QT(1, b, c, 0, 1))
    assert abs(det(NS + perp(NS))) == -D
print("class number one: nine discriminants, glue index |D|: ok")

# ---------- 7. Stabilisers ----------
S = [[0, -1], [1, 0]]
Tm = [[1, 1], [0, 1]]


def mm(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def order(X):
    P = X
    for n in range(1, 13):
        if P == [[1, 0], [0, 1]]:
            return n
        P = mm(P, X)


ST = mm(S, Tm)
ST2 = mm(ST, ST)
assert ST == [[0, -1], [1, 1]] and ST2 == [[-1, -1], [1, 0]]
assert (order(S), order(ST), order(ST2)) == (4, 6, 3)
for (g, (b, c), dg, name) in [(S, (0, 1), 2, "S at i"), (ST, (1, 1), 1, "ST at rho"),
                              (ST2, (1, 1), 3, "(ST)^2 at rho")]:
    (A_, B_), (C_, D_) = g
    v = (D_, C_, B_, A_)  # homOfMatrix
    tp = QT(1, b, c, 0, 1)
    assert is_hom(1, b, c, tp, v), name
    z = QT(1, b, c, 0, 1)
    num = QT(1, b, c, A_, 0) * z + QT(1, b, c, B_, 0)
    den = QT(1, b, c, C_, 0) * z + QT(1, b, c, D_, 0)
    assert (num - z * den).iszero(), "g fixes z"
    gc = graph_class(*v)
    assert inter(gc, gc) == 0 and inter(EX0, gc) == 1 and inter(OXE, gc) == 1
    assert inter(graph_class(1, 0, 0, 1), gc) == 2 - (A_ + D_) == dg
assert graph_class(*(0, 1, -1, 0)) == [-1, 1, 0, -1, 1, 0]  # S43's classGraphI
assert graph_class(*(0, 1, -1, -1)) == [-1, 1, 0, -1, 1, -1]  # Zeta12's classGraphRho
print("stabilisers: S (4), ST (6), (ST)^2 (3); Delta.Gamma = 2 - tr = 2, 1, 3: ok")

# ---------- 8. Contrast ----------
for c in range(1, 41):
    for b in range(-12, 13):
        D = b * b - 4 * c
        if D >= 0:
            continue
        units = [(m, n) for m in range(-12, 13) for n in range(-12, 13) if m * m - b * m * n + c * n * n == 1]
        extra = [u for u in units if u[1] != 0]
        assert (len(extra) > 0) == (D in (-3, -4)), (b, c)
        if D < -4:
            assert sorted(units) == [(-1, 0), (1, 0)]
print("contrast: an automorphism outside Z exists exactly at D = -3, -4: ok")
