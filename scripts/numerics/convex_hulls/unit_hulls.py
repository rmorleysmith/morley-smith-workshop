"""The units' convex hull is the corner polygon (docs/CONVEX-HULLS.md §1; docs/RANK-LADDER.md §5 item 1).

For a prime p, the maximal orders O_1, ..., O_h of the quaternion algebra ramified at p and infinity are read from
tau-track/TauTrack/TernarySplit as quaternary lattices with the trace form trd(x y-bar) = 2 nrd (Gram matrix S of the
form q = 2 nrd). The units of O_i are its vectors of norm 1, i.e. x^T S x = 2. Checked, exactly:

1. At the 13 levels 11, ..., 197 and for every class: the 2 w_i units, put in cyclic order u_0, ..., u_{2w-1}, have
   Gram matrix the circulant (2 cos(pi (k - l)/w))_{k,l}, which is [2, -2] for w = 1, [2, 0, -2, 0] for w = 2 and
   [2, 1, -1, -2, -1, 1] for w = 3. A Gram matrix fixes a point configuration up to isometry, so the units are the
   vertices of a segment (w = 1), a square (w = 2) or a regular hexagon (w = 3) inscribed in the circle nrd = 1 of a
   plane (a line for w = 1). The rank of the Gram matrix is 1 or 2. The face lattice of the hull, computed in
   coordinates on the span, has 2w vertices and 2w edges for w >= 2.
2. p = 2, the Hurwitz order Z<1, i, j, (1 + i + j + k)/2>: the 24 units span R^4 and their convex hull is the 24-cell
   {3,4,3} (Coxeter, Regular Polytopes, 1948): facets found exactly as the supporting hyperplanes through 4 affinely
   independent units, face lattice by intersecting facets, f-vector (24, 96, 96, 24); every facet is a regular
   octahedron, every 2-face an equilateral triangle, all 96 edges of equal length.
3. p = 3, the maximal order Z<1, i, (1 + j)/2, (i + k)/2> with i^2 = -1, j^2 = -3 (trace form A_2 + A_2): the 12 units
   lie in two orthogonal planes, a regular hexagon in each, and their hull is the free sum of the two hexagons
   (the 6,6-duopyramid), f-vector (12, 48, 72, 36), every facet a tetrahedron (an edge of one hexagon joined to an
   edge of the other).

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/convex_hulls/unit_hulls.py tau-track/TauTrack/TernarySplit
"""
import glob
import itertools
import re
import sys
from fractions import Fraction

import cypari2

pari = cypari2.Pari()
TS = sys.argv[1]
LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
VARS = "abcd"


def grams(p):
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}[A-Z]*.lean")))
    m = re.search(rf"def w{p} : Fin (\d+) → ℕ := !\[(.*?)\]", src)
    h, w = int(m.group(1)), [int(x) for x in m.group(2).split(",")]
    out = []
    for i in range(h):
        body = re.search(rf"def q{p}_{i}_{i} \(a b c d : ℤ\) : ℤ :=\s*\n\s*(.*)", src).group(1)
        S = [[Fraction(0)] * 4 for _ in range(4)]
        for coef, x, y in re.findall(r"\(?(-?\d+)\)? \* ([abcd]) \* ([abcd])", body):
            a, b = VARS.index(x), VARS.index(y)
            if a == b:
                S[a][a] += int(coef)
            else:
                S[a][b] += Fraction(int(coef), 2)
                S[b][a] += Fraction(int(coef), 2)
        assert all(S[a][b].denominator == 1 for a in range(4) for b in range(4))
        out.append([[int(S[a][b]) for b in range(4)] for a in range(4)])
    return w, out


def bil(S, x, y):
    n = len(S)
    return sum(x[a] * S[a][b] * y[b] for a in range(n) for b in range(n))


def units(S):
    G = pari.matrix(4, 4, [S[a][b] for a in range(4) for b in range(4)])
    V = pari.qfminim(G, 2)[2]
    U = []
    for c in range(len(V)):
        v = [int(t) for t in V[c]]
        assert bil(S, v, v) == 2
        U += [v, [-t for t in v]]
    return U


def rank(vectors):
    M = [[Fraction(x) for x in v] for v in vectors]
    r, ncol = 0, len(M[0]) if M else 0
    for col in range(ncol):
        piv = next((i for i in range(r, len(M)) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col] / M[r][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def det(M):
    M = [[Fraction(x) for x in row] for row in M]
    n, d = len(M), Fraction(1)
    for col in range(n):
        piv = next((i for i in range(col, n) if M[i][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            d = -d
        d *= M[col][col]
        for i in range(col + 1, n):
            f = M[i][col] / M[col][col]
            M[i] = [a - f * b for a, b in zip(M[i], M[col])]
    return d


def normal(rows):
    """A vector orthogonal (in coordinates) to the n - 1 rows in Q^n: the generalised cross product."""
    n = len(rows[0])
    return [(-1) ** k * det([[r[c] for c in range(n) if c != k] for r in rows]) for k in range(n)]


def face_lattice(P):
    """Faces of conv(P) for a full-dimensional point set P in Q^n: facets by supporting hyperplanes through n affinely
    independent points, then all intersections. Returns {dimension: set of faces as frozensets of point indices}."""
    n = len(P[0])
    assert rank([[a - b for a, b in zip(v, P[0])] for v in P]) == n
    facets = set()
    for S in itertools.combinations(range(len(P)), n):
        rows = [[a - b for a, b in zip(P[S[k]], P[S[0]])] for k in range(1, n)]
        nv = normal(rows)
        if not any(nv):
            continue
        c = sum(a * b for a, b in zip(nv, P[S[0]]))
        vals = [sum(a * b for a, b in zip(nv, v)) - c for v in P]
        if all(x >= 0 for x in vals) or all(x <= 0 for x in vals):
            facets.add(frozenset(i for i, x in enumerate(vals) if x == 0))
    faces = set(facets)
    frontier = set(facets)
    while frontier:
        new = set()
        for F in frontier:
            for G in facets:
                H = F & G
                if H and H not in faces:
                    new.add(H)
        faces |= new
        frontier = new
    by_dim = {}
    for F in faces:
        idx = sorted(F)
        d = rank([[a - b for a, b in zip(P[i], P[idx[0]])] for i in idx])
        by_dim.setdefault(d, set()).add(F)
    assert by_dim[n - 1] == facets
    return by_dim


def sqdist(S, x, y):
    d = [a - b for a, b in zip(x, y)]
    return bil(S, d, d)


# 1. the 13 levels: segment, square, regular hexagon
CIRC = {1: [2, -2], 2: [2, 0, -2, 0], 3: [2, 1, -1, -2, -1, 1]}
summary = {}
for p in LEVELS:
    w, Ss = grams(p)
    for i, S in enumerate(Ss):
        U = units(S)
        assert len(U) == 2 * w[i], (p, i, len(U), w[i])
        u0 = U[0]
        if w[i] == 1:
            cyc = [u0, [-t for t in u0]]
        elif w[i] == 2:
            u1 = next(v for v in U if bil(S, u0, v) == 0)
            cyc = [u0, u1, [-t for t in u0], [-t for t in u1]]
        else:
            u1 = next(v for v in U if bil(S, u0, v) == 1)
            u2 = [a - b for a, b in zip(u1, u0)]
            cyc = [u0, u1, u2] + [[-t for t in v] for v in (u0, u1, u2)]
        assert sorted(map(tuple, cyc)) == sorted(map(tuple, U)), (p, i)
        n = len(cyc)
        gram = [[bil(S, cyc[k], cyc[l]) for l in range(n)] for k in range(n)]
        assert gram == [[CIRC[w[i]][(l - k) % n] for l in range(n)] for k in range(n)], (p, i, gram)
        r = rank(cyc)
        assert r == (1 if w[i] == 1 else 2)
        if w[i] >= 2:
            # coordinates on the plane spanned by u_0, u_1: x = a u_0 + b u_1, solved from the Gram matrix
            g00, g01, g11 = gram[0][0], gram[0][1], gram[1][1]
            dt = g00 * g11 - g01 * g01
            coords = []
            for v in cyc:
                s0, s1 = bil(S, v, cyc[0]), bil(S, v, cyc[1])
                coords.append([Fraction(s0 * g11 - s1 * g01, dt), Fraction(s1 * g00 - s0 * g01, dt)])
            fl = face_lattice(coords)
            assert len(fl[0]) == n and len(fl[1]) == n, (p, i)
        summary.setdefault(p, []).append(w[i])
    ws = summary[p]
    print(f"p = {p:3d}: {len(ws)} classes; units' hulls: " +
          ", ".join(f"{ws.count(k)} {name}" for k, name in ((1, "segments"), (2, "squares"), (3, "hexagons"))
                    if ws.count(k)))

# 2. p = 2: the Hurwitz order and the 24-cell
H = [[2, 0, 0, 1], [0, 2, 0, 1], [0, 0, 2, 1], [1, 1, 1, 2]]
assert det(H) == 4
U = units(H)
assert len(U) == 24
fl = face_lattice(U)
fvec = tuple(len(fl[d]) for d in range(4))
assert fvec == (24, 96, 96, 24), fvec
edge_len = {sqdist(H, U[a], U[b]) for E in fl[1] for a, b in [sorted(E)]}
assert edge_len == {2}, edge_len  # all edges have squared length 2 (the units have norm 2)
for T in fl[2]:
    a, b, c = sorted(T)
    assert {sqdist(H, U[a], U[b]), sqdist(H, U[a], U[c]), sqdist(H, U[b], U[c])} == {2}
for F in fl[3]:
    V = sorted(F)
    assert len(V) == 6
    for a in V:
        ds = sorted(sqdist(H, U[a], U[b]) for b in V if b != a)
        assert ds == [2, 2, 2, 2, 4], ds  # four neighbours at s, the antipode at 2s: the regular octahedron
    # each facet's 12 edges are faces of the 24-cell
    assert sum(1 for E in fl[1] if E <= F) == 12
print("p =   2: the 24 Hurwitz units: hull f-vector (24, 96, 96, 24); 24 facets, each a regular octahedron; "
      "96 equilateral triangles; 96 edges of squared length 2: the 24-cell {3,4,3}")

# 3. p = 3: A_2 + A_2, two hexagons in orthogonal planes, hull the 6,6-duopyramid
T3 = [[2, 0, 1, 0], [0, 2, 0, 1], [1, 0, 2, 0], [0, 1, 0, 2]]
assert det(T3) == 9
U = units(T3)
assert len(U) == 12
plane = {}
for v in U:
    key = (v[0] != 0 or v[2] != 0, v[1] != 0 or v[3] != 0)
    assert key in ((True, False), (False, True))  # each unit lies in one of the two planes
    plane.setdefault(key, []).append(v)
assert all(len(x) == 6 for x in plane.values())
A, B = plane.values()
assert all(bil(T3, a, b) == 0 for a in A for b in B)
fl = face_lattice(U)
fvec = tuple(len(fl[d]) for d in range(4))
assert fvec == (12, 48, 72, 36), fvec
idxA = {i for i, v in enumerate(U) if v in A}
for F in fl[3]:
    assert len(F) == 4 and len(F & idxA) == 2  # an edge of each hexagon
print("p =   3: the 12 units: two regular hexagons in orthogonal planes; hull f-vector (12, 48, 72, 36), "
      "36 tetrahedral facets (edge * edge): the 6,6-duopyramid")
print("ALL UNIT-HULL CHECKS PASSED")
