"""The configurations as polytopes: Voronoi cells of the maximal orders at prime level (docs/CORNERS-PROGRAMME.md §1).

Each class O_i (lattice with the trace form trd(x y-bar) = 2 nrd) is a four-dimensional lattice; its Voronoi cell is a
4-polytope. Checked, exactly:
1. Same volume: every O_i at level p has determinant p^2 (they form one genus), so every Voronoi cell has volume p.
2. Kissing number = symmetry: the vectors of norm 1 are the units, so the kissing number of O_i is |O_i^x| = 2 w_i;
   it is 2 for a generic class, 4 at the square corner (w = 2) and 6 at the hexagonal corner (w = 3).
3. The volume as total inverse kissing number: sum_i 1/kiss(O_i) = (p - 1)/24 (Eichler's mass).
4. Facets: the Voronoi-relevant vectors (the v with +-v the only shortest vectors of v + 2L; Voronoi 1908) give the
   facets of the cell; the cell's symmetry group is Aut(L) (PARI qfauto). Calibration: the Hurwitz order (p = 2)
   is D_4 with 24 units, cell the 24-cell (24 facets), symmetry group W(F_4) of order 1152.
5. Doubled symmetry: |Aut(O_i)| is |O_i^x|^2 or 2|O_i^x|^2. The cells with the doubled symmetry number nu/2, where
   nu = h(-4p) + [p = 3 mod 4] h(-p) counts the fixed points of the Fricke involution (the supersingular j in F_p,
   Deuring); so genus X_0(p)/w_p = (h - #doubled)/2, which is 0 exactly at Ogg's primes (VOLUMES §12.6): there
   every cell carries the doubled symmetry.
6. The mirror: the non-doubled cells pair off by isometry (conjugate orders, j <-> j^p, the Frobenius/Atkin-Lehner
   involution); the pairing commutes with every Brandt matrix, and the mode psi_E of each curve E is even under it when
   the root number of E is +1 and odd (zero on every doubled cell, corners included) when it is -1.
7. The mirror is the Hecke operator at the ramified prime: B(p) is the permutation matrix of the pairing (Gross 1987,
   §2: t_p is the Frobenius involution), so the mirror parity of psi_E is a_p(E), the root number at prime level.
8. The other places: for each prime l != p, B(l) is the adjacency matrix of the l-isogeny graph on the configurations,
   a finite quotient of the (l+1)-regular Bruhat-Tits tree of PGL_2(Q_l). It is (l+1)-regular, self-adjoint for the
   weights 1/w, and Ramanujan: every other eigenvalue lambda has lambda^2 <= 4l (Pizer 1990; Eichler-Shimura and the
   Hasse bound). Checked exactly by Sturm sequences.

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/corners/equilibrium/voronoi_configurations.py tau-track/TauTrack/TernarySplit
"""
import re, glob, sys
from fractions import Fraction
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
TS = sys.argv[1]
LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
VARS = "abcd"


def cell_data(G):
    """Determinant, kissing number, |Aut|, number of Voronoi-relevant vectors (= facets) of the even lattice G."""
    n = int(pari.matsize(G)[0])
    det = int(pari.matdet(G))
    kiss = int(pari.qfminim(G, 2)[0])  # all vectors (both signs) of norm x^T G x = 2, i.e. nrd = 1
    aut = int(pari.qfauto(G)[0])
    # minimal vectors of each nonzero class of L/2L, enlarging the search until every class is reached
    B = 4
    while True:
        V = pari.qfminim(G, B)[2]  # one of each +-pair, norm <= B
        best = {}
        for c in range(int(pari.matsize(V)[1])):
            v = [int(x) for x in V[c]]  # column c
            key = tuple(x % 2 for x in v)
            if not any(key):
                continue  # v in 2L: not a class of L/2L minus 0
            nv = sum(v[a] * int(G[a][b]) * v[b] for a in range(n) for b in range(n))
            if key not in best or nv < best[key][0]:
                best[key] = [nv, 1]
            elif nv == best[key][0]:
                best[key][1] += 1
        if len(best) == 2 ** n - 1 and all(best[k][0] < B for k in best):
            break
        B += 2
        assert B <= 200, B
    facets = sum(2 for k in best if best[k][1] == 1)
    return det, kiss, aut, facets


# calibration: the Hurwitz order, basis 1, i, j, (1 + i + j + k)/2, trace form
H = pari.matrix(4, 4, [2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 1, 1, 1, 1, 2])
det, kiss, aut, facets = cell_data(H)
assert (det, kiss, aut, facets) == (4, 24, 1152, 24), (det, kiss, aut, facets)
print(f"p =   2: the Hurwitz order: det 4, kissing number 24 = |2T|, |Aut| = 1152 = |W(F4)|, 24 facets (the 24-cell)")

CURVES = {11: [[0, -1, 1, -10, -20]], 17: [[1, -1, 1, -1, -14]], 19: [[0, 1, 1, -9, -15]],
          43: [[0, 1, 1, 0, 0]], 53: [[1, -1, 1, 0, 0]], 61: [[1, 0, 0, -2, 1]], 67: [[0, 1, 1, -12, -21]],
          73: [[1, -1, 0, 4, -3]], 89: [[1, 1, 1, -1, 0], [1, 1, 0, 4, 5]], 109: [[1, -1, 0, -8, -7]],
          113: [[1, 1, 1, 3, -4]], 163: [[0, 0, 1, -2, 1]], 197: [[0, 0, 1, -5, 4]]}
parity_lines, tree_lines = [], []
for p in LEVELS:
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}[A-Z]*.lean")))
    m = re.search(rf"def w{p} : Fin (\d+) → ℕ := !\[(.*?)\]", src)
    h, w = int(m.group(1)), [int(x) for x in m.group(2).split(",")]
    rows, grams = [], []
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
        # q = 2 nrd, so the trace form trd(x y-bar) = 2 nrd has Gram matrix S itself
        assert all(S[a][b].denominator == 1 for a in range(4) for b in range(4))
        G = pari.matrix(4, 4, [int(S[a][b]) for a in range(4) for b in range(4)])
        det, kiss, aut, facets = cell_data(G)
        assert det == p * p, (p, i, det)
        assert kiss == 2 * w[i], (p, i, kiss, w[i])
        assert facets == (12 if w[i] == 2 else 24), (p, i, w[i], facets)  # observed at these 13 levels
        rows.append((w[i], kiss, aut, facets))
        grams.append(G)
    assert sum(Fraction(1, r[1]) for r in rows) == Fraction(p - 1, 24), p
    # 5. the symmetry group of each cell is |O_i^x|^2 or twice that; the doubled cells number nu/2, where nu counts
    #    the fixed points of the Fricke involution w_p (CM points of discriminant -4p and -p), i.e. the
    #    supersingular j in F_p; and genus X_0(p)/w_p = (number of undoubled cells)/2.
    assert all(r[2] in (r[1] ** 2, 2 * r[1] ** 2) for r in rows), (p, rows)
    doubled = sum(1 for r in rows if r[2] == 2 * r[1] ** 2)
    nu = int(pari.qfbclassno(-4 * p)) + (int(pari.qfbclassno(-p)) if p % 4 == 3 else 0)
    assert 2 * doubled == nu, (p, doubled, nu)
    g = int(pari.mfdim([p, 2], 1))
    gplus = Fraction(g + 1, 2) - Fraction(nu, 4)
    assert gplus == Fraction(h - doubled, 2), (p, gplus, h, doubled)

    # 6. the mirror. Classes whose cells are isometric come in pairs {i, s(i)} (conjugate maximal orders, j <-> j^p);
    #    the doubled cells are isometric to no other. s commutes with every Brandt matrix, and each curve's mode is
    #    even under s when its root number is +1 and odd (vanishing on the doubled cells) when it is -1.
    sig = list(range(h))
    for i in range(h):
        for j in range(h):
            if i != j and pari.qfisom(grams[i], grams[j]) != 0:
                assert sig[i] == i, (p, i)
                sig[i] = j
    assert all(sig[sig[i]] == i for i in range(h))
    assert sum(1 for i in range(h) if sig[i] == i) == doubled, (p, sig)
    assert all((sig[i] == i) == (rows[i][2] == 2 * rows[i][1] ** 2) for i in range(h))
    forms = {}
    for i, j, body in re.findall(rf"def q{p}_(\d+)_(\d+) \(a b c d : ℤ\) : ℤ :=\s*\n\s*(.*)", src):
        S = [[Fraction(0)] * 4 for _ in range(4)]
        for coef, x, y in re.findall(r"\(?(-?\d+)\)? \* ([abcd]) \* ([abcd])", body):
            a, b = VARS.index(x), VARS.index(y)
            if a == b:
                S[a][a] += int(coef)
            else:
                S[a][b] += Fraction(int(coef), 2)
                S[b][a] += Fraction(int(coef), 2)
        G4 = pari.matrix(4, 4, [int(2 * S[a][b]) for a in range(4) for b in range(4)])
        top = max(13, p)
        reps = [int(x) for x in pari.qfrep(G4, 2 * top, 1)]
        forms[(int(i), int(j))] = {mm: 2 * reps[2 * mm - 1] for mm in range(1, top + 1)}
    Rf = lambda i, j, mm: forms[(min(i, j), max(i, j))][mm]
    Bl = {l: [[Fraction(Rf(i, j, l), 2 * w[j]) for j in range(h)] for i in range(h)] for l in (2, 3, 5, 7, 11, 13) if l != p}
    for l in Bl:
        assert all(Bl[l][sig[i]][sig[j]] == Bl[l][i][j] for i in range(h) for j in range(h)), (p, l)
    for ai in CURVES.get(p, []):
        E = pari.ellinit(ai)
        assert int(pari.ellglobalred(E)[0]) == p
        rws = []
        for l in Bl:
            al = int(pari.ellap(E, l))
            rws += [[Bl[l][i][j] - (al if i == j else 0) for j in range(h)] for i in range(h)]
        K = pari.matker(pari.matrix(len(rws), h, [pari(str(x)) for r in rws for x in r]))
        assert int(pari.matsize(K)[1]) == 1
        psi = [Fraction(str(x)) for x in K[0]]
        eps = int(pari.ellrootno(E))
        assert all(psi[sig[i]] == (psi[i] if eps == 1 else -psi[i])
                   for i in range(h)), (p, ai, eps, psi, sig)
        parity_lines.append(f"p = {p:3d} {str(ai):24s} root number {eps:+d}: mode {'even' if eps == 1 else 'odd'} "
                            f"under the mirror")
    # 7. the mirror is the Hecke operator at the ramified prime: B(p) is the permutation matrix of s.
    Bp = [[Fraction(Rf(i, j, p), 2 * w[j]) for j in range(h)] for i in range(h)]
    assert all(Bp[i][j] == (1 if j == sig[i] else 0) for i in range(h) for j in range(h)), (p, Bp, sig)
    # 8. each prime l != p is a tree: B(l) is the adjacency matrix of the l-isogeny graph on the configurations,
    #    a finite quotient of the (l+1)-regular Bruhat-Tits tree. Integer entries, every row sum l + 1, self-adjoint
    #    for the weights 1/w, and Ramanujan: every eigenvalue other than l + 1 satisfies lambda^2 <= 4l, exactly
    #    (all roots real by Sturm; the squares of the roots lie in [0, 4l] by Sturm on the resultant).
    x, y = pari("x"), pari("y")
    for l in Bl:
        B = Bl[l]
        assert all(B[i][j].denominator == 1 and B[i][j] >= 0 for i in range(h) for j in range(h)), (p, l)
        assert all(sum(B[i]) == l + 1 for i in range(h)), (p, l)
        assert all(w[j] * B[i][j] == w[i] * B[j][i] for i in range(h) for j in range(h)), (p, l)
        P = pari.charpoly(pari.matrix(h, h, [int(B[i][j]) for i in range(h) for j in range(h)]))
        Q, r = pari.divrem(P, x - (l + 1))
        assert r == 0 and pari.subst(Q, x, l + 1) != 0, (p, l)
        if pari.poldegree(Q) > 0:
            Qs = Q / pari.gcd(Q, pari.deriv(Q))
            assert pari.polsturm(Qs) == pari.poldegree(Qs), (p, l)
            R = pari.polresultant(pari.subst(Qs, x, y), x - y ** 2, y)
            Rs = R / pari.gcd(R, pari.deriv(R))
            assert pari.polsturm(Rs, [0, 4 * l]) == pari.poldegree(Rs), (p, l)
    tree_lines.append(f"p = {p:3d}: B(p) = the mirror; l-isogeny graphs for l in {sorted(Bl)} are (l+1)-regular "
                      f"and Ramanujan")
    corner = {2: "square", 3: "hexagonal"}
    desc = "; ".join(f"kiss {r[1]}, |Aut| {r[2]}, {r[3]} facets" + (f" ({corner[r[0]]} corner)" if r[0] > 1 else "")
                     for r in rows)
    print(f"p = {p:3d}: {h} cells of volume {p}; sum 1/kiss = {Fraction(p - 1, 24)}; {doubled} doubled = nu/2; "
          f"genus X0(p)+ = {gplus}; {desc}")
print("6. the mirror pairs isometric cells, fixes exactly the doubled ones, commutes with the Brandt matrices, and:")
for line in parity_lines:
    print("   " + line)
print("7-8. the mirror is the Hecke operator at p; at each other prime the configurations form a Ramanujan graph:")
for line in tree_lines:
    print("   " + line)
print("ALL VORONOI CONFIGURATION CHECKS PASSED")
