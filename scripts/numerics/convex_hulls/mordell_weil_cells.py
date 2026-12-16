"""Mordell-Weil lattices of the rank-two and rank-three twists, and their Voronoi cells (docs/CONVEX-HULLS.md §3).

The curves: the eight rank-two twists of STRUCTURES 1.322 (docs/RANK-TWO.md §2.1) and the four rank-three twists of
1.323 (docs/RANK-THREE.md §2), each the minimal model of elltwist(E_0, D).

Checked, exactly:
1. The minimal model and the conductor agree with the corpus tables, and the corpus generators lie on the curve.
2. ellrank returns rank r (2 or 3) with r independent points; ellsaturation saturates them at every prime <= SAT.
3. Each corpus generator is an integer combination of the saturated, reduced basis, verified by point arithmetic (the
   integer coefficients are proposed by the height pairing, then the point identity is checked exactly). The change
   of basis has determinant +-1, so the corpus generators are a basis, except at 11a1 x chi_-1007, where the
   determinant is +-3: the corpus generators there span a sublattice of index 3 (and their regulator is 9 Reg).

Computed (floats, not asserted): the Neron-Tate height Gram matrix (ellheightmatrix, PARI's normalisation, the one in
the BSD formula), the regulator, a reduced basis, the Selling parameters of an obtuse superbase, and the Voronoi cell.
In rank 2 the cell is a hexagon unless the reduced basis is orthogonal (then a rectangle), and the lattice's shape
tau = (<b1,b2> + i sqrt(Reg))/<b1,b1> lies in the closed modular triangle |Re tau| <= 1/2, |tau| >= 1. In rank 3 the
cell is one of Fedorov's five parallelohedra, read off the number of facets (Voronoi-relevant vectors) and vertices:
truncated octahedron (14, 24), elongated dodecahedron (12, 18), rhombic dodecahedron (12, 14), hexagonal prism (8, 12),
cuboid (6, 8). Its volume is sqrt(Reg).

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/convex_hulls/mordell_weil_cells.py
"""
import itertools
import math

import cypari2
import numpy as np

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
pari.set_real_precision(60)
SAT = 200

BASE = {11: [0, -1, 1, -10, -20], 17: [1, -1, 1, -1, -14], 19: [0, 1, 1, -9, -15], 37: [0, 1, 1, -23, -50],
        67: [0, 1, 1, -12, -21], 109: [1, -1, 0, -8, -7]}
# (N, D): (minimal model, conductor, corpus generators)
TWISTS = {
    (19, -23): ([0, 1, 1, -4937, 140415], 10051, ["[15, 264]", "[61, 264]"]),
    (11, -47): ([0, -1, 1, -22826, 2411880], 24299, ["[63, 1104]", "[110, 1104]"]),
    (11, -103): ([0, 1, 1, -109626, 25268182], 116699, ["[343, 5304]", "[3742, 228093]"]),
    (19, -83): ([0, 1, 1, -64297, 6654710], 130891, ["[-194, 3444]", "[469/4, 6885/8]"]),
    (109, -59): ([1, -1, 1, -28501, 1861954], 379429, ["[-44, 1762]", "[1726, 70497]"]),
    (67, -83): ([0, 1, 1, -84964, 9506756], 461563, ["[304, 3444]", "[-28, -3445]"]),
    (109, -67): ([1, -1, 1, -36754, 2725454], 489301, ["[218, 2135]", "[1024/9, 695/27]"]),
    (67, -131): ([0, 1, 1, -211652, 37418448], 1149787, ["[-306, 8580]", "[741/4, 17157/8]"]),
    (37, -139): ([0, -1, 1, -450823, 112971139], 714877, ["[1901/4, 19317/8]", "[649, 9660]", "[-5279/9, 357425/27]"]),
    (11, -824): ([0, -1, 0, -438505, 202583963], 7468736,
                 ["[2438, 116699]", "[-28931/36, 1283689/216]", "[6566/25, 1283689/125]"]),
    (11, -1007): ([0, -1, 1, -10478506, 23650617880], 11154539,
                  ["[-937, 180680]", "[-512, 169944]", "[31553, 5577269]"]),
    (17, -1131): ([1, -1, 0, -879423, 20118824090], 21745737,
                  ["[-1718, 129532]", "[-94, 142176]", "[787082, 697886236]"]),
}
# The corpus generators of 11a1 x chi_-1007 (docs/RANK-THREE.md §2) span a sublattice of index 3.
INDEX = {(11, -1007): 3}
NAME = {11: "11a1", 17: "17a1", 19: "19a1", 37: "37b1", 67: "67a1", 109: "109a1"}


def lin_comb(E, coeffs, basis):
    R = pari("[0]")
    for c, B in zip(coeffs, basis):
        R = pari.elladd(E, R, pari.ellmul(E, B, c))
    return R


def selling(G):
    """Obtuse superbase by Selling's reduction on a real Gram matrix G (r = 2 or 3). Returns the superbase as integer
    coefficient vectors and the Selling parameters p_ij = -v_i . v_j (i < j)."""
    r = len(G)
    V = [np.eye(r, dtype=int)[k] for k in range(r)] + [-np.ones(r, dtype=int)]
    ip = lambda a, b: float(a @ G @ b)
    for _ in range(1000):
        bad = [(i, j) for i in range(r + 1) for j in range(i + 1, r + 1) if ip(V[i], V[j]) > 1e-40]
        if not bad:
            break
        i, j = bad[0]
        Vi = V[i].copy()
        for k in range(r + 1):
            if k not in (i, j):
                V[k] = V[k] + Vi
        V[i] = -Vi
    else:
        raise RuntimeError("Selling reduction did not stop")
    params = {(i, j): -ip(V[i], V[j]) for i in range(r + 1) for j in range(i + 1, r + 1)}
    return V, params


def voronoi(G):
    """Voronoi-relevant vectors and cell vertices of the lattice with real Gram matrix G (float look)."""
    r = len(G)
    Gp = pari.matrix(r, r, [pari(str(G[a][b])) for a in range(r) for b in range(r)])
    rng = range(-3, 4)
    best = {}
    for v in itertools.product(rng, repeat=r):
        if not any(v):
            continue
        key = tuple(x % 2 for x in v)
        if not any(key):
            continue
        n = float(np.array(v) @ G @ np.array(v))
        best.setdefault(key, []).append((n, v))
    rel = []
    for key, L in best.items():
        L.sort()
        m = L[0][0]
        mins = [v for n, v in L if n < m * (1 + 1e-9)]
        if len(mins) == 2:  # +-v
            rel += mins
    # vertices: points x with 2 <x, v> = <v, v> on >= r relevant v and <= on all
    Gn = np.array(G, dtype=float)
    R = [np.array(v, dtype=float) for v in rel]
    verts = []
    for S in itertools.combinations(range(len(R)), r):
        A = np.array([2 * (Gn @ R[k]) for k in S])
        if abs(np.linalg.det(A)) < 1e-9:
            continue
        b = np.array([R[k] @ Gn @ R[k] for k in S])
        x = np.linalg.solve(A, b)
        if all(2 * (Gn @ v) @ x <= v @ Gn @ v + 1e-9 for v in R):
            if not any(np.linalg.norm(x - y) < 1e-7 for y in verts):
                verts.append(x)
    return rel, verts


TYPES3 = {(14, 24): "truncated octahedron", (12, 18): "elongated dodecahedron", (12, 14): "rhombic dodecahedron",
          (8, 12): "hexagonal prism", (6, 8): "cuboid"}

for (N, D), (model, cond, gens) in TWISTS.items():
    E0 = pari.ellinit(BASE[N])
    E = pari.ellinit(pari.ellminimalmodel(pari.ellinit(pari.elltwist(E0, D))))
    assert [int(x) for x in E[:5]] == model, (N, D, E[:5])
    assert int(pari.ellglobalred(E)[0]) == cond, (N, D)
    corpus = [pari(g) for g in gens]
    assert all(pari.ellisoncurve(E, P) for P in corpus)
    rk = pari.ellrank(E)
    r = int(rk[0])
    assert r == int(rk[1]) == len(gens), (N, D, rk[:2])
    pts = list(pari.ellsaturation(E, rk[3], SAT))
    H = pari.ellheightmatrix(E, pts)
    assert abs(float(pari.matdet(H))) > 1e-10  # independent
    # LLL-reduce the saturated basis
    U = pari.qflllgram(H)
    basis = [lin_comb(E, [int(U[a, c]) for a in range(r)], pts) for c in range(r)]
    Hb = pari.ellheightmatrix(E, basis)
    G = [[float(Hb[a, b]) for b in range(r)] for a in range(r)]
    # corpus generators as integer combinations of the reduced basis, checked exactly
    Hinv = pari.matsolve(Hb, pari.matid(r))
    M = []
    for P in corpus:
        hv = pari.matrix(r, 1, [(pari.ellheight(E, pari.elladd(E, P, B)) - pari.ellheight(E, P)
                                 - pari.ellheight(E, B)) / 2 for B in basis])
        c = Hinv * hv
        ci = [int(pari.round(c[a, 0])) for a in range(r)]
        assert max(abs(float(c[a, 0]) - ci[a]) for a in range(r)) < 1e-20
        assert lin_comb(E, ci, basis) == P, (N, D, P)  # exact point identity
        M.append(ci)
    detM = int(pari.matdet(pari.matrix(r, r, [x for row in M for x in row])))
    assert abs(detM) == INDEX.get((N, D), 1), (N, D, detM)
    reg = float(pari.matdet(Hb))
    V, sp = selling(np.array(G))
    rel, verts = voronoi(G)
    sp_min, sp_max = min(sp.values()), max(sp.values())
    label = f"{NAME[N]} x chi_{D}"
    if abs(detM) == 1:
        idx = f"corpus generators = reduced basis up to GL_{r}(Z) (det {detM:+d}, exact)"
    else:
        idx = (f"the corpus generators span a sublattice of index {abs(detM)} (exact); corpus regulator = "
               f"{abs(detM) ** 2} Reg")
    print(f"{label}: conductor {cond}, rank {r}, saturated at primes <= {SAT}; {idx}")
    print(f"   reduced basis: " + ", ".join(str(P) for P in basis))
    print(f"   reduced Gram (Neron-Tate): " + "; ".join("[" + ", ".join(f"{x:.6f}" for x in row) + "]" for row in G))
    print(f"   Reg = {reg:.9f}, cell volume sqrt(Reg) = {math.sqrt(reg):.6f}; Selling parameters "
          + ", ".join(f"{v:.6f}" for v in sp.values()) + f" (min/max = {sp_min / sp_max:.4f})")
    if r == 2:
        b11, b12, b22 = G[0][0], G[0][1], G[1][1]
        tau = complex(b12 / b11, math.sqrt(reg) / b11)
        if tau.real > 0.5:
            tau = tau - 1
        if tau.real < -0.5:
            tau = tau + 1
        shape = "hexagon" if len(rel) == 6 else ("rectangle" if len(rel) == 4 else f"{len(rel)} facets?")
        print(f"   Voronoi cell: {shape} ({len(rel)} relevant vectors, {len(verts)} vertices); shape "
              f"tau = {tau.real:+.6f} + {tau.imag:.6f} i, |tau| = {abs(tau):.6f}")
    else:
        t = TYPES3.get((len(rel), len(verts)), "?")
        zeros = [k for k, v in sp.items() if v < 1e-9 * sp_max]
        print(f"   Voronoi cell: {t} ({len(rel)} facets, {len(verts)} vertices); zero Selling parameters: {zeros}")
print("MORDELL-WEIL CHECKS PASSED (exact parts asserted; Gram matrices and cells are floats)")
