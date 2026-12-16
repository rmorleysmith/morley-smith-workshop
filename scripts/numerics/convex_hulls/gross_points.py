"""Gross points in the simplex: equidistribution, extreme points, and the rank-two hyperplanes (docs/CONVEX-HULLS.md §2).

Setting. A prime p; the classes O_1, ..., O_h of maximal orders of the quaternion algebra ramified at p and infinity,
read from tau-track/TauTrack/TernarySplit (trace-form Gram matrices, q = 2 nrd); w_i = |O_i^x|/2. For a fundamental
discriminant D < 0 with p inert in Q(sqrt D), Gross's point is e(D) = sum_i m_i(D) [O_i], where m_i(D) is the number
of optimal embeddings of O_D into O_i modulo conjugation by O_i^x (Gross 1987, section 1; the orbits of
scripts/numerics/corners/embeddings/optimal_embeddings.py).

Method (exact). For fundamental D every embedding of O_D is optimal, and x -> y = 2x - delta (delta = D mod 2) is a
bijection from the embeddings into O_i to the vectors y of the ternary lattice S_i = {y in Z + 2 O_i : trd y = 0}
with nrd y = |D| (Gross's ternary lattice). So #Emb(O_D, O_i) is a representation number of S_i, read off one theta
series per class, and m_i(D) = #Emb(O_D, O_i) u_D / w_i with u_D = |O_D^x|/2.

Checked, exactly:
1. Calibration: #Emb agrees with the brute-force optimal-embedding count of optimal_embeddings.py for every
   fundamental D with |D| <= 103.
2. Eichler: sum_i m_i(D) = 2 h(D) for every D (p inert), and every m_i(D) is an integer.
3. The mirror: e(D) is fixed by the isometry pairing sigma of the cells (1.328): m_sigma(i)(D) = m_i(D). So e(D) lies
   in the sigma-invariant part of the simplex, of affine dimension (number of sigma-orbits) - 1.
4. Amplitudes. For each curve E of conductor p in the CURVES table, psi_E is the Brandt eigenvector (a function on the
   classes, sum_i psi(i)/w_i = 0), and t_D = sum_i m_i(D) psi(i), which is Gross's pairing <e(D), v_E>. For root
   number -1, t_D = 0 for every D (odd mode, mirror-fixed point). For root number +1, the D with t_D = 0 are listed;
   they include the eight rank-two twists of STRUCTURES 1.322.
5. Extreme points. The normalised points mu_D = e(D)/(2 h(D)), with coincident points merged, are sorted into vertices
   of their convex hull and the rest: each vertex with a rational linear functional that strictly separates it from
   all other points, each non-vertex with a rational convex combination of other points, both verified in exact
   arithmetic (the linear programs only propose them).
6. The pure points: the D whose Gross point is carried by a single sigma-orbit.
7. Dimension: the number of sigma-orbits is 1 + the total dimension of the newform orbits of level p with a_p = +1
   (root number +1; PARI's mfinit/mfeigenbasis), since B(p) is the mirror (1.329). At the levels with h = 2 the
   D with t_D = 0 are exactly the D with e(D) at the equilibrium.

Observed (floats, printed, not asserted): the distance |mu_D - mu_0| to the equilibrium mu_0 = (1/w_i)/sum_j (1/w_j)
in the norm <u, v> = sum_i u_i v_i w_i (Gross's height pairing on the Brandt module, <[O_i], [O_j]> = w_i delta_ij;
the squared distance is computed as an exact rational), its decay against |D|, and the displacement
t_D/(2 h(D) |psi|) along each psi, |psi|^2 = sum_i psi(i)^2/w_i.

Run from the workshop root:
    python -I scripts/numerics/convex_hulls/gross_points.py tau-track/TauTrack/TernarySplit [X]
X (default 5000) bounds |D|.
"""
import glob
import math
import re
import sys
from fractions import Fraction

import cypari2
import numpy as np
from scipy.optimize import linprog

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
TS = sys.argv[1]
X = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
VARS = "abcd"
LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]
CURVES = {11: [[0, -1, 1, -10, -20]], 17: [[1, -1, 1, -1, -14]], 19: [[0, 1, 1, -9, -15]],
          43: [[0, 1, 1, 0, 0]], 53: [[1, -1, 1, 0, 0]], 61: [[1, 0, 0, -2, 1]], 67: [[0, 1, 1, -12, -21]],
          73: [[1, -1, 0, 4, -3]], 89: [[1, 1, 1, -1, 0], [1, 1, 0, 4, 5]], 109: [[1, -1, 0, -8, -7]],
          113: [[1, 1, 1, 3, -4]], 163: [[0, 0, 1, -2, 1]], 197: [[0, 0, 1, -5, 4]]}
RANK_TWO = {19: [-23, -83], 11: [-47, -103], 109: [-59, -67], 67: [-83, -131]}  # STRUCTURES 1.322


def parse(body):
    S = [[Fraction(0)] * 4 for _ in range(4)]
    for coef, x, y in re.findall(r"\(?(-?\d+)\)? \* ([abcd]) \* ([abcd])", body):
        a, b = VARS.index(x), VARS.index(y)
        if a == b:
            S[a][a] += int(coef)
        else:
            S[a][b] += Fraction(int(coef), 2)
            S[b][a] += Fraction(int(coef), 2)
    return S


def level_data(p):
    src = "".join(open(f).read() for f in sorted(glob.glob(f"{TS}/Q{p}[A-Z]*.lean")))
    m = re.search(rf"def w{p} : Fin (\d+) → ℕ := !\[(.*?)\]", src)
    h, w = int(m.group(1)), [int(x) for x in m.group(2).split(",")]
    forms = {}
    for i, j, body in re.findall(rf"def q{p}_(\d+)_(\d+) \(a b c d : ℤ\) : ℤ :=\s*\n\s*(.*)", src):
        forms[(int(i), int(j))] = parse(body)
    diag = []
    for i in range(h):
        S = forms[(i, i)]
        assert all(S[a][b].denominator == 1 for a in range(4) for b in range(4))
        diag.append([[int(S[a][b]) for b in range(4)] for a in range(4)])
    return h, w, diag, forms


def bil(S, x, y):
    return sum(x[a] * S[a][b] * y[b] for a in range(len(x)) for b in range(len(y)))


def gmat(S):
    n = len(S)
    return pari.matrix(n, n, [S[a][b] for a in range(n) for b in range(n)])


def ternary(S):
    """Gram matrix (trace form) of Gross's lattice {y in Z u + 2 O : <y, u> = 0}, u a unit."""
    u = [int(t) for t in pari.qfminim(gmat(S), 2)[2][0]]
    gens = pari.matrix(4, 5, [row[k] for row in [[u[a]] + [2 * (a == b) for b in range(4)] for a in range(4)]
                              for k in range(5)])
    Bm = pari.mathnf(gens)  # 4 x 4 basis of Z u + 2 O
    r = pari.matrix(1, 4, [bil(S, u, [int(Bm[a, c]) for a in range(4)]) for c in range(4)])
    K = pari.matkerint(r)
    T = Bm * K  # 4 x 3
    Tc = [[int(T[a, c]) for a in range(4)] for c in range(3)]
    G3 = [[bil(S, Tc[c], Tc[e]) for e in range(3)] for c in range(3)]
    assert pari.matdet(gmat(G3)) > 0 and pari.matsize(K)[1] == 3
    return G3, u


def optimal_embeddings(S, d):
    """Brute force, as in optimal_embeddings.py (calibration)."""
    G = gmat(S)
    one = [int(t) for t in pari.qfminim(G, 2)[2][0]]
    delta = d % 2
    n = (delta * delta - d) // 4
    V = pari.qfminim(G, 2 * n)[2]
    count = 0
    for c in range(len(V)):
        x0 = [int(t) for t in V[c]]
        for s in (1, -1):
            x = [s * t for t in x0]
            if bil(S, x, x) != 2 * n or bil(S, x, one) != delta:
                continue
            if any(all((x[t] - a * one[t]) % k == 0 for t in range(4))
                   for k in range(2, 2 * n + 3) for a in range(k)):
                continue
            count += 1
    return count


def mirror(diag):
    h = len(diag)
    sig = list(range(h))
    for i in range(h):
        for j in range(h):
            if i != j and pari.qfisom(gmat(diag[i]), gmat(diag[j])) != 0:
                assert sig[i] == i
                sig[i] = j
    assert all(sig[sig[i]] == i for i in range(h))
    return sig


def modes(p, h, w, forms):
    """Brandt eigenvectors (functions on the classes) of the curves of conductor p, as primitive integer vectors."""
    top = 13
    reps = {}
    for (i, j), S in forms.items():
        G4 = pari.matrix(4, 4, [int(2 * S[a][b]) for a in range(4) for b in range(4)])
        r = [int(x) for x in pari.qfrep(G4, 2 * top, 1)]
        reps[(i, j)] = {mm: 2 * r[2 * mm - 1] for mm in range(1, top + 1)}
    R = lambda i, j, mm: reps[(min(i, j), max(i, j))][mm]
    Bl = {l: [[Fraction(R(i, j, l), 2 * w[j]) for j in range(h)] for i in range(h)]
          for l in (2, 3, 5, 7, 11, 13) if l != p}
    out = []
    for ai in CURVES[p]:
        E = pari.ellinit(ai)
        assert int(pari.ellglobalred(E)[0]) == p
        rows = []
        for l in Bl:
            al = int(pari.ellap(E, l))
            rows += [[Bl[l][i][j] - (al if i == j else 0) for j in range(h)] for i in range(h)]
        K = pari.matker(pari.matrix(len(rows), h, [pari(str(x)) for r in rows for x in r]))
        assert int(pari.matsize(K)[1]) == 1
        psi = [Fraction(str(x)) for x in K[0]]
        den = math.lcm(*[x.denominator for x in psi])
        psi = [int(x * den) for x in psi]
        g = math.gcd(*psi)
        psi = [x // g for x in psi]
        if psi[[x != 0 for x in psi].index(True)] < 0:
            psi = [-x for x in psi]
        assert sum(Fraction(psi[i], w[i]) for i in range(h)) == 0  # mean zero (K8)
        out.append((ai, int(pari.ellrootno(E)), psi))
    return out


def solve_exact(cols, b):
    """Solve sum_k lam_k cols[k] = b exactly (cols linearly independent); None if inconsistent."""
    n, k = len(b), len(cols)
    M = [[Fraction(cols[c][r]) for c in range(k)] + [Fraction(b[r])] for r in range(n)]
    piv_cols, r = [], 0
    for c in range(k):
        pr = next((i for i in range(r, n) if M[i][c] != 0), None)
        if pr is None:
            return None
        M[r], M[pr] = M[pr], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv_cols.append(c)
        r += 1
    if any(M[i][k] != 0 for i in range(r, n)):
        return None
    return [M[i][k] for i in range(k)]


def in_hull(x, cand, pts):
    """Exact certificate that pts[x] is a convex combination of pts[j], j in cand (proposed by a linear program)."""
    if not cand:
        return False
    A = np.array([[float(t) for t in pts[j]] + [1.0] for j in cand]).T
    b = np.array([float(t) for t in pts[x]] + [1.0])
    res = linprog(np.zeros(len(cand)), A_eq=A, b_eq=b, bounds=(0, None), method="highs-ds")
    if res.status != 0:
        return False
    for thr in (1e-9, 1e-12, 1e-7, 1e-5):
        sup = [cand[i] for i in range(len(cand)) if res.x[i] > thr]
        sol = solve_exact([list(pts[j]) + [1] for j in sup], list(pts[x]) + [1])
        if sol is not None and all(t >= 0 for t in sol):
            return True
    raise AssertionError(("in-hull claim proposed but not certified", x))


def separated(k, pts):
    """Exact certificate that pts[k] is a vertex: a rational functional maximised on pts uniquely at pts[k]."""
    N, d = len(pts), len(pts[0])
    others = [j for j in range(N) if j != k]
    A = np.array([[float(t) for t in q] for q in pts])
    diff = A[k] - A[others]
    Aub = np.hstack([-diff, np.ones((len(others), 1))])
    res = linprog(np.concatenate([np.zeros(d), [-1.0]]), A_ub=Aub, b_ub=np.zeros(len(others)),
                  bounds=[(-1, 1)] * d + [(None, 1)], method="highs")
    assert res.status == 0 and res.x[-1] > 0, (k, res.status)
    for lim in (10 ** 4, 10 ** 6, 10 ** 9, 10 ** 12):
        c = [Fraction(t).limit_denominator(lim) for t in res.x[:d]]
        ck = sum(a * b for a, b in zip(c, pts[k]))
        if all(ck > sum(a * b for a, b in zip(c, pts[j])) for j in others):
            return True
    raise AssertionError(("vertex claim not certified", k))


def hull_vertices(pts, order):
    """Vertices of conv(pts) (pts distinct, tuples of Fractions). Points are taken in the given order (far from the
    equilibrium first); a point inside the hull of the current candidates is discarded with an exact certificate, so
    conv(pts) = conv(final candidates); each final candidate is then certified a vertex against all points."""
    V = []
    for k in order:
        if not in_hull(k, V, pts):
            V.append(k)
    changed = True
    while changed:
        changed = False
        for v in list(V):
            rest = [u for u in V if u != v]
            if in_hull(v, rest, pts):
                V.remove(v)
                changed = True
    for v in V:
        assert separated(v, pts)
    return set(V)


def fit(xs, ys):
    xs, ys = np.array(xs), np.array(ys)
    a, b = np.polyfit(xs, ys, 1)
    return a, b


def main():
    summary = []
    for p in LEVELS:
        h, w, diag, forms = level_data(p)
        sig = mirror(diag)
        orbits = sorted({tuple(sorted({i, sig[i]})) for i in range(h)})
        md = modes(p, h, w, forms)
        # the sigma-invariant part has dimension 1 + (number of newforms of level p with a_p = +1, root number +1)
        mf = pari.mfinit([p, 2], 0)
        even_orbits = []
        for F, K in zip(pari.mfeigenbasis(mf), pari.mffields(mf)):
            ap = pari.lift(pari.mfcoef(F, p))
            assert ap in (1, -1)
            if ap == 1:
                even_orbits.append(int(pari.poldegree(K)))
        assert sum(even_orbits) == len(orbits) - 1, (p, even_orbits, orbits)
        terns = [ternary(S) for S in diag]
        reps = []
        for G3, _ in terns:
            r = [int(x) for x in pari.qfrep(gmat(G3), X, 1)]  # r[n - 1] = half the number of y with y^T G y = 2n
            reps.append(r)
        Ds = [D for D in range(-3, -X - 1, -1) if pari.isfundamental(D) and int(pari.kronecker(D, p)) == -1]
        mu0 = [Fraction(1, wi) / sum(Fraction(1, wj) for wj in w) for wi in w]
        rows = {}
        ncal = 0
        for D in Ds:
            emb = [2 * reps[i][-D - 1] for i in range(h)]
            if -D <= 103:
                assert emb == [optimal_embeddings(S, D) for S in diag], (p, D)
                ncal += 1
            u = {-3: 3, -4: 2}.get(D, 1)
            m = [Fraction(emb[i] * u, w[i]) for i in range(h)]
            assert all(x.denominator == 1 for x in m), (p, D, m)
            m = [int(x) for x in m]
            hD = int(pari.qfbclassno(D))
            assert sum(m) == 2 * hD, (p, D, m, hD)
            assert all(m[sig[i]] == m[i] for i in range(h)), (p, D, m, sig)
            mu = [Fraction(x, 2 * hD) for x in m]
            dist2 = sum(w[i] * (mu[i] - mu0[i]) ** 2 for i in range(h))
            ts = [sum(m[i] * psi[i] for i in range(h)) for (_, _, psi) in md]
            rows[D] = (m, hD, mu, dist2, ts)
        # amplitudes
        for (ai, eps, psi), k in zip(md, range(len(md))):
            if eps == -1:
                assert all(rows[D][4][k] == 0 for D in Ds), (p, ai)
        zeros = {}
        for (ai, eps, psi), k in zip(md, range(len(md))):
            if eps == 1:
                zeros[str(ai)] = [D for D in Ds if rows[D][4][k] == 0]
        for D in RANK_TWO.get(p, []):
            assert any(D in z for z in zeros.values()), (p, D)
        if len(orbits) == 2:  # one cusp direction: t_D = 0 exactly when e(D) is the equilibrium
            assert [D for D in Ds if rows[D][3] == 0] == list(zeros.values())[0], p
        # pure points: carried by one sigma-orbit
        pure = {}
        for D in Ds:
            supp = {tuple(sorted({i, sig[i]})) for i in range(h) if rows[D][0][i]}
            if len(supp) == 1:
                pure.setdefault(supp.pop(), []).append(D)
        # hull in orbit coordinates (drop the last orbit: affine chart)
        loc = {}
        for D in Ds:
            mu = rows[D][2]
            key = tuple(sum(mu[i] for i in o) for o in orbits)[:-1]
            loc.setdefault(key, []).append(D)
        keys = list(loc)
        far = sorted(range(len(keys)), key=lambda k: -rows[loc[keys[k]][0]][3])
        V = hull_vertices(keys, far)
        vert_Ds = sorted((loc[keys[k]] for k in V), key=lambda L: -L[0])
        # observed decay
        big = [D for D in Ds if -D >= 50]
        at_eq = [D for D in Ds if rows[D][3] == 0]  # e(D) exactly at the equilibrium
        bigp = [D for D in big if rows[D][3] != 0]
        a_dist, _ = fit([math.log(-D) for D in bigp], [0.5 * math.log(float(rows[D][3])) for D in bigp])
        psi_fits = []
        for (ai, eps, psi), k in zip(md, range(len(md))):
            if eps != 1:
                continue
            npsi = math.sqrt(sum(psi[i] ** 2 / w[i] for i in range(h)))
            pts = [(math.log(-D), math.log(abs(rows[D][4][k]) / (2 * rows[D][1] * npsi))) for D in big if rows[D][4][k]]
            a_psi, _ = fit(*zip(*pts))
            psi_fits.append((ai, a_psi))
        # dyadic windows: mean of dist^2 sqrt|D| and max of dist |D|^(1/4)
        windows = []
        lo = 64
        while lo < X:
            W = [D for D in Ds if lo <= -D < 2 * lo]
            if W:
                windows.append((lo, len(W), sum(float(rows[D][3]) * math.sqrt(-D) for D in W) / len(W),
                                max(math.sqrt(float(rows[D][3])) * (-D) ** 0.25 for D in W)))
            lo *= 2
        rms = [(math.log(1.5 * lo), 0.5 * math.log(a / math.sqrt(1.5 * lo))) for lo, n, a, b in windows if lo >= 128]
        a_rms = fit(*zip(*rms))[0] if len(rms) >= 2 else float("nan")
        doubled = [i for i in range(h) if sig[i] == i]
        print(f"p = {p}: h = {h}, w = {w}, mirror {sig} ({len(doubled)} doubled, {len(orbits)} orbits, hull dimension "
              f"<= {len(orbits) - 1}); {len(Ds)} inert fundamental D, |D| <= {X}; calibrated at {ncal} D")
        print(f"   even newform orbits (a_p = +1), dimensions {even_orbits}: sum = number of orbits - 1")
        for (ai, eps, psi), k in zip(md, range(len(md))):
            line = f"   curve {ai}: root number {eps:+d}, psi = {psi}"
            if eps == 1:
                z = zeros[str(ai)]
                line += f"; t_D = 0 at {len(z)} D: {z[:15]}{' ...' if len(z) > 15 else ''}"
                cnt = [(X >> k, sum(1 for D in z if -D <= X >> k), sum(1 for D in Ds if -D <= X >> k)) for k in range(4, -1, -1)]
                sl = fit([math.log(a) for a, b, c in cnt], [math.log(max(b, 1)) for a, b, c in cnt])[0]
                line += (f"\n      zero counts (X', #t_D = 0, #D) for |D| <= X': {cnt}; observed growth ~ X'^{sl:.2f}")
            else:
                line += "; t_D = 0 for every D (odd mode)"
            print(line)
        print(f"   pure points (one orbit): " + "; ".join(f"orbit {o} (w = {w[o[0]]}): {len(L)} D, {L[:5]}"
                                                           f"{', ..., ' + str(L[-1]) if len(L) > 5 else ''}"
                                                           for o, L in sorted(pure.items())))
        unreached = [o for o in orbits if o not in pure]
        print(f"   orbits never carrying a whole Gross point (|D| <= {X}): {unreached}")
        vlist = sorted((L[0] for L in vert_Ds), reverse=True)
        pure_loc = all(len({tuple(sorted({i, sig[i]})) for i in range(h) if rows[L[0]][0][i]}) == 1 for L in vert_Ds)
        print(f"   hull of {len(keys)} distinct points: {len(V)} vertices (certified), "
              f"{'all pure' if pure_loc else 'not all pure'}; first D at each vertex: {vlist[:40]}"
              f"{' ...' if len(vlist) > 40 else ''}")
        print(f"   max |D| at a vertex: {max(-L[0] for L in vert_Ds)}; e(D) exactly at the equilibrium: {len(at_eq)} D, "
              f"{at_eq[:15]}{' ...' if len(at_eq) > 15 else ''}")
        print(f"   observed: |mu_D - mu_0| ~ |D|^{a_dist:.3f} (least squares, |D| >= 50), RMS over dyadic windows "
              f"~ |D|^{a_rms:.3f}; "
              + ", ".join(f"displacement along psi({ai[3:]}) ~ |D|^{a:.3f}" for ai, a in psi_fits))
        print("   observed windows [lo, 2lo): (count, mean dist^2 sqrt|D|, max dist |D|^(1/4)): "
              + "; ".join(f"{lo}: ({n}, {a:.3f}, {b:.3f})" for lo, n, a, b in windows))
        summary.append((p, h, len(orbits), len(Ds), len(V), a_dist, a_rms))
    print("SUMMARY (p, h, sigma-orbits, #D, #hull vertices; fitted exponents of the distance: pointwise, windowed RMS):")
    for s in summary:
        print("   ", s[:5], f"{s[5]:.3f} {s[6]:.3f}")
    print("ALL GROSS-POINT CHECKS PASSED")


if __name__ == "__main__":
    main()
