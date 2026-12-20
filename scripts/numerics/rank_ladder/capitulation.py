"""Class field point probes. Run from scripts/numerics/rank_ladder with cypari2.
All certificates use exact arithmetic. --analytic prints separate numerical diagnostics.
"""

import json
import sys

import numpy as np
from cypari2 import Pari

P = Pari()
P.allocatemem(512000000, silent=True)
P.set_real_precision(39)
CURVES = {
    17: [1, -1, 1, -1, -14],
    73: [1, -1, 0, 4, -3],
    89: [1, 1, 0, 4, 5],
    113: [1, 1, 1, 3, -4],
}
DEFAULT = [
    139,
    283,
    907,
    23,
    31,
    107,
    211,
    379,
    643,
    227,
    619,
    787,
    1051,
    199,
    823,
    419,
]


def additional(rows):
    """Visit all remaining (level, q, index) pairs with a vanishing character."""
    for line in rows:
        if not line.startswith("{"):
            continue
        row = json.loads(line)
        N, q = row["N"], row["q"]
        if (N == 17 and q in DEFAULT) or (N, q) in [(73, 31), (89, 23), (113, 59)]:
            continue
        for item in row["X"]:
            yield N, q, item["index"]


def field(q, degree=None):
    f = P.polredabs(P.quadhilbert(-q))
    if degree and degree < f.poldegree():
        f = P.polredabs(P.nfsubfields(f, degree, 1)[0])
    if q in (139, 23):
        f = P("x^3-8*x-9" if q == 139 else "x^3-x-1")
    if q == 199 and degree == 3:
        original = P("x^3-x^2-4*x-3")
        assert P.polredabs(original) == f
        f = original
    n = int(f.poldegree())
    assert P.polisirreducible(f) and P.nfdisc(f) == (-q) ** ((n - 1) // 2)
    # Certify the unramified cyclic extension independently of the
    # construction polynomial. Compositum has relative discriminant 1.
    (g,) = P.polcompositum(f, P("x") ** 2 + q)
    assert g.poldegree() == 2 * n and P.nfdisc(g) == (-q) ** n
    G = P.galoisinit(g)
    assert len(G[5]) == 2 * n
    assert any(
        len({power_image(u, i) for i in range(n)}) == n and power_image(u, n) == 0
        for u in G[5]
    )
    return f.subst("x", "a")


def power_image(u, i):
    # PARI gives the regular permutations with one-based labels.
    x = 0
    for _ in range(i):
        x = int(u[x]) - 1
    return x


def sieve(f, E, basis, bound, dens):
    """A rational degree-one residue at good odd t excludes nonsquare ordinates."""
    bad = []
    for t in map(int, P.primes([3, 250])):
        if any(int(P.denominator(b.lift(), 1)) % t == 0 for b in basis):
            continue
        if int(f.poldisc()) % t == 0 or int(E.disc()) % t == 0:
            continue
        good = np.array(
            [
                P.kronecker(4 * x**3 + E[5] * x * x + 2 * E[6] * x + E[7], t) >= 0
                for x in range(t)
            ]
        )
        for a in map(int, f.polrootsmod(t)):
            v = np.array([int(P.lift(b.lift().subst("a", P.Mod(a, t)))) for b in basis])
            bad.append((t, v, good))
    n = len(basis)
    width = 2 * bound + 1
    for d in dens:
        for start in range(0, width**n, 200000):
            ids = np.arange(start, min(start + 200000, width**n))
            coords = np.column_stack(
                [(ids // width**i) % width - bound for i in range(n)]
            )
            if d == 2:
                coords = coords[(coords % 4 != 0).any(axis=1)]
            for t, v, good in bad:
                coords = coords[good[(coords @ v * pow(d * d, -1, t)) % t]]
                if not len(coords):
                    break
            for u in coords.tolist():
                yield sum(x * b for x, b in zip(u, basis)) / (d * d)


def witnesses(E, f, pts):
    """Linear functionals E(F)/l -> F_l from degree-one reductions with l || #E(k).
    l absent from torsion by one other reduction. Rows record coordinates on a line.
    """
    best = []
    for l in (3, 5, 7, 11):
        rows, cert, no_tors = [], [], None
        for t in map(int, P.primes([5, 1500])):
            if t == l or int(E.disc()) % t == 0 or int(f.poldisc()) % t == 0:
                continue
            roots = f.polrootsmod(t)
            if not len(roots):
                continue
            et = P.ellinit(list(E)[:5], t)
            order = int(et.ellcard())
            if order % l:
                if not no_tors:
                    no_tors = (t, int(roots[0]), order)
                continue
            if order % (l * l) == 0:
                continue
            for a in roots:
                if any(
                    int(P.denominator(c.lift(), 1)) % t == 0 for pt in pts for c in pt
                ):
                    continue
                ps = [[c.lift().subst("a", a) for c in pt] for pt in pts]
                assert all(et.ellisoncurve(pt) for pt in ps)
                images = [et.ellmul(pt, order // l) for pt in ps]
                gen = next((pt for pt in images if len(pt) > 1), None)
                if gen is None:
                    continue
                multiples = [et.ellmul(gen, i) for i in range(l)]
                row = [multiples.index(pt) for pt in images]
                mat = P.matrix(
                    len(rows) + 1, len(pts), [v for r in rows + [row] for v in r]
                )
                if P.matrank(P.Mod(mat, l)) > len(rows):
                    rows.append(row)
                    cert.append((t, int(a), order, row))
            if len(rows) == len(pts) and no_tors:
                break
        if no_tors and len(rows) > len(best):
            best, proof = rows, (l, no_tors, cert)
    return (len(best), proof if best else [])


def dual_search(level, E, N, basis, f, bound):
    """Minimal models of the rational 2-isogenous curves.
    Center X on the kernel and complete the square, giving X(X²+A X+B).
    The dual sends X to X+A+B/X relative to the target two-torsion root.
    """
    model, t, four_r = {
        17: ([1, -1, 1, -6, -4], -1, 11),
        73: ([1, -1, 0, -1, 0], 0, 3),
        89: ([1, 1, 0, -1, 0], 0, -5),
        113: ([1, 1, 1, -2, -2], -1, 3),
    }[level]
    U = P.ellinit(model, N)
    A = 3 * t + U[5] / 4
    B = 3 * t * t + U[5] * t / 2 + U[6] / 2
    for x in sieve(f, U, basis, bound, [1, 2]):
        if x == t or not U.ellordinate(x):
            continue
        X = x - t
        u = P(four_r) / 4 + X + A + B / X
        yield [u, E.ellordinate(u)[0]]


def ideal_search(level, E, N, f, limit):
    """Small boxes in fractional ideals J^(-2), allowing nonrational denominators."""
    for ideals in P.ideallist(N, limit, 4):
        for J in ideals:
            A = P.idealpow(N, J, -2)
            basis = [P.nfbasistoalg(N, b) for b in A * P.qflll(A)]
            for x in sieve(f, E, basis, 12, [1]):
                ys = E.ellordinate(x)
                if ys:
                    yield [x, ys[0]]
            yield from dual_search(level, E, N, basis, f, 12)


def pair_traces(E, N, f, pts, relative_to=None):
    # Each quadratic factor pairs two conjugates. The chord through them
    # is defined over the reflection field. Keep its third intersection.
    poly = f.subst("a", "x")
    factors = [g for g in P.nffactor(N, poly)[0] if g.poldegree() == 2]
    if relative_to:
        # Keep only the other roots inducing the same subfield embedding.
        ((_, b),) = P.nfsubfields(poly, relative_to)
        image = b.subst("x", P.Mod(P("a"), f))
        factors = [g for g in factors if P.Mod(b - image, g) == 0]
        assert 2 * len(factors) + 1 == f.poldegree() // relative_to
    for g in factors:
        for pt in pts:
            x, y = [P.lift(P.Mod(c.lift().subst("a", "x"), g)) for c in pt]
            if x.poldegree() != 1:
                continue
            slope = y.polcoef(1) / x.polcoef(1)
            intercept = y.polcoef(0) - slope * x.polcoef(0)
            X = (
                slope**2
                + E[0] * slope
                - E[1]
                - (2 * x.polcoef(0) - x.polcoef(1) * g.polcoef(1))
            )
            yield [X, slope * X + intercept]


def trace_checks(level, q, E, N, f, pts):
    n = int(f.poldegree())
    if q in (199, 823) and n == 9 and level == 17:
        thirds = list(pair_traces(E, N, f, pts, relative_to=3))
        assert len(thirds) == len(pts)
        assert all(E.ellmul(E.ellsub(pt, T), 4) == [0] for pt, T in zip(pts, thirds))
    if (level, q, n) == (73, 751, 15):
        # An exact new point survives at degree 15. Its quintic trace
        # vanishes and its cubic trace and a cubic point are independent.
        R = next(pt for pt in pts if pt[0].minpoly().poldegree() == 15)
        S = next(pt for pt in pts if pt[0].minpoly().poldegree() == 3)
        assert S[1].minpoly().poldegree() in [1, 3]
        T = R
        others = list(pair_traces(E, N, f, [R], relative_to=3))
        assert len(others) == 2
        for U in others:
            T = E.ellsub(T, U)
        assert T[0].minpoly().poldegree() == 3 and T[1].minpoly().poldegree() in [1, 3]
        assert witnesses(E, f, [T, S])[0] == 2
        (U,) = pair_traces(E, N, f, [R], relative_to=5)
        assert E.ellsub(R, U) == [0]
        assert witnesses(E, f, [E.ellsub(E.ellmul(R, 5), T)])[0] == 1


def split_rows(pts, f):
    for t, values in [(41, [[1, 1], [1, 0], [1, 2]]), (283, [[1, 1], [2, 2], [0, 0]])]:
        e = P.ellinit(CURVES[17], t)
        n = int(e.ellcard())
        assert n % 3 == 0 and n % 9
        roots = sorted(map(int, f.polrootsmod(t)))
        assert len(roots) == 3
        rows = [
            [
                e.ellmul([c.lift().subst("a", P.Mod(a, t)) for c in pt], n // 3)
                for pt in pts
            ]
            for a in roots
        ]
        unit = rows[0][0]
        assert len(unit) > 1
        assert all(
            rows[i][j] == e.ellmul(unit, values[i][j])
            for i in range(3)
            for j in range(2)
        )


def run(
    q, level=17, degree=None, override=None, bound=None, analytic=False, dual=False
):
    f = field(q, degree) if override is None else override
    n = int(f.poldegree())
    N = P.nfinit(f)
    E = P.ellinit(CURVES[level], N)
    a = P.Mod(P("a"), f)
    basis = (
        [a**i for i in range(n)]
        if n == 3 and override is None
        else [P.Mod(b, f) for b in N.nf_get_zk()]
    )
    if bound is None:
        bound = {3: 12, 5: 7, 9: 2}[n]
    pts, tors = [], []
    for x in sieve(f, E, basis, bound, [1, 2]):
        ys = P.ellordinate(E, x)
        if ys:
            pt = [x, ys[0]]
            assert E.ellisoncurve(pt)
            if E.ellmul(pt, 4) != [0]:
                pts.append(pt)
            else:
                tors.append(str(x.lift()))
    if q in (823, 907, 1051, 167) and level == 17 and (n != 3 or q != 823):
        pts.extend(dual_search(level, E, N, basis, f, bound if q != 167 else 50))
    if dual:
        pts.extend(dual_search(level, E, N, basis, f, bound))
    limit = 0
    if n == 3 and (
        q == 167
        or (level, q)
        in [
            (73, 431),
            (73, 743),
            (73, 751),
            (73, 907),
            (89, 499),
            (113, 499),
            (113, 907),
        ]
    ):
        limit = 80 if q == 167 else 200 if (level, q) == (113, 499) else 22
        pts.extend(ideal_search(level, E, N, f, limit))
    if (level, q, n) == (113, 907, 3):
        # In the two-descent coordinate 4x-3 = u*z^2 this comes
        # from a numerator and denominator box of radius five.
        u = (4 * a**2 + 7 * a - 13) * (16 * a**2 + 7 * a - 109)
        z = (2 - 2 * a) / (4 + 2 * a + 5 * (a**2 + a - 5))
        x = (3 + u * z**2) / 4
        pts.append([x, E.ellordinate(x)[0]])
    if (q in (199, 823) and n == 9) or (dual and n in (5, 15)):
        pts.extend(list(pair_traces(E, N, f, pts)))
    assert all(E.ellisoncurve(pt) for pt in pts)
    pts = [
        pt for i, pt in enumerate(pts) if E.ellmul(pt, 4) != [0] and pt not in pts[:i]
    ]
    trace_checks(level, q, E, N, f, pts)
    if q == 419 and level == 17 and n == 3:
        specified = [
            [a + 1, -(a**2) + 2 * a + 3],
            [a**2 + 5 * a + 9, -13 * a**2 - 25 * a - 15],
        ]
        assert all(E.ellisoncurve(pt) and pt in pts for pt in specified)
        assert witnesses(E, f, specified)[0] == 2
        if analytic:
            print(
                "Numerical 17 419 cubic det",
                float(P.matdet(P.ellheightmatrix(E, specified))),
                flush=True,
            )
    if q == 199 and n == 3 and level == 17 and bound == 12:
        assert not pts
    if q == 139 and level == 17:
        pts0 = [
            [3 * a**2 - 5, -13 * a**2 - 9 * a + 15],
            [3 * a + 1, -9 * a**2 + 6 * a + 37],
            [-(a**2) + 3 * a + 5, -4 * a**2 + 4 * a + 21],
            [-(a**2) + 2 * a + 7, -3 * a**2 + 5 * a + 15],
        ]
        assert all(
            E.ellisoncurve(pt) and any(pt[0] == r[0] for r in pts) for pt in pts0
        )
        pts = pts0 + [pt for pt in pts if pt[0] not in [r[0] for r in pts0]]
        assert witnesses(E, f, [pts[0], pts[2]])[0] == 2
        split_rows([pts[0], pts[2]], f)
    if q == 23 and level == 17 and bound == 12:
        assert not pts and set(tors) == {"7", "11/4"}
    rank, cert = witnesses(E, f, pts) if pts else (0, [])
    out = {
        "level": level,
        "q": q,
        "field": str(f),
        "bound": bound,
        "dual_search": dual
        or (q in (823, 907, 1051, 167) and level == 17 and (n != 3 or q != 823)),
        "ideal_norm_bound": limit,
        "torsion_x": tors,
        "rank_lower": rank,
        "points": [[str(c.lift()) for c in pt] for pt in pts],
        "proof": cert,
    }
    print(json.dumps(out), flush=True)
    if analytic and q == 139:
        print(
            "Numerical heights",
            [float(E.ellheight(pt)) for pt in pts],
            "det",
            float(P.matdet(P.ellheightmatrix(E, [pts[0], pts[2]]))),
            flush=True,
        )
    if analytic and n == 3 and q in (139, 23, 199, 419):
        print(
            "Numerical",
            level,
            q,
            n,
            "heights",
            [float(E.ellheight(pt)) for pt in pts[:6]],
            "order",
            P.lfunorderzero(E),
            "jets",
            [float(P.lfun(E, 1, j)) for j in range(3)],
            flush=True,
        )

    return rank


if __name__ == "__main__":
    if "--additional" in sys.argv:
        for N, q, n in additional(sys.stdin):
            rank = run(q, N, degree=n, bound={3: 60, 5: 10, 15: 1}[n], dual=True)
            # The second cubic witness at (73,751) comes from the degree-15 trace.
            assert rank >= (1 if (N, q, n) == (73, 751, 3) else {3: 2, 5: 4, 15: 6}[n])
        sys.exit()
    E = P.ellinit(CURVES[17])
    assert E.elldivpol(3) == P("3*x^4-3*x^3-3*x^2-165*x+41")
    assert E.elldivpol(3).polisirreducible() and E.elldivpol(5).polisirreducible()
    assert P.polredabs(P("x^3-8*x-9")) == P.polredabs(P.quadhilbert(-139))
    for q in DEFAULT:
        b = {907: 40, 619: 10, 1051: 14, 823: 3}.get(q)
        rank = run(q, bound=b, analytic="--analytic" in sys.argv)
        if q in (139, 283, 907, 643):
            assert rank >= 2
        if q in (227, 619, 787, 1051):
            assert rank >= 4
        if q in (199, 823):
            assert rank >= 6
        if q in (199, 823, 419):
            run(q, degree=3, analytic="--analytic" in sys.argv)
    for N, q in [(73, 31), (89, 23), (113, 59)]:
        assert P.ellinit(CURVES[N]).elldivpol(3).polisirreducible()
        r = run(q, N, bound=25)
        assert r >= 2
    for l in (59, 149):
        disc = -167 * l * l
        fs = P.nflist([3, 2], -disc, 1)
        assert len(fs) == 1 and P.nfdisc(fs[0]) == disc
        E2 = P.ellinit(CURVES[17])
        ap = int(E2.ellap(l))
        size = (l + 1) ** 2 - ap**2
        assert (size % 3 == 0) == (l == 59)
        print(
            json.dumps({"l": l, "ap": ap, "order_residue_degree_two": size}), flush=True
        )
        run(167, override=fs[0].subst("x", "a"), bound=115)
