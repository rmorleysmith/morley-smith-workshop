"""Tier 0, saved unramified points only. Exact reduction tests and numerical heights."""

import json
from fractions import Fraction
from itertools import combinations
from math import lcm, prod

from capitulation import pair_traces, power_image
from cubic_pairing import CURVES, DATA, P


def orbit(f, d, q, E, pts, p, target):
    h, a, _, _ = P.polcompositum(f.subst("a", "x"), P("x") ** 2 + q, 1)[0]
    G = P.galoisinit(h)
    u = next(
        u
        for u in G[5]
        if len({power_image(u, i) for i in range(d)}) == d and power_image(u, d) == 0
    )
    auto = P.galoispermtopol(G, u)
    roots = [a]
    for _ in range(1, d):
        roots.append(roots[-1].lift().subst("x", P.Mod(auto, h)))
    assert len(set(map(str, roots))) == d
    bad = int(h.poldisc() * E.disc())
    rows = []
    cert = []

    def rank(v):
        if not v:
            return 0
        return int(
            P.matrank(P.Mod(P.matrix(len(v), len(v[0]), [e for r in v for e in r]), p))
        )

    for t in map(int, P.primes([5, 50000])):
        if t == p or not bad % t or P.kronecker(-q, t) != 1:
            continue
        if int(E.ellap(t)) % p != (t + 1) % p:
            continue
        n = int(t + 1 - E.ellap(t))
        if n % (p * p) == 0:
            continue
        r = h.polrootsmod(t)
        if len(r) != 2 * d:
            continue
        if any(P.denominator(z.lift(), 1) % t == 0 for pt in pts for z in pt):
            continue
        U = P.ellinit(list(E)[:5], t)
        for y in r[:2]:
            ar = [z.lift().subst("x", y) for z in roots]
            assert len(set(map(str, ar))) == d and all(f.subst("a", b) == 0 for b in ar)
            imgs = [
                U.ellmul([z.lift().subst("a", b) for z in pt], n // p)
                for pt in pts
                for b in ar
            ]
            gen = next((v for v in imgs if len(v) > 1), None)
            if gen is None:
                continue
            vals = [U.ellmul(gen, i) for i in range(p)]
            v = [vals.index(w) for w in imgs]
            for k in range(d):
                row = [
                    v[i * d + (j + k) % d] for i in range(len(pts)) for j in range(d)
                ]
                if rank(rows + [row]) > len(rows):
                    cert.append([t, int(y), k])
                    rows.append(row)
            if len(rows) >= target:
                break
        if len(rows) >= target:
            break
    best = None
    for i, j in combinations(range(len(pts)), 2):
        if rank([v[i * d : i * d + d] + v[j * d : j * d + d] for v in rows]) == target:
            best = [i, j]
            break
    assert len(rows) == target
    if len(pts) > 1:
        assert best is not None
    return {"p": p, "rank": len(rows), "pair": best, "tests": cert}


def run(row, jets):
    q = row["q"]
    level = row["level"]
    f = P(row["field"])
    d = int(f.poldegree())
    out = {"N": level, "q": q, "d": d}
    pts = [[P.Mod(P(c), f) for c in pt] for pt in row["points"]]
    if not pts:
        return out
    v = P.ellinit(CURVES[level])
    E = P.ellinit(CURVES[level], P.nfinit(f))
    l, _, red = row["proof"]
    cols = [
        int(k) - 1
        for k in P.matindexrank(
            P.Mod(P.matrix(len(red), len(pts), [e for r in red for e in r[3]]), l)
        )[1]
    ]
    basis = [pts[i] for i in cols]
    assert len(cols) == row["rank_lower"]
    cm = P.polclass(-q)
    out["singular_x"] = [i for i, x in enumerate(pts) if cm.subst("x", x[0]) == 0]
    two = {17: P(11) / 4, 73: P(3) / 4, 89: -P(5) / 4, 113: P(3) / 4}[level]
    out["descent_norms"] = [
        int(P.core((x[0] - two).norm() * P.denominator((x[0] - two).norm()) ** 2))
        for x in pts
    ]
    out.update(
        basis=cols,
        heights=[float(E.ellheight(X)) for X in pts],
        reg=float(P.matdet(E.ellheightmatrix(basis))),
    )
    # Pair sums generate the real subring. Recognize dependencies by
    # heights, then certify every relation by the group law modulo E[4].
    if d == 9 and q == 419:
        assert all(z.minpoly().poldegree() in (1, 3) for z in pts[0])
    if d != 9 or q != 419:
        # At degree 15 the second point is cubic. Its symmetric trace
        # lies in its own line modulo torsion, so handle only full orbits.
        full = [pt for pt in basis if pt[0].minpoly().poldegree() == d]
        assert len(full) == len(basis) - int(d == 15)
        more = [] if d == 3 else list(pair_traces(E, P.nfinit(f), f, full))
        assert len(more) == len(full) * (0 if d == 3 else (d - 1) // 2)
        A = E.ellheightmatrix(basis) ** -1
        rel = []
        for pt in pts + more:
            v0 = A * P.Col([E.ellheight(pt, U) for U in basis])
            cs = [Fraction(float(x)).limit_denominator(100) for x in v0]
            den = lcm(*(x.denominator for x in cs))
            V = E.ellmul(pt, den)
            for U, x in zip(basis, cs):
                V = E.ellsub(V, E.ellmul(U, int(x * den)))
            assert E.ellmul(V, 4) == [0]
            rel.append([den] + [int(x * den) for x in cs])
        out["relations"] = rel
    size, _gen = P.quadclassunit(-q)[:2]
    k = int(size) // d
    factors = [jets[level, q, j] for j in range(k, int(size) // 2 + 1, k)]
    num = sum(y for y, z in factors)
    out["num_order"] = num
    out["num_lead"] = float(P.lfun(v, 1)) * prod(z for y, z in factors)
    if num == len(cols):
        out["num_ratio"] = out["num_lead"] / (out["reg"] * float(E.ellbsd()))
    if d in (3, 5, 9, 15):
        target = 2 if len(pts) == 1 else {3: 4, 5: 8, 9: 12, 15: 12}[d]
        out["orbit"] = [
            orbit(f, d, q, v, pts, p, target) for p in map(int, P.factor(size)[0])
        ]
    return out


if __name__ == "__main__":
    for degree in (3, 5, 9):
        field = P.bnfinit(P.polcyclo(degree), 1)
        assert P.bnfcertify(field) == 1 and field.bnf_get_no() == 1
    jets = {}
    for line in (DATA / "orders.txt").read_text().splitlines():
        if "estimated order" in line:
            n, q, j, _, _, _, L, z, _, _, ordr = line.split()
            jets[int(n), int(q), int(j)] = (
                int(ordr),
                float(z) / 2 if int(ordr) else float(L),
            )
    for row in map(json.loads, (DATA / "points.jsonl").read_text().splitlines()):
        if "q" in row and row["q"] != 167:
            print(json.dumps(run(row, jets)), flush=True)
