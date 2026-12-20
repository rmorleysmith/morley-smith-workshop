"""Integral circulants, odd local Smith forms and conditional Selmer predictions."""

from math import prod

from cypari2 import Pari

P = Pari()


def smith(A):
    if not A.ncols():
        return 0, []
    ds = list(reversed(list(map(int, P.matsnf(A)))))
    return ds.count(0), [d for d in ds if d > 1]


def local(ds, p):
    return [int(p ** P.valuation(d, p)) for d in ds if d % p == 0]


def module(r):
    h = r["h"]
    # Extra units at -3. Use the normalized one-class projection.
    v = r["theta"] if r["q"] != 3 else [r["B"]]
    assert sum(v) == r["B"] and v[1:] == v[:0:-1] and h % 2
    m = h // 2
    A = P.matrix(h, h, [v[(i - j) % h] for i in range(h) for j in range(h)])
    # c acts by negative inversion. Odd-local bases use differences and sums.
    plus = P.matrix(
        m,
        m,
        [
            v[(i - j) % h] - v[(i + j) % h]
            for i in range(1, m + 1)
            for j in range(1, m + 1)
        ],
    )
    minus = P.matrix(
        m + 1,
        m + 1,
        [
            v[(i - j) % h] + (v[(i + j) % h] if j else 0)
            for i in range(m + 1)
            for j in range(m + 1)
        ],
    )
    n, t = smith(A)
    a, u = smith(plus)
    b, w = smith(minus)
    f = P.Polrev(v)
    g = P.gcd(f, P("x") ** h - 1)
    g = g / g.pollead()
    z = int(g.subst("x", 1))
    assert a == b and a + b == n == g.poldegree()
    assert r["B"] % z == 0
    parts = {}
    for p in map(int, P.factor(abs(r["B"]) * h * prod(t))[0]):
        if p == 2:
            continue
        pt, pu, pw = [local(ds, p) for ds in (t, u, w)]
        assert sorted(pu + pw) == pt
        size = int(p ** P.valuation(r["B"], p))
        parts[p] = {
            "free": n,
            "torsion": pt,
            "image_generator": z % size,
            "image_order": int(size // (p ** P.valuation(z, p))),
            "sha": sorted(2 * pt),
            "plus": sorted(2 * pu),
            "minus": sorted(2 * pw),
        }
    det = None
    if n == 0:
        det = int(A.matdet())
        # Exact product of the normalized algebraic character values.
        pairprod = prod(
            int(P.polresultant(P.polcyclo(d), f)) ** 2 for d in P.divisors(h)
        )
        assert pairprod == det**2 == prod(t) ** 2
    samples = {
        (17, 139): (2, []),
        (17, 643): (2, [3]),
        (17, 199): (6, [4, 4]),
        (17, 419): (2, [4] * 6),
        (73, 751): (10, [2] * 4),
        (17, 167): (0, [4] * 9 + [12]),
        (113, 599): (0, [2] * 22 + [50, 250]),
        (113, 751): (0, [2] * 12 + [20, 100]),
    }
    if (r["N"], r["q"]) in samples:
        assert (n, t) == samples[r["N"], r["q"]]
    return {
        "free": n,
        "torsion": t,
        "g1": z,
        "hidden": r["B"] // z,
        "rank_H": 2 * n,
        "rank_plus": 2 * a,
        "rank_minus": 2 * b,
        "local": parts,
        "det": det,
        "character_product": None if n else pairprod,
    }
