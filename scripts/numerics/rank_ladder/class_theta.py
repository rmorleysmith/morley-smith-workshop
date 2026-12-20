"""Exact Gross weights by class. Coordinate order is lexicographic in PARI generators."""

import json
import sys
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

import cm_points
import gross_data
from capitulation import field
from theta_module import module
from theta_support import fourth, percentile

P = gross_data.pari
gross_data.CURVES.update(
    {73: [1, -1, 0, 4, -3], 89: [1, 1, 0, 4, 5], 113: [1, 1, 1, 3, -4]}
)


def part(n, p):
    m = 1
    while n % p == 0:
        m *= p
        n //= p
    return m


def row(L, q, counts):
    O = cm_points.CMOrbit(L, -q)
    sign = -1 if L.p == 17 and 3 in L.F else 1
    assert L.corpus is not None
    weights = [sign * int(x) for x in L.F]
    # Count reduced forms [a, ±b, c], keeping the positive b at a boundary.
    count = 0
    for b in range(1, isqrt(q // 3) + 1, 2):
        ac = (b * b + q) // 4
        for a in map(int, P.divisors(ac)):
            if b <= a and a * a <= ac:
                count += 1 if a == b or a * a == ac else 2
    assert O.h == P.qfbclassno(-q) == count
    assert len({v["form"] for v in O.points}) == count
    values = {v["expo"]: weights[v["type"]] for v in O.points}
    cyc = O.cyc
    xs = list(product(*(range(m) for m in cyc)))
    assert len(values) == O.h == prod(cyc)

    def translate(x, a):
        return tuple((u + v) % m for u, v, m in zip(x, a, cyc))

    def neg(x):
        return tuple(-v % m for v, m in zip(x, cyc))

    center = next(
        c
        for c in xs
        if all(values[translate(c, x)] == values[translate(c, neg(x))] for x in xs)
    )
    theta = [values[translate(x, center)] for x in xs]
    assert sum(theta) * 2 == sign * O.check_orbit(counts)
    st = [a for a in xs if all(values[translate(a, x)] == values[x] for x in xs)]
    flags = {}
    for p in map(int, P.factor(O.h)[0]):
        ps = [part(m, p) for m in cyc]
        pushes = {}
        for x, v in values.items():
            b = tuple(i % m for i, m in zip(x, ps))
            pushes[b] = pushes.get(b, 0) + v
        flags[p] = {
            "index_p": O.h // len(st) in (1, p),
            "order_p": len(st) % p == 0,
            "vanishes": len(set(pushes.values())) == 1,
        }
    data = {
        "N": L.p,
        "q": q,
        "h": O.h,
        "cyc": cyc,
        "center": center,
        "theta": theta,
        "B": sum(theta),
        "weights": weights,
        "counts": [sum(v["type"] == t for v in O.points) for t in range(L.T)],
        "norm": len(set(theta)) == 1,
        "flags": flags,
    }
    if L.p == 17 and q in (139, 283, 907, 227, 619, 787, 1051, 643):
        assert flags[O.h]["vanishes"]
    if L.p == 17:
        assert set(weights) == {-3, 1} and data["B"] == O.h - 4 * theta.count(-3)
        if q in (139, 283, 907, 227, 619, 787, 1051):
            assert theta == [1] * (3 if q in (139, 283, 907) else 5)
        if q in (23, 199, 823):
            assert theta == [-3, 1, 1] * (O.h // 3)
        if q == 643:
            assert theta == [-3] * 3
    return data


def moment(L, row, kernels):
    """Counts are by type. Combine the reciprocal stabilizers within each type."""
    h, q, f, n = row["h"], row["q"], row["weights"], row["counts"]
    raw = sum(row["theta"])
    u = 3 if q == 3 else 1
    assert raw == u * row["B"] == sum(a * b for a, b in zip(f, n))
    assert sum(n) == h
    precision = gcd(*(a - f[0] for a in f))
    assert precision == (4 if L.p == 17 else 2)
    assert (raw - f[0] * h) % precision == 0
    masses = [Fraction(int(m), int(w)) for m, w in zip(L.mult, L.w)]
    assert sum(masses) == Fraction(L.p - 1, 12)
    square = sum(a * a * b for a, b in zip(f, n))
    assert square == sum(t * t for t in row["theta"])
    mass = h * square - raw**2
    support = h - 1 - sum(k["characters"] for k in kernels)
    assert mass >= 0 and (mass == 0) == (support == 0) == row["norm"]
    if support == h - 1:
        assert row["module"]["character_product"] * u ** (2 * h) <= square**h
    out = {
        "mass": mass,
        "squares": square,
        "unit_index": u,
        "support": support,
        "fractions": [str(Fraction(a, h)) for a in n],
        "equilibrium": [str(a / sum(masses)) for a in masses],
        "scaled_abs_B": abs(row["B"]) / q**0.25,
    }
    if L.p == 17:
        x = n[f.index(-3)]
        assert raw == h - 4 * x
        assert mass == 16 * x * (h - x) == (h - raw) * (3 * h + raw)
        out.update(x=x, x_over_h=str(Fraction(x, h)))
        if mass:
            lo, hi = sorted([x, h - x])
            assert support * lo >= hi
            out["support_bound"] = str(Fraction(hi, lo))
    energy = fourth(row["theta"])
    assert support == energy["support"]
    out.update(energy)
    if L.p == 17 and h >= 15:
        out.update(percentile(row["theta"]))
    return out


def characters(L, row):
    """Cyclic range. S_d consists of all multiples of d in C_h."""
    h, theta, q, N = row["h"], row["theta"], row["q"], row["N"]
    if len(row["cyc"]) > 1:
        raise ValueError("character kernel enumeration requires a cyclic class group")
    ds = list(map(int, P.divisors(h)))
    poly = P.Polrev(theta)
    assert sum(theta)
    zeros = [d for d in ds if poly % P.polcyclo(d) == 0]
    kernels = []
    pred = 1
    for d in zeros:
        factor = int(P.subst(P.polcyclo(d), "x", 1)) ** 2
        pred *= factor
        # In H the fixed field is K(a), where a is a root of this polynomial.
        f = field(q, d)
        assert f.poldegree() == d
        kernels.append(
            {
                "S": list(range(0, h, d)),
                "index": d,
                "K_adjoin": str(f),
                "characters": int(P.eulerphi(d)),
                "factor": factor,
            }
        )
    invariant, constant = [], []
    for d in ds:
        if all(theta[(i + d) % h] == theta[i] for i in range(h)):
            invariant.append(d)
        if len({sum(theta[i::d]) for i in range(d)}) == 1:
            constant.append(d)
        # The two Fourier annihilator criteria, checked independently.
        assert (d in invariant) == all(k in zeros for k in ds if d % k)
        assert (d in constant) == all(k in zeros for k in ds if k > 1 and d % k == 0)
    e = P.ellinit(gross_data.CURVES[N])
    info = module(row)
    assert info["g1"] ** 2 == pred
    if q == 3:
        # The uncorrected projection also occurs in the raw group ring.
        info["before_units"] = module(dict(row, q=None, B=sum(theta)))
    torsion = {}
    parts = {}
    for p in sorted(set(info["local"]) | ({3} if q == 3 else set())):
        parts[p] = [part(pred, p), part(row["B"] ** 2, p)]
        if h % p == 0:
            assert (part(h, p) in constant) == row["flags"][p]["vanishes"]
        # The principal prime (t) over inert t splits completely in H.
        for t in map(int, P.primes([2, 500])):
            if t in (N, p) or P.kronecker(-q, t) != -1:
                continue
            size = int((t + 1) ** 2 - e.ellap(t) ** 2)
            if size % p:
                torsion[p] = [t, size]
                break
        assert p in torsion
    if N == 17 and q in (139, 199, 419, 643, 823):
        assert zeros == ([9] if q in (199, 823) else [3]) and pred == 9
    if N == 17 and q == 419:
        assert invariant == [9] and constant == [1, 3]
    if N == 73 and q == 751:
        assert zeros == [3, 15]
    row["module"] = info
    return dict(
        row,
        moment=moment(L, row, kernels),
        X=kernels,
        invariant_indices=invariant,
        norm_push_indices=constant,
        torsion_tests=torsion,
        predicted_H1=pred,
        parts=parts,
        agrees=pred == row["B"] ** 2,
    )


def main(limit):
    for N in [17, 73, 89, 113]:
        L = gross_data.Level(N)
        E = P.ellinit(gross_data.CURVES[N])
        assert E.elltors()[0] == (4 if N == 17 else 2)
        if N == 17:
            for n, an in enumerate(E.ellan(5000), 1):
                if n % 17:
                    delta = int(P.sigma(n) - an)
                    assert delta >= 0 and delta % 4 == 0
        counts = L.theta_counts(limit)
        # At -3 the unit index is three. The unscaled theta has
        # augmentation 3 B. The unique CM class sits on the order with w=3.
        if limit > 3 and P.kronecker(-3, N) == -1:
            (t,) = [i for i, c in enumerate(counts) if c[3]]
            assert L.w[t] == 3 and L.mult[t] * counts[t][3] == 2
            b = L.F[t] // 3
            assert 2 * b == L.amplitude_from_counts(counts, 3)
            print(
                json.dumps(
                    characters(
                        L,
                        {
                            "N": N,
                            "q": 3,
                            "h": 1,
                            "cyc": [],
                            "center": [],
                            "theta": [L.F[t]],
                            "B": b,
                            "weights": L.F,
                            "counts": [int(i == t) for i in range(L.T)],
                            "norm": True,
                            "flags": {},
                        },
                    )
                )
            )
        for q in map(int, P.primes([7, limit - 1])):
            if q % 4 == 3 and P.kronecker(-q, N) == -1:
                print(json.dumps(characters(L, row(L, q, counts))), flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]) if sys.argv[1:] else 1100)
