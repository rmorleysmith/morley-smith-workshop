"""Common cyclic splitting field. Divisor and Gauss valuations in CYCLIC-PAIRING.md"""

import json
from pathlib import Path

from capitulation import CURVES, P, witnesses

DATA = Path(__file__).resolve().parents[3] / "docs/class-field-data"


def setup(row, reverse=False):
    f = P(row["field"])
    N = P.nfinit(f)
    q = row["q"]
    n = row["level"]
    E = P.ellinit(CURVES[n], N)
    W = P.ellinit(P.ellinit(CURVES[n]).elltwist(-q)[:5], N)
    h, a, b, _ = P.polcompositum(f.subst("a", "x"), P("x") ** 2 + q, 1)[0]
    H = P.nfinit(h)
    EH = P.ellinit(CURVES[n], H)
    generators = [
        u
        for u in P.nfgaloisconj(H)
        if b.lift().subst("x", P.Mod(u, h)) == b and u != P("x")
    ]
    assert len(generators) == 2 and H[2] == (-q) ** 3
    s = generators[int(reverse)]

    def sig(x):
        return x.lift().subst("x", P.Mod(s, h))

    def act(X):
        return [sig(t) for t in X]

    def embed(X):
        return [t.lift().subst("a", a) for t in X]

    mat = P.Mat([P.nfalgtobasis(H, a**i) for i in range(3)])

    def descend(t):
        v = P.matinverseimage(mat, P.nfalgtobasis(H, t))
        assert len(v) == 3
        return P.Mod(P.Polrev(v, "a"), f)

    def twist(X):
        Y = EH.ellsub(act(X), act(act(X)))
        x, y = Y
        u = descend(-q * x)
        v = descend(-q * b * (2 * y + E[0] * x + E[2]))
        pt = [u, (v - W[0] * u - W[2]) / 2]
        assert W.ellisoncurve(pt)
        return pt

    pts = [[P.Mod(P(t), f) for t in X] for X in row["points"]]
    return f, E, W, H, EH, act, embed, twist, pts


def pairing(row, reverse=False):
    f, _E, W, H, C, act, embed, twist, pts = setup(row, reverse)

    def clean(X):
        tr = C.elladd(X, C.elladd(act(X), act(act(X))))
        assert C.ellmul(tr, 4) == [0]
        return C.elladd(X, tr)

    A, B = [clean(embed(X)) for X in pts[:2]]
    A2 = C.elladd(A, act(A))
    assert C.elladd(A2, act(act(A))) == [0]
    assert C.elladd(B, C.elladd(act(B), act(act(B)))) == [0]
    U, V, Z = B, C.elladd(A, act(B)), C.elladd(A2, act(act(B)))
    T = C.elladd(U, V)
    assert C.elladd(T, Z) == C.elladd(A, A2)

    def line(X, Y):
        m = (Y[1] - X[1]) / (Y[0] - X[0])
        return [X[0] * m - X[1], -m, 1]

    L, M, D = line(U, V), line(T, Z), line(A, A2)

    def raw(X):
        def ev(l):
            return l[0] + l[1] * X[0] + X[1]

        return ev(L) * ev(M) / (ev(D) * (X[0] - T[0]))

    def tau(X):
        return C.elladd(A, act(X))

    def sig(t):
        return act([t])[0]

    R = C.ellmul(B, 2)
    ratio = sig(raw(R)) / raw(tau(R))
    k = 1 + ratio + ratio * sig(ratio)
    assert k and sig(k) * ratio == k
    # Descent already follows by the divisor calculation. Verify independently
    # at more than six distinct points (difference has pole degree at most six).
    checks = [C.ellmul(B, j) for j in range(2, 10)]
    assert len(set(map(str, checks))) == 8
    assert all(sig(k * raw(T0)) == k * raw(tau(T0)) for T0 in checks)
    # All factors monic in x or y. Their generic valuations are their contents.
    factors = [[k], L, M, D, [1, T[0]]]

    def ideal(xs):
        I = P.idealhnf(H, xs[0])
        for x in xs[1:]:
            I = P.idealadd(H, I, x)
        return I

    J = P.idealhnf(H, 1)
    for sign, l in zip((1, 1, 1, -1, -1), factors):
        J = P.idealmul(H, J, P.idealpow(H, ideal(l), sign))
    gen = P.Mod(P("x"), H[0])
    total = 0
    terms = []
    for pr, v in zip(*P.idealfactor(H, J)):
        t = int(pr[0])
        assert P.isprime(t)
        degree = int(pr[3])
        if t in (17, row["q"]):
            continue
        assert degree in (1, 2, 3)
        if degree == 3:
            assert P.kronecker(-row["q"], t) == 1 and P.poldisc(H[0]) % t
            (i,) = [
                i
                for i, z in enumerate([gen, sig(gen), sig(sig(gen))])
                if P.nfmodpr(H, z, pr) == P.nfmodpr(H, gen, pr) ** t
            ]
            total += int(v) * i
            terms.append((t, int(v), i))
        else:
            assert degree == (1 if P.kronecker(-row["q"], t) == 1 else 2)
    rank, cert = witnesses(W, f, [twist(embed(X)) for X in pts[:2]])
    assert rank == 2 and cert[0] == 3
    print(
        "reverse",
        reverse,
        "content (t, residue degree, valuation)",
        [(i[0], i[3], v) for i, v in zip(*P.idealfactor(H, J))],
    )
    print("non-split (t, valuation, Frobenius)", terms, "sum modulo three", total % 3)
    print("independence", cert)

    return total % 3


if __name__ == "__main__":
    for row in map(json.loads, (DATA / "points.jsonl").read_text().splitlines()):
        if row.get("level") != 17 or row["q"] not in (139, 283, 907, 643):
            continue
        q = row["q"]
        print("D", -q)
        K = P.bnfinit(P("x") ** 2 + q, 1)
        assert P.bnfcertify(K) == 1 and list(K.bnf_get_cyc()) == [3]
        assert P.kronecker(-q, 17) == -1 and P.nfdisc(P(row["field"])) == -q
        assert P.ellinit(CURVES[17]).elldivpol(3).polisirreducible()
        if q == 139:
            row["points"] = row["points"][::2]
        for reverse in (False, True):
            value = pairing(row, reverse)
            assert (value == 0) == (q == 643)
