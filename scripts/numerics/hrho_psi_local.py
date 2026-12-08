"""The cross character Psi on Z[zeta_12]: local identity check, exact arithmetic.

HodgeRho, round 5 (lane C). For K = Q(zeta_12) and an element pi of O_K,

    Psi(pi) = prim_i(N_1 pi) * prim_rho(N_2 pi)   in Z[zeta_12],

where N_1 pi = pi * sigma_5(pi) in Z[i] (i = zeta^3), N_2 pi = pi * sigma_7(pi) in Z[rho]
(rho = zeta^4), prim_i is the associate = 1 mod (2 + 2i) and prim_rho the associate = 1 mod 3
(S56's LadderRing conductors). Psi vanishes when N(pi) is not prime to 6.

Checked here, for every prime 5 <= p < 200, with the Frobenius traces a_p(32a), a_p(27a3)
computed by counting points of y^2 = x^3 - x and y^2 + y = x^3 over F_p:

    prod over the primes P | p of (1 - Psi(P) X^f) = mixedTensorCharPoly(a_p, b_p, p)
                                                   = 1 - ab X + (p(a^2 + b^2) - 2p^2) X^2
                                                     - ab p^2 X^3 + p^4 X^4,

as polynomials with coefficients in Z[zeta_12] (coordinates in the basis 1, z, z^2, z^3 with
z^4 = z^2 - 1, as S69's CycloTwelve.coord). Also: Psi(P) has complex absolute value N(P)
(checked exactly as Psi * conj(Psi) = N(P)^2, conj = sigma_11), and the trace and norm
identities prim + conj(prim) = a_p, prim * conj(prim) = p used in the Lean proof.

All arithmetic is in Z; nothing floating point is asserted.

Run: ~/Math/.venv/bin/python scripts/numerics/hrho_psi_local.py
"""

from itertools import product

# --- Z[zeta_12], coordinates (c0, c1, c2, c3), z^4 = z^2 - 1 -------------------------------


def mul(c, d):
    """S69's mulC."""
    return (
        c[0] * d[0] - c[1] * d[3] - c[2] * d[2] - c[3] * d[1] - c[3] * d[3],
        c[0] * d[1] + c[1] * d[0] - c[2] * d[3] - c[3] * d[2],
        c[0] * d[2] + c[1] * d[1] + c[1] * d[3] + c[2] * d[0] + c[2] * d[2] + c[3] * d[1],
        c[0] * d[3] + c[1] * d[2] + c[2] * d[1] + c[2] * d[3] + c[3] * d[0] + c[3] * d[2],
    )


def add(c, d):
    return tuple(x + y for x, y in zip(c, d))


def neg(c):
    return tuple(-x for x in c)


ONE = (1, 0, 0, 0)
ZERO = (0, 0, 0, 0)
Z = (0, 1, 0, 0)


def zpow(k):
    r = ONE
    for _ in range(k % 12):
        r = mul(r, Z)
    return r


ZP = [zpow(k) for k in range(12)]


def gal(k, c):
    """sigma_k : z -> z^k."""
    r = ZERO
    for j in range(4):
        r = add(r, tuple(c[j] * x for x in ZP[(j * k) % 12]))
    return r


def norm(c):
    r = mul(mul(c, gal(5, c)), mul(gal(7, c), gal(11, c)))
    assert r[1:] == (0, 0, 0), r
    return r[0]


I_ = ZP[3]
RHO = ZP[4]


def embI(v):
    return add((v[0], 0, 0, 0), tuple(v[1] * x for x in I_))


def embRho(v):
    return add((v[0], 0, 0, 0), tuple(v[1] * x for x in RHO))


def normI(c):
    """S69's HeckeSplit.normI: pi * sigma_5 pi = a + b i."""
    return (
        c[0] ** 2 + c[0] * c[2] - c[1] ** 2 - c[1] * c[3] + c[2] ** 2 - c[3] ** 2,
        c[0] * c[1] + 2 * c[0] * c[3] - c[1] * c[2] + c[2] * c[3],
    )


def normRho(c):
    """S69's HeckeSplit.normRho: pi * sigma_7 pi = c + d rho."""
    t = 2 * c[0] * c[2] - c[1] ** 2 - 2 * c[1] * c[3] + c[2] ** 2
    return (c[0] ** 2 + 2 * c[1] * c[3] - c[2] ** 2 + c[3] ** 2 + t, t)


# --- the two primary normalisations ---------------------------------------------------------


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def primary_i(a):
    """S56 RungMultiplicative.Primary: 4 | re - 1 + im and 4 | im - re + 1."""
    return (a[0] - 1 + a[1]) % 4 == 0 and (a[1] - a[0] + 1) % 4 == 0


def prim_i(a):
    if (a[0] ** 2 + a[1] ** 2) % 2 == 0:
        return None
    hits = [gmul(u, a) for u in [(1, 0), (-1, 0), (0, 1), (0, -1)] if primary_i(gmul(u, a))]
    assert len(hits) == 1, (a, hits)
    return hits[0]


def rmul(a, b):
    """(x + y w)(x' + y' w), w^2 = -1 - w."""
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])


RHO_UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]


def prim_rho(b):
    """Associate = 1 mod 3: 3 | x - 1 and 3 | y."""
    if (b[0] ** 2 - b[0] * b[1] + b[1] ** 2) % 3 == 0:
        return None
    hits = [rmul(u, b) for u in RHO_UNITS
            if (rmul(u, b)[0] - 1) % 3 == 0 and rmul(u, b)[1] % 3 == 0]
    assert len(hits) == 1, (b, hits)
    return hits[0]


def psi(c):
    a = prim_i(normI(c))
    b = prim_rho(normRho(c))
    if a is None or b is None:
        return ZERO
    return mul(embI(a), embRho(b))


# --- polynomials over Z[zeta_12] ------------------------------------------------------------


def pmul(P, Q):
    R = [ZERO] * (len(P) + len(Q) - 1)
    for i, x in enumerate(P):
        for j, y in enumerate(Q):
            R[i + j] = add(R[i + j], mul(x, y))
    return R


def cross_poly(a, b, p):
    return [(1, 0, 0, 0), (-a * b, 0, 0, 0), (p * (a * a + b * b) - 2 * p * p, 0, 0, 0),
            (-a * b * p * p, 0, 0, 0), (p ** 4, 0, 0, 0)]


# --- point counts ---------------------------------------------------------------------------


def trace32(p):
    sq = [0] * p
    for y in range(p):
        sq[y * y % p] += 1
    n = 1 + sum(sq[(x ** 3 - x) % p] for x in range(p))
    return p + 1 - n


def trace27(p):
    n = 1 + sum(1 for x in range(p) for y in range(p) if (y * y + y - x ** 3) % p == 0)
    return p + 1 - n


def primes(n):
    return [q for q in range(2, n) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def divides(x, y):
    """x | y in Z[zeta_12]: y * sigma_5 x * sigma_7 x * sigma_11 x = 0 mod N(x)."""
    N = norm(x)
    r = mul(mul(y, gal(5, x)), mul(gal(7, x), gal(11, x)))
    return all(t % N == 0 for t in r)


def primes_above(p):
    f = 1 if p % 12 == 1 else 2
    B = 2 if f == 1 else 3
    while True:
        for c in product(range(-B, B + 1), repeat=4):
            if norm(c) == p ** f:
                conj = [c, gal(5, c), gal(7, c), gal(11, c)]
                ideals = []
                for x in conj:
                    if not any(divides(x, y) and divides(y, x) for y in ideals):
                        ideals.append(x)
                return f, ideals
        B += 1


def main():
    checked = 0
    for p in primes(200):
        if p < 5:
            continue
        a, b = trace32(p), trace27(p)
        f, ideals = primes_above(p)
        assert len(ideals) * f == 4
        P = [ONE]
        for x in ideals:
            v = psi(x)
            # unitarity: Psi * conj(Psi) = N(P)^2 (conj = sigma_11)
            assert mul(v, gal(11, v)) == (p ** (2 * f), 0, 0, 0)
            P = pmul(P, [ONE] + [ZERO] * (f - 1) + [neg(v)])
        assert P == cross_poly(a, b, p), (p, P, a, b)
        # the trace identities of the two primary normalisations
        if p % 4 == 1:
            al = next(prim_i((x, y)) for x in range(-15, 16) for y in range(-15, 16)
                      if x * x + y * y == p)
            assert 2 * al[0] == a and al[0] ** 2 + al[1] ** 2 == p
        if p % 3 == 1:
            be = next(prim_rho((x, y)) for x in range(-15, 16) for y in range(-15, 16)
                      if x * x - x * y + y * y == p)
            assert 2 * be[0] - be[1] == b
        checked += 1
    print(f"local identity prod (1 - Psi(P) X^f) = crossPoly p: {checked} primes 5 <= p < 200")
    print("unitarity Psi(P) conj Psi(P) = N(P)^2 and the trace identities: all hold")


if __name__ == "__main__":
    main()
