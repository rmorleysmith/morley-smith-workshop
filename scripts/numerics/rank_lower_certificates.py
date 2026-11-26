"""S51 stage 8: certificates that integral points of an elliptic curve over Q are independent.

The Lean proofs (`tau-track/TauTrack/S51/RankLower.lean`, `Rank389.lean`) take from this script only numbers that
the kernel then checks again: point counts modulo two primes, and for each "parity functional" a prime p, a
multiplier m, a point T of order 2 of E(F_p) and a 0/1 vector e with m R_i = e_i T for the reductions R_i of the
points.

Why it suffices. If sum a_i P_i = 0 in E(Q), then sum a_i R_i = 0 in E(F_p) (reduction is a homomorphism at a prime
of good reduction), so 0 = m sum a_i R_i = (sum a_i e_i) T, and sum a_i e_i is even because T has order 2. If the
vectors e span F_2^r, every a_i is even; E(Q) has no 2-torsion, so the relation can be halved, and by descent it is
zero. With m = #E(F_p)/2 and the 2-part of E(F_p) cyclic the functional is the map E(F_p) -> E(F_p)/2E(F_p); a
smaller m gives a functional of the same kind on a subgroup containing the R_i (reported below).

Asserted, exactly (integers):
A. The discriminants 37, 389, 5077; the points lie on the curves.
B. Torsion: #E(F_p) at the two primes used, and p #E(F_p), q #E(F_q) coprime.
     37a1: 5 and 7 at p = 2, 3;   389a1: 5 and 13 at p = 2, 7;   5077a1: 5 and 7 at p = 2, 3.
C. The parity certificates (p, m, T, e):
     389a1, points (0, 0), (-1, 1):       (3, 3, (2, 1), (0, 1)),  (17, 6, (5, 8), (1, 1));
     5077a1, points (-2, 3), (-1, 3), (0, 2): (5, 5, (0, 2), (1, 0, 1)),  (11, 9, (5, 5), (0, 0, 1)),
                                               (13, 9, (4, 6), (1, 1, 0)).
   In each case T has order 2, m R_i = e_i T, and the vectors e are independent modulo 2.
D. The search: for each curve, the least m at each good prime below 60 that gives a functional; the table is
   printed. (37a1 needs no functional: one point of infinite order, TauCeti's `finrank_point_curve37a1_pos`.)

Standard library only.
"""

from math import gcd


def disc(a):
    a1, a2, a3, a4, a6 = a
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6


class Reduced:
    """E(F_p) for a Weierstrass equation with integer coefficients; None is the origin."""

    def __init__(self, a, p):
        self.p = p
        self.a = [c % p for c in a]
        a1, a2, a3, a4, a6 = self.a
        self.pts = [None] + [(x, y) for x in range(p) for y in range(p)
                             if (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0]

    def neg(self, P):
        if P is None:
            return None
        a1, _, a3, _, _ = self.a
        return (P[0], (-P[1] - a1 * P[0] - a3) % self.p)

    def add(self, P, Q):
        p = self.p
        a1, a2, a3, a4, _ = self.a
        if P is None:
            return Q
        if Q is None:
            return P
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2:
            if (y1 + y2 + a1 * x2 + a3) % p == 0:
                return None
            lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) * pow(2 * y1 + a1 * x1 + a3, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
        return (x3, (-(lam * (x3 - x1) + y1) - a1 * x3 - a3) % p)

    def mul(self, n, P):
        R = None
        for _ in range(n):
            R = self.add(R, P)
        return R

    def two_torsion(self):
        return [T for T in self.pts if T is not None and self.neg(T) == T]


def rank_mod2(vectors):
    rows = [int("".join(map(str, v)), 2) for v in vectors]
    r = 0
    for bit in reversed(range(len(vectors[0]))):
        piv = next((i for i in range(r, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        rows = [x ^ rows[r] if i != r and x >> bit & 1 else x for i, x in enumerate(rows)]
        r += 1
    return r


CURVES = {
    "37a1": dict(a=[0, 0, 1, -1, 0], disc=37, points=[(0, 0)], torsion=[(2, 5), (3, 7)], certs=[]),
    "389a1": dict(a=[0, 1, 1, -2, 0], disc=389, points=[(0, 0), (-1, 1)], torsion=[(2, 5), (7, 13)],
                  certs=[(3, 3, (2, 1), (0, 1)), (17, 6, (5, 8), (1, 1))]),
    "5077a1": dict(a=[0, 0, 1, -7, 6], disc=5077, points=[(-2, 3), (-1, 3), (0, 2)], torsion=[(2, 5), (3, 7)],
                   certs=[(5, 5, (0, 2), (1, 0, 1)), (11, 9, (5, 5), (0, 0, 1)), (13, 9, (4, 6), (1, 1, 0))]),
}

for name, c in CURVES.items():
    a = c["a"]
    # A
    assert disc(a) == c["disc"]
    for x, y in c["points"]:
        assert y * y + a[0] * x * y + a[2] * y == x ** 3 + a[1] * x * x + a[3] * x + a[4]
    # B
    (p, np_), (q, nq) = c["torsion"]
    assert c["disc"] % p and c["disc"] % q
    assert len(Reduced(a, p).pts) == np_ and len(Reduced(a, q).pts) == nq
    assert gcd(p * np_, q * nq) == 1
    print("%s: #E(F_%d) = %d, #E(F_%d) = %d; %d and %d are coprime: no torsion" % (name, p, np_, q, nq, p * np_, q * nq))
    # C
    for p, m, T, e in c["certs"]:
        assert c["disc"] % p
        G = Reduced(a, p)
        assert T in G.pts and G.neg(T) == T and G.add(T, T) is None
        Rs = [(x % p, y % p) for x, y in c["points"]]
        assert all(R in G.pts for R in Rs)
        assert [G.mul(m, R) for R in Rs] == [T if ei else None for ei in e]
        n = len(G.pts)
        cyclic2 = len(G.two_torsion()) == 1
        kind = "the map to E/2E" if (2 * m == n and cyclic2) else "on a subgroup (m < #E/2)"
        print("   p = %2d: #E = %2d, m = %d, T = %s, e = %s  [%s]" % (p, n, m, T, e, kind))
    if c["certs"]:
        assert rank_mod2([e for _, _, _, e in c["certs"]]) == len(c["points"])
        print("   the %d vectors e are independent modulo 2: the %d points are independent"
              % (len(c["certs"]), len(c["points"])))
    # D
    found = {}
    for p in [t for t in range(2, 60) if all(t % d for d in range(2, t)) and c["disc"] % t]:
        G = Reduced(a, p)
        Rs = [(x % p, y % p) for x, y in c["points"]]
        for T in G.two_torsion():
            for m in range(1, len(G.pts) + 1):
                vals = [G.mul(m, R) for R in Rs]
                if all(v in (None, T) for v in vals) and any(v == T for v in vals):
                    found.setdefault(tuple(int(v == T) for v in vals), []).append((p, m, T))
                    break
    for e, lst in sorted(found.items()):
        lst.sort(key=lambda t: (t[1], t[0]))
        print("   search: e = %s at (p, m, T) = %s" % (e, lst[:3]))
    for _, _, _, e in c["certs"]:
        assert e in found
print("all assertions passed")
