"""Curve data for the rank-two twists E = E0 (x) chi_{-q} (RankTwoTwist/<pair>/Curve.lean, Twist.lean).

For each pair: the integral twist of E0 by (t, n) = (1, (q + 1)/4) (TauCeti's quadraticTwistOf,
t^2 - 4n = -q), the change of variables (u, r, s, t) over Z to Cremona's minimal model E, two
independent integral points, two good primes with coprime point counts (no torsion), and two parity
functionals: primes l with k P_i = c_i T, T of order 2 in E(F_l), whose vectors c span (Z/2)^2.
PARI (cypari2) is used to find points; every printed certificate is re-checked here in exact
integer arithmetic, and again by the Lean kernel.

Run: ~/Math/.venv/bin/python -I pair_data.py <pair> ...
"""
import os
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grid_cert import PAIRS, is_prime  # noqa: E402


def disc(a):
    a1, a2, a3, a4, a6 = a
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    return -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 * b6 + 9 * b2 * b4 * b6, c4


def change(a, u, r, s, t):
    """Mathlib's `C • W` (Silverman's formulas), C = (u, r, s, t)."""
    a1, a2, a3, a4, a6 = a
    na1 = Fr(a1 + 2 * s, u)
    na2 = Fr(a2 - s * a1 + 3 * r - s * s, u ** 2)
    na3 = Fr(a3 + r * a1 + 2 * t, u ** 3)
    na4 = Fr(a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t, u ** 4)
    na6 = Fr(a6 + r * a4 + r * r * a2 + r ** 3 - t * a3 - t * t - r * t * a1, u ** 6)
    return (na1, na2, na3, na4, na6)


def on(p, P, a):
    a1, a2, a3, a4, a6 = a
    x, y = P
    return (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0


def add(p, P, Q, a):
    a1, a2, a3, a4, a6 = a
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2 + a1 * x2 + a3) % p == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) * pow(2 * y1 + a1 * x1 + a3, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    y3 = (-(lam + a1) * x3 - (y1 - lam * x1) - a3) % p
    return (x3, y3)


def mul(p, n, P, a):
    R, Q = None, P
    while n:
        if n & 1:
            R = add(p, R, Q, a)
        Q = add(p, Q, Q, a)
        n >>= 1
    return R


def count(p, a):
    return sum(1 for x in range(p) for y in range(p) if on(p, (x, y), a))


def run(key):
    import cypari2
    pari = cypari2.Pari()
    d = PAIRS[key]
    E0, N, q, E = d["E0"], d["N"], d["q"], d["E"]
    t, n = 1, (q + 1) // 4
    Dq = t * t - 4 * n
    a1, a2, a3, a4, a6 = E0
    tw = (t * a1, Dq * a2 - n * a1 ** 2, Dq * t * a3, Dq ** 2 * a4 - 2 * Dq * n * a1 * a3,
          Dq ** 3 * a6 - Dq ** 2 * n * a3 ** 2)
    ew = pari.ellinit(list(tw))
    found = None
    Em = pari.ellinit(list(E))
    iso = pari.ellisisom(ew, Em) if hasattr(pari, "ellisisom") else None
    if iso:
        u, r, s, tt = [int(c) for c in iso]
        found = (u, r, s, tt)
    if found is None or change(tw, *found) != tuple(Fr(c) for c in E):
        raise SystemExit(f"no change of variables found: {iso}")
    dE, c4E = disc(E)
    d0, _ = disc(E0)
    print(f"[{key}] twist (t, n) = ({t}, {n}), quadraticTwistOf = {tw}")
    print(f"  C = (u, r, s, t) = {found};  Delta(E) = {dE} = -(N^a q^b)?",
          dE == -(N ** 3 * q ** 6) or dE == N ** 3 * q ** 6, " c4 =", c4E, " Delta(E0) =", d0)
    a2E0 = 2 - count(2, E0)
    a2E = 2 - count(2, E)
    print(f"  traces at 2: E0 {a2E0}, E {a2E}")
    # points: PARI's ellrank, then small combinations that are integral
    rk = pari.ellrank(Em)
    gens = [tuple(Fr(str(c)) for c in P) for P in rk[3]]
    print("  ellrank:", rk[0], rk[1], " points:", [tuple(str(c) for c in P) for P in rk[3]])
    pts = []
    for i in range(-3, 4):
        for j in range(-3, 4):
            if (i, j) == (0, 0):
                continue
            P = pari.elladd(Em, pari.ellmul(Em, rk[3][0], i), pari.ellmul(Em, rk[3][1], j))
            if len(P) == 2 and all(pari.denominator(c) == 1 for c in P):
                pts.append(((i, j), (int(P[0]), int(P[1]))))
    print("  integral combinations:", pts[:12])
    return dict(tw=tw, C=found, pts=pts, a2E0=a2E0, a2E=a2E, dE=dE, c4E=c4E)


def certificates(key, P1, P2):
    """Torsion primes and parity functionals for the integral points P1, P2 on E."""
    d = PAIRS[key]
    E, N, q = d["E"], d["N"], d["q"]
    dE, _ = disc(E)
    good = [p for p in range(2, 200) if is_prime(p) and dE % p != 0]
    cards = {p: count(p, E) + 1 for p in good[:25]}
    tors = None
    for i, p in enumerate(good[:25]):
        for p2 in good[i + 1:25]:
            from math import gcd
            if gcd(cards[p], cards[p2]) == 1:
                tors = (p, p2, cards[p], cards[p2])
                break
        if tors:
            break
    print(f"  torsion: #E(F_{tors[0]}) = {tors[2]}, #E(F_{tors[1]}) = {tors[3]}")
    funcs = []
    for p in good[1:25]:
        nE = cards[p]
        if nE % 2:
            continue
        k = nE // 2
        Q = [(P[0] % p, P[1] % p) for P in (P1, P2)]
        imgs = [mul(p, k, R, E) for R in Q]
        Ts = {T for T in imgs if T is not None}
        if len(Ts) > 1:
            continue  # 2-Sylow not cyclic on the span
        if not Ts:
            continue
        T = Ts.pop()
        if add(p, T, T, E) is not None:
            continue
        c = tuple(0 if R is None else 1 for R in imgs)
        funcs.append((p, k, T, c))
    print("  parity functionals (p, k, T, c):", funcs[:8])
    return tors, funcs


if __name__ == "__main__":
    for key in sys.argv[1:]:
        run(key)
