"""Mod-2 independence of the generators of the twist E' = 19a3 twisted by chi_{-23}
(y^2 + y = x^3 + x^2 + 353x + 230) and of 19a1 twisted (y^2 + y = x^3 + x^2 - 4937x + 140415),
by reduction: find good primes p with P_i notin 2E(F_p) in independent patterns. Exact (brute force).
Run: systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 ~/Math/.venv/bin/python -I parity_functionals.py
"""
from math import gcd


def pts(a, p):
    a1, a2, a3, a4, a6 = [c % p for c in a]
    out = [None]
    for x in range(p):
        for y in range(p):
            if (y * y + a1 * x * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6)) % p == 0:
                out.append((x, y))
    return out


def add(a, P, Q, p):
    a1, a2, a3, a4, a6 = [c % p for c in a]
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
    nu = (y1 - lam * x1) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    y3 = (-(lam + a1) * x3 - nu - a3) % p
    return (x3, y3)


def study(name, a, P1, P2, N, plist):
    print(name, a, "points", P1, P2)
    orders = []
    rows = []
    for p in plist:
        if N % p == 0:
            continue
        E = pts(a, p)
        n = len(E)
        orders.append((p, n))
        if n % 2:
            continue
        doubles = {add(a, S, S, p) for S in E}
        r = []
        for P in (P1, P2):
            Pr = (P[0] % p, P[1] % p)
            r.append(0 if Pr in doubles else 1)
        rows.append((p, n, tuple(r)))
    g = 0
    for p, n in orders:
        g = gcd(g, n)
    print("  #E(F_p):", orders[:12], " gcd =", g)
    print("  even-order primes, (P1 notin 2E(F_p), P2 notin 2E(F_p)):", rows[:12])


study("19a3 x chi_-23", [0, 1, 1, 353, 230], (38, 264), (84, 793), 10051,
      [2, 3, 5, 7, 11, 13, 17, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71])
study("19a1 x chi_-23", [0, 1, 1, -4937, 140415], (15, 264), (61, 264), 10051,
      [2, 3, 5, 7, 11, 13, 17, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71])
