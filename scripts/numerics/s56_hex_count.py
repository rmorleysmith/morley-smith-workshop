"""S56 direction 4: the count of the hexagonal lattice by the pentagonal numbers.

Lean: tau-track/TauTrack/S54/HexCount.lean, LambertHex.lean.

With P = prod (1 - x^n), Theta = sum over Z[w] of x^{N(beta)}, L = sum_N (sum_{d | N} chi_{-3}(d)) x^N,
D = sum_k (-1)^k k x^{k(3k-1)/2}:

 (1) P * Theta = P - 6 D        (pent_mul_thetaHex; lattice bijections)
 (2) P * L     = -D             (pent_mul_lamHex; z-derivative of the finite triple product)
 (3) Theta     = 1 + 6 L        (thetaHex_eq): r(N) = 6 sum_{d | N} chi_{-3}(d)
 (M) the two maps of (1): (m, t) = (-(c+k)/2, (c-k)/2) and (m, u) = ((c+k-1)/2, (c-k-1)/2).

Run: python3 scripts/numerics/s56_hex_count.py     (a few seconds)
"""
NM, R = 400, 90
pen = lambda c: c * (3 * c - 1) // 2
sg = lambda a: -1 if a % 2 else 1


def ser1(e, w):
    s = [0] * NM
    for c in range(-R, R):
        if 0 <= e(c) < NM:
            s[e(c)] += w(c)
    return s


def mul(a, b):
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(NM)]


P = ser1(pen, sg)
D = ser1(pen, lambda k: sg(k) * k)
theta = [0] * NM
for u in range(-R, R):
    for v in range(-R, R):
        if u * u - u * v + v * v < NM:
            theta[u * u - u * v + v * v] += 1
chi = lambda n: (0, 1, -1)[n % 3]
L = [0] + [sum(chi(d) for d in range(1, N + 1) if N % d == 0) for N in range(1, NM)]
assert mul(P, theta) == [p - 6 * d for p, d in zip(P, D)], "(1)"
assert mul(P, L) == [-d for d in D], "(2)"
assert theta == [(1 if N == 0 else 0) + 6 * L[N] for N in range(NM)], "(3)"
r = range(-25, 25)
for c in r:
    for k in r:
        E = pen(c) + pen(k)
        if (c + k) % 2 == 0:
            m, t = -(c + k) // 2, (c - k) // 2
            assert 3 * m * m + m + 3 * t * t == E and 6 * m + 1 == 1 - 3 * (c + k)
        else:
            m, u = (c + k - 1) // 2, (c - k - 1) // 2
            assert 1 + 3 * m * m + 2 * m + 3 * u * (u + 1) == E and 2 * (3 * m + 1) == -(1 - 3 * (c + k))
print("(1) P Theta = P - 6D, (2) P L = -D, (3) Theta = 1 + 6L to x^%d; maps checked" % NM)
