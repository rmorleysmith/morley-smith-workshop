"""S56 stages 0 and 1 at rho: the ladder F_k = sum over alpha in 1 + 3Z[w] of alpha^k q^{N(alpha)}.

Lean: tau-track/TauTrack/S56/Ladder27.lean (rung, rung_prime, rung_frobenius).

alpha = (A + B sqrt(-27))/2 with A = 2 (mod 3), N(alpha) = (A^2 + 27 B^2)/4, alpha^k + conj = t_k(A, N),
t_0 = 2, t_1 = A, t_{k+2} = A t_{k+1} - N t_k.  rung_k(N) = sum of t_k(A, N) = 2 [q^N] F_k.

Checks, exact:
 (1) rung_1 = 2 eta(3z)^2 eta(9z)^2, rung_2 = 2 eta(3z)^2 eta(9z)^2 Theta_hex(3z)      [Lean]
 (2) at every prime p = 1 (mod 3) below PMAX: [q^p] F_k = pi^k + pibar^k = t_k(a_p, p), a_p by point count;
     F_k vanishes off N = 1 (mod 3)                                                   [Lean]
 (3) a_p^k = sum_j C(k, j) p^j t_{k-2j}(a_p, p) (2j < k) + C(k, k/2) p^{k/2} (k even): the trace on
     H^1(E)^{(x) k}; the last term is the C(k, k/2) classes with eigenvalue p^{k/2}     [Lean: frobenius_pow]
 (4) product formulas, with x = q^3, a = Theta_hex(x), b = P(x)^3 / P(x^3), F_1 = q P(x)^2 P(x^3)^2:
        F_2 = F_1 a            F_3 = F_1 b^2 = q P(x)^8 = eta(3z)^8
        F_4 = F_1 a^3          F_5 = F_1 a (2 b^3 - a^3)          F_6 = F_1 b^2 (3 a^3 - 2 b^3)
     F_2 is [Lean] (S54/Hodge27.lean); the others are [script] here.

Run: python3 scripts/numerics/s56_ladder.py      (a few seconds)
"""
from collections import defaultdict
from math import comb

NM, PMAX, KMAX = 400, 200, 6


def t(k, A, N):
    a, b = 2, A
    if k == 0:
        return 2
    for _ in range(k - 1):
        a, b = b, A * b - N * a
    return b


rung = {k: [0] * NM for k in range(KMAX + 1)}
for A in range(-45, 45):
    for B in range(-10, 10):
        E = A * A + 27 * B * B
        if A % 3 == 2 and E % 4 == 0 and E // 4 < NM:
            for k in rung:
                rung[k][E // 4] += t(k, A, E // 4)
assert all(x % 2 == 0 for k in rung for x in rung[k])
F = {k: [x // 2 for x in rung[k]] for k in rung}
assert all(F[k][N] == 0 for k in F for N in range(NM) if N % 3 != 1)

n = (NM - 1) // 3
G = {k: [F[k][1 + 3 * i] for i in range(n)] for k in F}          # F_k = q G_k(q^3)


def mul(a, b):
    return [sum(a[i] * b[m - i] for i in range(m + 1)) for m in range(n)]


def power(a, e):
    r = [1] + [0] * (n - 1)
    for _ in range(e):
        r = mul(r, a)
    return r


def expand(a, d):
    out = [0] * n
    for i, x in enumerate(a):
        if d * i < n:
            out[d * i] = x
    return out


def inverse(a):
    b = [0] * n
    b[0] = 1
    for m in range(1, n):
        b[m] = -sum(a[i] * b[m - i] for i in range(1, m + 1))
    return b


P = [0] * n
for c in range(-40, 40):
    e = c * (3 * c - 1) // 2
    if e < n:
        P[e] += -1 if c % 2 else 1
a = [0] * n
for u in range(-40, 40):
    for v in range(-40, 40):
        if u * u - u * v + v * v < n:
            a[u * u - u * v + v * v] += 1
b = mul(power(P, 3), inverse(expand(P, 3)))
lin = lambda c1, s1, c2, s2: [c1 * x + c2 * y for x, y in zip(s1, s2)]
assert G[1] == mul(power(P, 2), power(expand(P, 3), 2)), "(1) F_1"
assert G[2] == mul(G[1], a), "(1) F_2"
assert G[3] == mul(G[1], power(b, 2)) == power(P, 8), "(4) F_3"
assert G[4] == mul(G[1], power(a, 3)), "(4) F_4"
assert G[5] == mul(G[1], mul(a, lin(2, power(b, 3), -1, power(a, 3)))), "(4) F_5"
assert G[6] == mul(G[1], mul(power(b, 2), lin(3, power(a, 3), -2, power(b, 3)))), "(4) F_6"
print("(1), (4): F_1 .. F_6 as F_1 times polynomials in a, b; F_3 = eta(3z)^8")


def is_prime(m):
    return m > 1 and all(m % d for d in range(2, int(m**0.5) + 1))


def a_p(p):
    cubes = defaultdict(int)
    for x in range(p):
        cubes[pow(x, 3, p)] += 1
    return p - sum(cubes[(y * y + y) % p] for y in range(p))


for p in range(5, PMAX):
    if is_prime(p):
        ap = a_p(p)
        for k in range(1, KMAX + 1):
            assert F[k][p] == (t(k, ap, p) if p % 3 == 1 else 0), "(2)"
            hodge = comb(k, k // 2) * p ** (k // 2) if k % 2 == 0 else 0
            assert ap**k == sum(comb(k, j) * p**j * t(k - 2 * j, ap, p) for j in range((k + 1) // 2)) + hodge, "(3)"
print("(2), (3): [q^p] F_k = t_k(a_p, p) and the decomposition of a_p^k, k <= %d, p < %d" % (KMAX, PMAX))
