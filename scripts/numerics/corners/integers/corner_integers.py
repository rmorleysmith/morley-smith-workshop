"""Integers of the modular triangle as area plus corner defects (docs/CORNERS-INTEGERS.md).

Exact checks only (integers, fractions, finite fields); nothing is read off a float.

1. Genus of X_0(N) for N <= 600: g = 1 + mu/12 - e2/4 - e3/3 - einf/2 with e2, e3 the numbers of roots of
   x^2 + 1 and x^2 - x + 1 mod N and einf = sum_{d | N} phi(gcd(d, N/d)), against PARI's dim S_2(Gamma_0(N)).
2. Prime levels p < 2000: g = (p + 1)/12 - (1 + chi_4(p))/4 - (1 + (p/3))/3; genus 0 exactly at 2, 3, 5, 7, 13;
   genus 1 exactly at 11, 17, 19; g(X_0(37), X_0(389), X_0(5077)) = 2, 32, 422.
3. Supersingular j in F_{p^2}, 5 <= p < 400 (Deuring: their number is the class number h of B_{p,inf}), from the
   roots of the Hasse invariant H_p(lambda) = sum_i binom(m, i)^2 lambda^i, m = (p - 1)/2:
   h = (p - 1)/12 + [p = 3 mod 4]/2 + 2[p = 2 mod 3]/3 = g(X_0(p)) + 1; j = 1728 is supersingular iff p = 3 mod 4,
   j = 0 iff p = 2 mod 3.
4. The thirteen MassFormula levels: the weights w of TernarySplit satisfy sum 1/w = (p - 1)/12, #{w = 2} =
   [p = 3 mod 4], #{w = 3} = [p = 2 mod 3] (CornerW in ClassNumberCorners.lean) and h = g + 1.
5. Platonic: |SL_2(Z/N)| by brute force for N <= 7; |PSL_2(Z/N)| = 12, 24, 60 for N = 3, 4, 5; S, ST, STS have
   orders 2, 3, N there and generate; (V, E, F, g) of {3, N} on X(N) for N = 3..7.
6. Hurwitz units mod 3: the 24 unit coordinates, the coordinate product hurMul, and hurMat3 give a bijective
   homomorphism onto SL_2(F_3).
7. Valence: dim M_k(SL_2(Z)) > 0 iff k = 0 or k in 4N + 6N (k <= 60), and dim S_k = 0 for k < 12.

Run from the workshop root:
    ~/Math/.venv/bin/python -I scripts/numerics/corners/integers/corner_integers.py tau-track/TauTrack/TernarySplit
"""
import re
import sys
from fractions import Fraction
from itertools import product
from math import comb, gcd

import cypari2

pari = cypari2.Pari()
pari.allocatemem(10**9)
TS = sys.argv[1]
LEVELS = [11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197]


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def totient(n):
    return sum(1 for a in range(1, n + 1) if gcd(a, n) == 1)


def mu0(N):
    r = Fraction(N)
    for p in range(2, N + 1):
        if N % p == 0 and is_prime(p):
            r *= Fraction(p + 1, p)
    return int(r)


def corners_X0(N):
    e2 = sum(1 for x in range(N) if (x * x + 1) % N == 0)
    e3 = sum(1 for x in range(N) if (x * x - x + 1) % N == 0)
    einf = sum(totient(gcd(d, N // d)) for d in range(1, N + 1) if N % d == 0)
    return mu0(N), e2, e3, einf


def genus_X0(N):
    mu, e2, e3, einf = corners_X0(N)
    g = 1 + Fraction(mu, 12) - Fraction(e2, 4) - Fraction(e3, 3) - Fraction(einf, 2)
    assert g.denominator == 1 and 12 * g + 3 * e2 + 4 * e3 + 6 * einf == 12 + mu
    return int(g)


def chi4(p):
    return 0 if p % 2 == 0 else (1 if p % 4 == 1 else -1)


def leg3(p):
    return 0 if p % 3 == 0 else (1 if p % 3 == 1 else -1)


# 1. genus of X_0(N) against dim S_2(Gamma_0(N))
for N in range(1, 601):
    assert genus_X0(N) == int(pari(f'mfdim([{N}, 2], 1)')), N
print("1. genus(X_0(N)) = dim S_2(Gamma_0(N)) for N <= 600")

# 2. prime levels
for p in range(2, 2000):
    if is_prime(p):
        g = Fraction(p + 1, 12) - Fraction(1 + chi4(p), 4) - Fraction(1 + leg3(p), 3)
        assert g == genus_X0(p), p
        assert 12 * g >= p - 13
zero = [p for p in range(2, 2000) if is_prime(p) and genus_X0(p) == 0]
one = [p for p in range(2, 2000) if is_prime(p) and genus_X0(p) == 1]
assert zero == [2, 3, 5, 7, 13] and one == [11, 17, 19], (zero, one)
g5077 = Fraction(5078, 12) - Fraction(1 + chi4(5077), 4) - Fraction(1 + leg3(5077), 3)
assert (genus_X0(37), genus_X0(389), g5077) == (2, 32, 422)
print("2. prime genus closed form for p < 2000; genus 0:", zero, "genus 1:", one,
      "; g(37, 389, 5077) = 2, 32, 422")

# 3. supersingular j-invariants and the class number
pari('t = varlower("t")')
for p in range(5, 400):
    if not is_prime(p):
        continue
    m = (p - 1) // 2
    H = pari(" + ".join(f"{comb(m, i) ** 2}*x^{i}" for i in range(m + 1)))
    T = pari(f'ffinit({p}, 2, t)')
    lams = pari.polrootsmod(H, [T, p])
    assert len(lams) == m  # H_p is separable with all roots in F_{p^2}
    js = set()
    for lam in lams:
        j = pari(256) * (lam ** 2 - lam + 1) ** 3 / (lam ** 2 * (lam - 1) ** 2)
        js.add(str(pari.lift(pari.lift(j))))
    h = len(js)
    a, b = int(p % 4 == 3), int(p % 3 == 2)
    assert Fraction(h) == Fraction(p - 1, 12) + Fraction(a, 2) + Fraction(2 * b, 3), p
    assert h == genus_X0(p) + 1, p
    assert ("1728" in js or str(1728 % p) in js) == bool(a), p
    assert ("0" in js) == bool(b), p
print("3. #supersingular j in F_{p^2} = (p-1)/12 + [p=3 mod 4]/2 + 2[p=2 mod 3]/3 = g(X_0(p)) + 1, 5 <= p < 400;"
      " j = 1728 iff p = 3 mod 4, j = 0 iff p = 2 mod 3")

# 4. the thirteen levels: weights from TernarySplit
for p in LEVELS:
    src = open(f"{TS}/Q{p}Orders.lean").read()
    mt = re.search(rf"def w{p} : Fin (\d+) → ℕ := !\[([0-9, ]+)\]", src)
    h, w = int(mt.group(1)), [int(x) for x in mt.group(2).split(",")]
    assert len(w) == h and set(w) <= {1, 2, 3}
    assert sum(Fraction(1, x) for x in w) == Fraction(p - 1, 12), p
    assert w.count(2) == int(p % 4 == 3) and w.count(3) == int(p % 3 == 2), p
    assert Fraction(h) == Fraction(p - 1, 12) + sum(1 - Fraction(1, x) for x in w), p
    assert h == genus_X0(p) + 1, p
print("4. the thirteen levels: sum 1/w = (p-1)/12, corner counts, h = mass + defects = g + 1")


# 5. Platonic
def matmul(A, B, N):
    return ((A[0] * B[0] + A[1] * B[2]) % N, (A[0] * B[1] + A[1] * B[3]) % N,
            (A[2] * B[0] + A[3] * B[2]) % N, (A[2] * B[1] + A[3] * B[3]) % N)


def sl2(N):
    return [M for M in product(range(N), repeat=4) if (M[0] * M[3] - M[1] * M[2]) % N == 1 % N]


def psl_class(M, N):
    return min(M, tuple((-x) % N for x in M))


def order_psl(M, N):
    k, P, one = 1, M, (1, 0, 0, 1)
    while psl_class(P, N) != psl_class(one, N):
        P, k = matmul(P, M, N), k + 1
    return k


for N in range(2, 8):
    size = len(sl2(N))
    formula = Fraction(N ** 3)
    for p in range(2, N + 1):
        if N % p == 0 and is_prime(p):
            formula *= 1 - Fraction(1, p * p)
    assert size == formula, N
S, T = (0, -1, 1, 0), (1, 1, 0, 1)
for N, order in [(3, 12), (4, 24), (5, 60)]:
    s, t = tuple(x % N for x in S), tuple(x % N for x in T)
    st = matmul(s, t, N)
    sts = matmul(st, s, N)
    assert (order_psl(s, N), order_psl(st, N), order_psl(sts, N)) == (2, 3, N)
    seen, frontier = {psl_class((1, 0, 0, 1), N)}, [(1, 0, 0, 1)]
    while frontier:
        new = []
        for M in frontier:
            for g in (s, t):
                P = matmul(M, g, N)
                if psl_class(P, N) not in seen:
                    seen.add(psl_class(P, N))
                    new.append(P)
        frontier = new
    roots2 = sum(1 for u in range(N) if (u * u) % N == 1)
    assert len(seen) == order == len(sl2(N)) // roots2, N
maps = {}
for N in range(3, 8):
    mu = len(sl2(N)) // 2
    V, E, F = Fraction(mu, N), Fraction(mu, 2), Fraction(mu, 3)
    g = 1 + Fraction(mu * (N - 6), 12 * N)
    assert V - E + F == 2 - 2 * g and all(x.denominator == 1 for x in (V, E, F, g))
    maps[N] = tuple(int(x) for x in (V, E, F, g))
assert maps == {3: (4, 6, 4, 0), 4: (6, 12, 8, 0), 5: (12, 30, 20, 0), 6: (12, 36, 24, 1), 7: (24, 84, 56, 3)}
print("5. PSL_2(Z/N) of orders 12, 24, 60 generated by S, T with S, ST, STS of orders 2, 3, N;",
      "(V, E, F, g) =", maps)


# 6. Hurwitz units mod 3
def nrd(c):
    return c[0] ** 2 + c[0] * c[3] + c[1] ** 2 + c[1] * c[3] + c[2] ** 2 + c[2] * c[3] + c[3] ** 2


def hur_mul(x, y):
    return (x[0] * y[0] - x[1] * y[1] - x[1] * y[2] - x[1] * y[3] + x[2] * y[1] - x[2] * y[2] - x[3] * y[2]
            - x[3] * y[3],
            x[0] * y[1] + x[1] * y[0] - x[1] * y[2] + x[2] * y[1] + x[2] * y[3] + x[3] * y[1] - x[3] * y[2],
            x[0] * y[2] - x[1] * y[2] - x[1] * y[3] + x[2] * y[0] + x[2] * y[1] + x[2] * y[3] + x[3] * y[1],
            x[0] * y[3] + 2 * x[1] * y[2] + x[1] * y[3] - 2 * x[2] * y[1] - x[2] * y[3] + x[3] * y[0]
            - x[3] * y[1] + x[3] * y[2] + x[3] * y[3])


def hur_mat3(c):
    return ((c[0] + c[2] - c[3]) % 3, (-c[1] + c[2] - c[3]) % 3, (c[1] + c[2]) % 3, (c[0] - c[2] - c[3]) % 3)


units = [c for c in product(range(-2, 3), repeat=4) if nrd(c) == 1]
assert len(units) == 24
for x in units:
    for y in units:
        z = hur_mul(x, y)
        assert z in units and hur_mat3(z) == matmul(hur_mat3(x), hur_mat3(y), 3)
images = {hur_mat3(c) for c in units}
assert images == set(sl2(3)) and len(images) == 24
print("6. the 24 Hurwitz units map bijectively and multiplicatively onto SL_2(F_3)")

# 7. valence: weights of nonzero forms
semigroup = {4 * a + 6 * b for a in range(20) for b in range(20)}
for k in range(-4, 61):
    dimM = int(pari(f'mfdim([1, {k}], 4)')) if k >= 0 else 0
    assert (dimM > 0) == (k in semigroup), k
    if 0 <= k < 12:
        assert int(pari(f'mfdim([1, {k}], 1)')) == 0, k
print("7. M_k(SL_2(Z)) != 0 iff k in <4, 6> (k <= 60); S_k = 0 for k < 12")
