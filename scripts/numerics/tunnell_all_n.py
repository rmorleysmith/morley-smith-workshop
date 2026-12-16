"""Checks for TauTrack/CentralValue32/{CongruentCurveTwo,CongruentCurveLFunction,TwistFrickeLevel,
Eta32Fricke,TunnellAllN}.lean.

E_n : y^2 = x^3 - n^2 x, f_32 = eta(4z)^2 eta(8z)^2 (the newform of E_1), varpi the lemniscate
constant.  Tunnell's coefficient c(n) is a(n) for odd n and b(n/2) for even n, where

    2 a(n) = 2 #{x^2 + 2y^2 + 32z^2 = n} - #{x^2 + 2y^2 + 8z^2 = n},
    2 b(m) = 2 #{x^2 + 4y^2 + 32z^2 = m} - #{x^2 + 4y^2 + 8z^2 = m},

and kappa(n) = 4 for odd n, 2 for even n.

Asserted exactly:
  1. the counts behind the Lean values a(1) = 1, b(1) = 1, b(5) = 2, a(17) = -4, a(41) = 0;
  2. c(n) = 0 for every squarefree n = 5, 6, 7 (mod 8), n < 3000;
  3. a_p(E_n) = chi_D(p) a_p(E_1) for D in {-n, n, -4n} fundamental and p < 200 prime to 2n
     (point counts); a_p(E_{2m}) = chi_{-m}(p) chi_8(p) a_p(E_1) for m = 3 (mod 4);
  4. the coefficients of g(z) = zeta_8^{-1} f_32(z + 1/8) are chi_8(n) a_n(f_32), n < 400;
  5. the root number of E_n (PARI's ellrootno) is -1 exactly for n = 5, 6, 7 (mod 8), squarefree
     n < 400, and the conductor of E_2 is 64.
Asserted in floating point (PARI, 38 digits; tolerance 1e-25):
  6. L(E_n, 1) = c(n)^2 varpi / (kappa(n) sqrt n) for every squarefree n < 120.
"""
from math import isqrt

import cypari2

pari = cypari2.Pari()
pari.set_real_precision(38)


def count(n, b, c):
    """#{(x, y, z) in Z^3 : x^2 + b y^2 + c z^2 = n}."""
    s = 0
    B = isqrt(n)
    for x in range(-B, B + 1):
        for y in range(-B, B + 1):
            r = n - x * x - b * y * y
            if r < 0 or r % c:
                continue
            q = r // c
            z = isqrt(q)
            if z * z == q:
                s += 1 if z == 0 else 2
    return s


def tunnell_coeff(n):
    if n % 2:
        A, B = count(n, 2, 8), count(n, 2, 32)
    else:
        A, B = count(n // 2, 4, 8), count(n // 2, 4, 32)
    assert (2 * B - A) % 2 == 0
    return (2 * B - A) // 2


def squarefree(n):
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def primes(n):
    return [p for p in range(2, n) if all(p % q for q in range(2, isqrt(p) + 1))]


def kron(D, p):
    return int(pari.kronecker(D, p))


def chi8(n):
    return {1: 1, 7: 1, 3: -1, 5: -1}.get(n % 8, 0)


def ap(n, p):
    """a_p of y^2 = x^3 - n^2 x by counting points mod p (p odd, p prime to n)."""
    s = 0
    for x in range(p):
        s += kron(x ** 3 - n * n * x, p)
    return -s


# 1. the Lean witnesses
assert (count(1, 2, 8), count(1, 2, 32)) == (2, 2) and tunnell_coeff(1) == 1
assert (count(1, 4, 8), count(1, 4, 32)) == (2, 2) and tunnell_coeff(2) == 1
assert (count(5, 4, 8), count(5, 4, 32)) == (4, 4) and tunnell_coeff(10) == 2
assert (count(17, 2, 8), count(17, 2, 32)) == (16, 4) and tunnell_coeff(17) == -4
assert (count(41, 2, 8), count(41, 2, 32)) == (32, 16) and tunnell_coeff(41) == 0

# 2. the congruence classes 5, 6, 7
for n in range(1, 3000):
    if squarefree(n) and n % 8 in (5, 6, 7):
        assert tunnell_coeff(n) == 0, n

# 3. the twisting lemma at the primes
P = [p for p in primes(200) if p > 2]
for n in range(1, 60):
    if not squarefree(n):
        continue
    Ds = [D for D in (-n, n, -4 * n) if pari.isfundamental(D)]
    assert Ds, n
    for D in Ds:
        for p in P:
            if n % p:
                assert ap(n, p) == kron(D, p) * ap(1, p), (n, D, p)
    if n % 4 == 2 and (n // 2) % 4 == 3:
        m = n // 2
        for p in P:
            if n % p:
                assert ap(n, p) == kron(-m, p) * chi8(p) * ap(1, p), (n, p)

# 4. g = f_32 (x) chi_8
f = [int(c) for c in pari('Vec(q*eta(q^4 + O(q^400))^2*eta(q^8 + O(q^400))^2)')]
f = [0] + f  # f[k] = a_k
E2 = pari.ellinit([0, 0, 0, -4, 0])
an2 = [int(c) for c in pari.ellan(E2, 399)]
for k in range(1, 400):
    assert an2[k - 1] == chi8(k) * f[k], k
    assert f[k] == 0 or k % 4 == 1, k

# 5. root numbers and the conductor of E_2
assert int(pari.ellglobalred(E2)[0]) == 64
for n in range(1, 400):
    if squarefree(n):
        E = pari.ellinit([0, 0, 0, -n * n, 0])
        w = int(pari.ellrootno(E))
        assert w == (-1 if n % 8 in (5, 6, 7) else 1), (n, w)

# 6. the central values
varpi = pari('gamma(1/4)^2/(2*sqrt(2*Pi))')
for n in range(1, 120):
    if not squarefree(n):
        continue
    E = pari.ellinit([0, 0, 0, -n * n, 0])
    L1 = pari.lfun(E, 1)
    kappa = 4 if n % 2 else 2
    pred = tunnell_coeff(n) ** 2 * varpi / (kappa * pari.sqrt(n))
    assert abs(L1 - pred) < 1e-25, (n, L1, pred)

print("tunnell_all_n: all checks passed")
