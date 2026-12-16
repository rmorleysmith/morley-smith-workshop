"""Ramanujan's partition congruences from theta series of Z[rho] and Z[i] (VOLUMES-PACKAGE §9). Exact integers.

For l = 5, 7, 11 and delta = (l^2 - 1)/24 = 1, 2, 5:
1. Delta^delta = q^delta prod(1 - q^n)^(l^2 - 1) is congruent mod l both to q^delta prod(1 - q^(l^2 n)) sum p(m) q^m and to
   eta(z)^(l-1) eta(l z)^(l-1). So p(l n + beta) = 0 (mod l), 24 beta = 1 (mod l), is the vanishing mod l of the
   coefficients of eta^(l-1) on one residue class.
2. eta^(l-1) is a theta series of a binary lattice weighted by a harmonic polynomial:
     eta(6z)^4   =  sum_{a = 1 (3), a != b (2)} a q^(a^2 + 3b^2)                 Z[sqrt(-3)], degree 1  (36a1)
     eta(4z)^6   =  1/2 sum_{a odd, b even} (a^2 - b^2) q^(a^2 + b^2)            Z[i], degree 2  (DICTIONARY §2, S62)
     eta(12z)^10 = -1/6 sum_{a = 1 (6), b = 2 (6)} ab(a^2 - b^2) q^(a^2 + b^2)   Z[i], degree 4  (Winquist 1969)
3. l is inert in the field (5 in Q(sqrt -3); 7, 11 in Q(i)), so a vector of norm divisible by l is divisible by l, and the
   polynomial is divisible by l^degree: the coefficient at an exponent divisible by l is 0 mod l (exactly 0 when l || n).
4. The Eisenstein route exists at 5 and 7 only: tau(n) = n sigma_1(n) (mod 5), tau(n) = n sigma_3(n) (mod 7), and
   Delta^2 = theta(E4 Delta - E4/2) (mod 7). At 11, tau(p) = p^a + p^(11-a) (mod 11) fails for every a; instead
   Delta = eta(z)^2 eta(11z)^2 (mod 11), the newform of 11a1.
5. At l = 13 the congruence fails: eta^12 is not a binary theta series.

Run: ~/Math/.venv/bin/python -I partition_lattice_check.py
"""
from fractions import Fraction

M = 7000  # q-exponent bound for the series checked


def euler(power, step=1, bound=M):
    """prod_{n >= 1} (1 - q^(step n))^power, truncated at q^bound (power may be negative)."""
    s = [0] * (bound + 1)
    s[0] = 1
    for n in range(step, bound + 1, step):
        if power >= 0:
            for _ in range(power):
                for k in range(bound, n - 1, -1):
                    s[k] -= s[k - n]
        else:
            for _ in range(-power):
                for k in range(n, bound + 1):
                    s[k] += s[k - n]
    return s


def mul(a, b, bound=M):
    c = [0] * (bound + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(0, bound + 1 - i):
                if b[j]:
                    c[i + j] += x * b[j]
    return c


def shift(a, d, bound=M):
    return ([0] * d + a)[: bound + 1]


def stretch(a, m, bound=M):
    """a(q) -> a(q^m)."""
    c = [0] * (bound + 1)
    for i, x in enumerate(a):
        if i * m > bound:
            break
        c[i * m] = x
    return c


checks = 0
B = 1500  # bound for the partition and Delta-power checks
P = euler(-1, bound=B)

# 1. Delta^delta mod l, two ways
for l, delta, beta in ((5, 1, 4), (7, 2, 5), (11, 5, 6)):
    assert l * l - 1 == 24 * delta and (24 * beta) % l == 1
    D = shift(euler(l * l - 1, bound=B), delta, B)
    A = shift(mul(euler(1, l * l, B), P, B), delta, B)
    C = shift(mul(euler(l - 1, 1, B), euler(l - 1, l, B), B), delta, B)
    assert all((x - y) % l == 0 for x, y in zip(D, A)) and all((x - y) % l == 0 for x, y in zip(D, C))
    assert all(P[n] % l == 0 for n in range(beta, B + 1, l))
    checks += 3
    print(f"l = {l:2d}: Delta^{delta} = q^{delta} prod(1-q^(l^2 n)) sum p(m)q^m = eta(z)^{l-1} eta({l}z)^{l-1} (mod {l});"
          f"  p({l}n+{beta}) = 0 (mod {l}) for {l}n+{beta} <= {B}")

# 2. eta^(l-1) as binary theta series
R = int(M ** 0.5) + 2


def theta(cond, poly, form, scale):
    s = [Fraction(0)] * (M + 1)
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            n = form(a, b)
            if n <= M and cond(a, b):
                s[n] += poly(a, b)
    return [x * scale for x in s]


cases = [
    (5, 6, 4, "Z[sqrt-3]", 1, lambda a, b: a % 3 == 1 and (a - b) % 2 == 1, lambda a, b: a,
     lambda a, b: a * a + 3 * b * b, Fraction(1)),
    (7, 4, 6, "Z[i]", 2, lambda a, b: a % 2 == 1 and b % 2 == 0, lambda a, b: a * a - b * b,
     lambda a, b: a * a + b * b, Fraction(1, 2)),
    (11, 12, 10, "Z[i]", 4, lambda a, b: a % 6 == 1 and b % 6 == 2, lambda a, b: a * b * (a * a - b * b),
     lambda a, b: a * a + b * b, Fraction(-1, 6)),
]
for l, m, r, lat, deg, cond, poly, form, scale in cases:
    eta = shift(stretch(euler(r, bound=M // m + 1), m), r * m // 24)
    th = theta(cond, poly, form, scale)
    assert all(Fraction(x) == y for x, y in zip(eta, th)), (l, m, r)
    # 3. inert prime: coefficients at multiples of l
    exact_zero = all(eta[n] == 0 for n in range(l, M + 1, l) if n % (l * l))
    div = all(eta[n] % l ** deg == 0 for n in range(0, M + 1, l * l))
    assert exact_zero and div
    nz = sum(1 for x in eta if x)
    checks += 2
    print(f"eta({m}z)^{r} = theta series of {lat} with a harmonic of degree {deg} (q^n, n <= {M}); {l} inert: "
          f"coefficient 0 at l || n, = 0 mod {l}^{deg} at l^2 | n;  {nz} nonzero coefficients of {M}")

# 4. the Eisenstein route at 5 and 7, and its failure at 11
N = 1500
tau = shift(euler(24, bound=N), 1, N)
sig = lambda k, n: sum(d ** k for d in range(1, n + 1) if n % d == 0)
assert all((tau[n] - n * sig(1, n)) % 5 == 0 for n in range(1, N + 1))
assert all((tau[n] - n * sig(3, n)) % 7 == 0 for n in range(1, N + 1))
E4 = [1] + [240 * sig(3, n) for n in range(1, N + 1)]
E4D = mul(E4, tau, N)
D2 = mul(tau, tau, N)
assert all((D2[n] - n * (E4D[n] - Fraction(E4[n], 2))) .numerator % 7 == 0 for n in range(1, N + 1))
primes = [p for p in range(2, 400) if all(p % d for d in range(2, int(p ** 0.5) + 1)) and p != 11]
assert all(any((tau[p] - p ** a - p ** (11 - a)) % 11 for p in primes) for a in range(10))
f11 = shift(mul(euler(2, 1, N), euler(2, 11, N), N), 1, N)
assert all((x - y) % 11 == 0 for x, y in zip(tau, f11))
checks += 5
print("Eisenstein route: tau(n) = n sigma_1(n) (5), tau(n) = n sigma_3(n) (7), Delta^2 = theta(E4 Delta - E4/2) (7);"
      " no tau(p) = p^a + p^(11-a) (11); Delta = eta(z)^2 eta(11z)^2 (11)")

# 5. l = 13
bad = next(n for n in range(6, B + 1, 13) if P[n] % 13)
checks += 1
print(f"l = 13: p({bad}) = {P[bad]} is not 0 mod 13 ({bad} = 13*{(bad - 6) // 13}+6)")
print(f"ALL {checks} PARTITION LATTICE CHECKS PASSED")
