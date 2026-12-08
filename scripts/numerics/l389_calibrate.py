"""Calibration for Rank389*: the rank-two rung for 389a1 (y^2 + y = x^3 + x^2 - 2x).

1. a_n(389a1) for n <= 40 from point counts over F_p (exact integers) and the Hecke recursions.
2. The series Lambda''(1) = 2 * sum_n a_n K(n x), x = 2 pi / sqrt(389),
   K(y) = int_1^oo log^2 t e^{-yt} dt, and L''(1) = 2 x sum_n a_n K(n x)
   (mpmath, calibration only: L''(389a1, 1)/2 = 0.7593...).
3. The exact rational check used in Rank389Clause.lean: chord lower bound for K(x), tangent
   upper bounds for K(2x), K(3x), K(y) <= 2 e^{-y}/y^3 for the other negative terms n <= 20,
   tail (2/x^3) e^{-21x}/(1 - e^{-x}); all with rational enclosures of pi, sqrt 389, e^{-x},
   log 2, in Fraction arithmetic. Prints the certified lower bound for sum a_n K(n x).
"""
from fractions import Fraction as Q

# --- 1. coefficients -------------------------------------------------------------------------
def affine_count(p):
    return sum(1 for X in range(p) for Y in range(p) if (Y * Y + Y - (X**3 + X * X - 2 * X)) % p == 0)

def primes(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p**0.5) + 1))]

M = 40
ap = {p: p - affine_count(p) for p in primes(M)}
a = [0] * (M + 1)
a[1] = 1
def apow(p, e):
    if p == 389:
        return ap[p] ** e
    v = [1, ap[p]]
    for _ in range(2, e + 1):
        v.append(ap[p] * v[-1] - p * v[-2])
    return v[e]
for n in range(2, M + 1):
    m, val = n, 1
    for p in primes(n):
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        if e:
            val *= apow(p, e)
    a[n] = val
print("a_n, n <= 40:", a[1:])
assert a[1:21] == [1, -2, -2, 2, -3, 4, -5, 0, 1, 6, -4, -4, -3, 10, 6, -4, -6, -2, 5, -6]

# --- 2. calibration (floating point, not asserted) -------------------------------------------
try:
    from mpmath import mp, quad, log, exp, pi, sqrt, inf
    mp.dps = 30
    x = 2 * pi / sqrt(389)
    K = lambda y: quad(lambda t: log(t) ** 2 * exp(-y * t), [1, 2, 4, 8, 16, 32, 64, inf])
    S = sum(a[n] * K(n * x) for n in range(1, M + 1))
    print("calibration: sum a_n K(nx) =", S, " L''(1) = 2 x S =", 2 * x * S, " L''(1)/2 =", x * S)
except ImportError:
    pass

# --- 3. the exact rational check -------------------------------------------------------------
pi_lo, pi_hi = Q(3141592, 10**6), Q(3141593, 10**6)
s_lo, s_hi = Q(19723, 1000), Q(197231, 10000)
assert s_lo**2 < 389 < s_hi**2
x_lo, x_hi = Q(31856, 10**5), Q(31858, 10**5)
assert x_lo * s_hi < 2 * pi_lo and 2 * pi_hi < x_hi * s_lo
u_lo, u_hi = Q(31389, 10**4), Q(31392, 10**4)          # u = 1/x
assert u_lo < 1 / x_hi and 1 / x_lo < u_hi

def fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r
def exp_enclosure(q, n=10):  # Real.exp_bound: |e^q - sum_{m<n} q^m/m!| <= |q|^n (n+1)/(n! n)
    s = sum(q**m / fact(m) for m in range(n))
    err = abs(q)**n * Q(n + 1, fact(n) * n)
    return s - err, s + err
E_lo, E_hi = Q(72718, 10**5), Q(7272, 10**4)
assert E_lo <= exp_enclosure(-x_hi)[0] and exp_enclosure(-x_lo)[1] <= E_hi
l_lo, l_hi = Q(6931, 10**4), Q(6932, 10**4)              # log 2

B_lo = (E_lo**2 * (u_lo + u_lo**2 + u_lo**3 / 2) - E_hi**4 * (u_hi**2 + 3 * u_hi**3 / 8)
        - E_hi**8 * (3 * u_hi**2 / 4 + 3 * u_hi**3 / 32) - E_hi**16 * (16 * u_hi + u_hi**2 + u_hi**3 / 32))
L1 = l_lo**2 * B_lo
w2 = 2 * l_hi - Q(3, 4)
U2 = E_hi**2 * (w2**2 * u_hi / 2 + w2 * u_hi**2 / 8 + u_hi**3 / 64)
w3 = l_hi - Q(1, 2)
U3 = E_hi**3 * (w3**2 * u_hi / 3 + w3 * u_hi**2 / 9 + u_hi**3 / 54)
crude = sum(-a[n] * 2 * E_hi**n * u_hi**3 / n**3 for n in range(5, 21) if a[n] < 0)
tail = 2 * u_hi**3 * E_hi**21 / (1 - E_hi)
lower = L1 - 2 * U2 - 2 * U3 - crude - tail
print("L1 >=", float(L1), " U2 <=", float(U2), " U3 <=", float(U3), " crude <=", float(crude),
      " tail <=", float(tail))
print("certified: sum a_n K(nx) >=", float(lower), "(exact rational, positive:", lower > 0, ")")
assert lower > Q(1, 4)
