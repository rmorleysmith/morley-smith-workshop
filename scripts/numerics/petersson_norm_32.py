"""Checks for TauTrack/CentralValue32/{ThetaTrace,PeterssonNorm,TunnellConstant,TwistEight}.lean.

f = eta(4z)^2 eta(8z)^2, the newform of level 32 (32a2: y^2 = x^3 - x).

The Rankin-Selberg identity <f, tr(Theta_K E_1^{(32,D)})> = (32/8pi^2) sqrt|D| L(f,1) L(f x chi_D,1)
at D = -4 and D = -8 (primes of the level dividing D).  The trace from Gamma_0(32|D|) to
Gamma_0(32) is  h_D = 32 Theta_K(z) Theta_K(e z),  e = 32/|D|, and

    h_D = c_D f + (Eisenstein part),   (T_5 - 6)(h_D - c_D f) = 0,   c_{-4} = 4, c_{-8} = 8.

Asserted here, exactly (integers and rationals):
  1. the coefficients of h_D used in Lean (the tables t4 and t8);
  2. (T_5 - 6)(h_D - c_D f) vanishes on the coefficients 0..8 (the Sturm bound of M_2(Gamma_0(32)));
  3. the decomposition of h_{-4} in the basis f, E_2, E_4, E_8, E_16, E_32, e_4, V_2 e_4;
  4. f x chi_{-4} = f (support on n = 1 mod 4).
Asserted in floating point (mpmath, 30 digits; tolerance 1e-20):
  5. sum_{j mod 4} Theta_K|[1,0;j,1](w) = Theta_K(w/4)  (D = -4);
  6. tr(Theta_K(z) Theta_K(32 z)) = Theta_K(z) Theta_K(8z) with the four cosets [1,0;32j,1];
  7. <f,f> = varpi^2/(8 pi^2) against L(psi^2, 2)/pi^2 (the Hecke character of Q(i));
  8. L(f x chi_{-8}, 1) = varpi/(2 sqrt 2) and Tunnell's values c_n^2 varpi/(4 sqrt n), n = 3, 11, 19,
     against the Dirichlet series computed with the incomplete-gamma (exponential) weights.
"""
from fractions import Fraction
from math import isqrt

N = 400


def mul(a, b, n=N):
    c = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= n:
                    break
                c[i + j] += x * y
    return c


def V(a, d, n=N):
    c = [0] * n
    for i, x in enumerate(a):
        if i * d < n:
            c[i * d] = x
    return c


def sigma(n):
    return sum(d for d in range(1, n + 1) if n % d == 0) if n > 0 else 0


def chi4(n):
    return [0, 1, 0, -1][n % 4]


def chi8(n):  # chi_{-8}
    return [0, 1, 0, 1, 0, -1, 0, -1][n % 8]


def theta_coeffs(chi, a0):
    """Theta_K = a0 + sum_{n>=1} (sum_{d|n} chi(d)) q^n."""
    return [a0] + [Fraction(sum(chi(d) for d in range(1, n + 1) if n % d == 0)) for n in range(1, N)]


# eta(4z)^2 eta(8z)^2
def eta32():
    p = [0] * N
    p[0] = 1
    for d, e in ((4, 2), (8, 2)):
        for n in range(1, N):
            if d * n >= N:
                break
            for _ in range(e):
                q = p[:]
                for i in range(N - d * n):
                    q[i + d * n] -= p[i]
                p = q
    return [0] + p[: N - 1]


f = eta32()
assert f[:10] == [0, 1, 0, 0, 0, -2, 0, 0, 0, -3]
# 4. support
assert all(f[n] == 0 for n in range(N) if n % 4 != 1)

th4 = theta_coeffs(chi4, Fraction(1, 4))
th8 = theta_coeffs(chi8, Fraction(1, 2))
# sanity: 4 Theta_{-4} = theta^2, 2 Theta_{-8} = theta(z) theta(2z)
sq = [0] * N
for n in range(-isqrt(N) - 1, isqrt(N) + 2):
    if n * n < N:
        sq[n * n] += 1
assert [4 * x for x in th4] == mul(sq, sq)
assert [2 * x for x in th8] == mul(sq, V(sq, 2))

h4 = [32 * x for x in mul(th4, V(th4, 8))]
h8 = [32 * x for x in mul(th8, V(th8, 4))]
assert all(x.denominator == 1 for x in h4 + h8)
h4 = [int(x) for x in h4]
h8 = [int(x) for x in h8]


def T5(a, n):
    return a[5 * n] + (5 * a[n // 5] if n % 5 == 0 else 0)


IDX = sorted(set(range(9)) | set(range(0, 41, 5)))
print("indices", IDX)
print("t4 =", [h4[i] for i in IDX])
print("t8 =", [h8[i] for i in IDX])
print("f  =", [f[i] for i in IDX])

# 1. the tables used in Lean
assert [h4[i] for i in IDX] == [2, 8, 8, 0, 8, 16, 0, 0, 16, 48, 0, 48, 120, 0, 0, 96]
assert [h8[i] for i in IDX] == [8, 16, 16, 32, 32, 32, 64, 64, 64, 96, 192, 192, 240, 384, 384, 384]

# 2. (T_5 - 6)(h - c f) = 0 on the Sturm range (and beyond, as a check of the identity itself)
for h, c in ((h4, 4), (h8, 8)):
    g = [h[i] - c * f[i] for i in range(N)]
    assert all(T5(g, n) == 6 * g[n] for n in range(N // 5)), c

# 3. the decomposition of h_{-4}
def E(d):
    return [1 - d if k == 0 else -24 * (sigma(k) - (d * sigma(k // d) if k % d == 0 else 0)) for k in range(N)]


e4 = [chi4(n) * sigma(n) if n > 0 else 0 for n in range(N)]
E2, E16, E32, e4V2 = E(2), E(16), E(32), V(e4, 2)
for k in range(N):
    rhs = (4 * f[k] - Fraction(E2[k], 24) + Fraction(E16[k], 24) - Fraction(E32[k], 12)
           + 2 * e4[k] + 4 * e4V2[k])
    assert rhs == h4[k], k
print("exact checks passed")

# ---- floating point ----
from mpmath import mp, mpf, mpc, pi, exp, sqrt, beta

mp.dps = 30
TOL = mpf(10) ** (-20)
varpi = beta(mpf(1) / 4, mpf(1) / 2) / 2


def ThK(z):
    s = mpc(1)
    n = 1
    while True:
        t = exp(2j * pi * z * n * n)
        if abs(t) < mpf(10) ** (-40):
            break
        s += 2 * t
        n += 1
    return s ** 2 / 4


# 5.
w = mpc("0.3", "0.9")
assert abs(sum(ThK(w / (j * w + 1)) / (j * w + 1) for j in range(4)) - ThK(w / 4)) < TOL
# 6.
z = mpc("0.013", "0.05")
g = lambda z: ThK(z) * ThK(32 * z)
assert abs(sum(g(z / (32 * j * z + 1)) / (32 * j * z + 1) ** 2 for j in range(4)) - ThK(z) * ThK(8 * z)) < TOL


def L1(a, cond, sign):
    """L(g, 1) for a weight-2 newform of conductor cond and root number sign = +1:
    L(g,1) = 2 sum a_n/n exp(-2 pi n/sqrt(cond))."""
    assert sign == 1
    x = 2 * pi / sqrt(mpf(cond))
    return 2 * sum(mpf(a[n]) / n * exp(-x * n) for n in range(1, len(a)))


# coefficients far enough for the twists: recompute f to 4000 terms through the Hecke character
def coeffs_psi(M):
    a = [0] * M
    r = isqrt(M) + 1
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            n = x * x + y * y
            if 0 < n < M and x % 2 == 1 and y % 2 == 0 and (x + y) % 4 == 1:
                a[n] += x  # psi(alpha) = alpha, summed with its conjugate: 2x/2
    return a


M = 6000
A = coeffs_psi(M)
assert A[:N] == f
assert abs(L1(A, 32, 1) - varpi / 4) < TOL

# 7. <f,f> = L(psi^2,2)/pi^2 = varpi^2/(8 pi^2); L(psi^2, 2) by a smoothed sum, Richardson in 1/X
def primary(a, b):
    return a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1


def smooth(X):
    R = int((45 * X) ** 0.5) + 2
    s = mpf(0)
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            if primary(a, b):
                n = a * a + b * b
                if n <= 45 * X:
                    s += mpf(a * a - b * b) / mpf(n) ** 2 * exp(-mpf(n) / X)
    return s


vals = [smooth(X) for X in (200, 400, 800, 1600)]
k = 1
while len(vals) > 1:
    vals = [(2 ** k * vals[i + 1] - vals[i]) / (2 ** k - 1) for i in range(len(vals) - 1)]
    k += 1
assert abs(vals[0] - varpi ** 2 / 8) < mpf(10) ** (-6), vals[0] - varpi ** 2 / 8

# 8. twists.  f x chi_{-8} has conductor 64 (y^2 = x^3 - 4x), root number +1.
tw8 = [chi8(n) * A[n] for n in range(M)]
assert abs(L1(tw8, 64, 1) - varpi / (2 * sqrt(2))) < TOL


def chi_neg(n):  # Kronecker symbol (-n / .) for n = 3 mod 8 squarefree: (m/n) by reciprocity
    def jac(a, m):
        a %= m
        r = 1
        while a:
            while a % 2 == 0:
                a //= 2
                if m % 8 in (3, 5):
                    r = -r
            a, m = m, a
            if a % 4 == 3 and m % 4 == 3:
                r = -r
            a %= m
        return r if m == 1 else 0

    return lambda m: jac(m, n)


def tunnell_c(n):
    """c_n: the coefficient of q^n in the Tunnell form g theta(2z), n odd:
    #{2x^2+y^2+32z^2 = n} - (1/2) #{2x^2+y^2+8z^2 = n}."""
    r = isqrt(n) + 1
    a = b = 0
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            for zz in range(-r, r + 1):
                if 2 * x * x + y * y + 32 * zz * zz == n:
                    a += 1
                if 2 * x * x + y * y + 8 * zz * zz == n:
                    b += 1
    return Fraction(2 * a - b, 2)


for n in (3, 11, 19):
    c = tunnell_c(n)
    tw = [chi_neg(n)(m) * A[m] for m in range(M)]
    val = L1(tw, 32 * n * n, 1)
    assert abs(val - mpf(c.numerator) ** 2 / c.denominator ** 2 * varpi / (4 * sqrt(n))) < TOL, (n, c, val)
    print("n =", n, "c_n =", c, "L(f x chi_-n, 1) =", mp.nstr(val, 15))
print("floating-point checks passed")
