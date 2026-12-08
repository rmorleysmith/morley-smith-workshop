#!/usr/bin/env python3
"""Exact calibration for tau-track/TauTrack/ShimuraKohnen (Lane B, 8 Dec 2026).

All arithmetic is over Q (fractions.Fraction); nothing is a float.

Notation as in the Lean files: a plus-space coefficient function c(N), N >= 0, supported on
N = 0, 3 (mod 4); Kohnen's operator

    (T(p^2) c)(N) = c(p^2 N) + (-N/p) p^(k-2) c(N) + p^(2k-3) c(N/p^2),

with (D/p) the Kronecker symbol (kronDisc D p; at p = 2 it reads D mod 8).

Checks:
  A. Cohen's numbers H(k-1, N) (generalised Bernoulli numbers) are T(p^2)-eigen with eigenvalue
     1 + p^(2k-3) for k = 3, 4, 6, 8, 10 and p = 2, 3, 5, 7, including N = 0
     (CohenEisenstein.kohnenT_zero, eigen_of_coeff_zero).
  B. k = 4: the counts #{u in E8 : |u|^2 = 2n, <u, alpha> = r} depend only on N = 4n - r^2 and
     equal H(3, N)/zeta(-5) (E_{4,1} <-> Cohen, Eichler-Zagier Theorem 2.1).
  C. k = 10, 12, 14: the plus forms of phi_{10,1}, phi_{12,1}, E4 phi_{10,1} have
     lambda_p = c(3p^2) + (-3/p) p^(k-2) equal to a_p of Delta E6, Delta E4 E6, Delta E4^2 E6
     (weights 18, 22, 26), and the Shimura lifts A_3, A_4 equal c(t) a(n)
     (ShimuraPlus.shimura_phiTen etc., plus the analytic half they leave open).
  D. k = 16: T(4), T(9) on S+_{31/2} (basis E6 phi_{10,1}, E4 phi_{12,1}) have the same
     characteristic polynomials as T_2, T_3 on S_30 (Kohnen's isomorphism is Hecke-equivariant).
  E. The Shimura lift of Cohen's numbers is H(k-1, t) sigma_{2k-3}(n)
     (CohenEisenstein.shimuraLift_eisenstein).

Run: ~/Math/.venv/bin/python scripts/numerics/shk_cohen_kohnen.py
"""
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import comb, isqrt

NMAX = 600  # plus-space coefficients are needed up to here


# ---------------------------------------------------------------- arithmetic helpers
def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def is_prime(n):
    return n >= 2 and factor(n) == {n: 1}


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return sorted(ds)


def mobius(n):
    f = factor(n)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)


def sigma(j, n):
    return sum(d ** j for d in divisors(n))


def kron_prime(D, p):
    """kronDisc D p."""
    if D % p == 0:
        return 0
    if p == 2:
        return 1 if D % 8 in (1, 7) else -1
    return 1 if pow(D % p, (p - 1) // 2, p) == 1 else -1


def kron(D, n):
    """(D/n) for n >= 1, completely multiplicative in n."""
    out = 1
    for p, e in factor(n).items():
        out *= kron_prime(D, p) ** e
    return out


@lru_cache(None)
def bernoulli(n):
    if n == 0:
        return Fr(1)
    return -sum(comb(n + 1, j) * bernoulli(j) for j in range(n)) / (n + 1)


def fundamental(N):
    """-N = D f^2 with D a fundamental discriminant (N > 0, N = 0, 3 mod 4)."""
    sq = 1
    for p, e in factor(N).items():
        sq *= p ** (e // 2)
    s = N // (sq * sq)
    if (-s) % 4 == 1:
        return -s, sq
    return -4 * s, sq // 2


@lru_cache(None)
def L_neg(D, r):
    """L(1 - r, chi_D) = -B_{r, chi_D}/r, B_{r,chi} = f^(r-1) sum_a chi(a) B_r(a/f)."""
    f = abs(D)
    B = Fr(0)
    for a in range(1, f + 1):
        ch = kron(D, a)
        if ch:
            B += ch * sum(comb(r, j) * bernoulli(j) * Fr(a) ** (r - j) * Fr(f) ** (j - 1)
                          for j in range(r + 1))
    return -B / r


@lru_cache(None)
def cohen(r, N):
    """Cohen's H(r, N)."""
    if N == 0:
        return -bernoulli(2 * r) / (2 * r)
    if N < 0 or N % 4 in (1, 2):
        return Fr(0)
    D, f = fundamental(N)
    tw = sum(mobius(d) * kron(D, d) * d ** (r - 1) * sigma(2 * r - 1, f // d) for d in divisors(f))
    return L_neg(D, r) * tw


def kohnen_T(c, k, p, N):
    """(T(p^2)c)(N); c is a function on N >= 0."""
    v = c(p * p * N) + kron_prime(-N, p) * Fr(p) ** (k - 2) * c(N)
    if N % (p * p) == 0:
        v += Fr(p) ** (2 * k - 3) * c(N // (p * p))
    return v


def ok(flag, msg):
    print(("ok   " if flag else "FAIL ") + msg)
    assert flag, msg


# ---------------------------------------------------------------- level-one q-expansions
QMAX = NMAX // 4 + 2


def eis(k, M):
    cst = {4: 240, 6: -504}[k]
    return [Fr(1)] + [Fr(cst * sigma(k - 1, n)) for n in range(1, M)]


def mul(a, b, M):
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(M)]


E4, E6 = eis(4, QMAX + 40), eis(6, QMAX + 40)
DELTA = [(x - y) / 1728 for x, y in zip(mul(mul(E4, E4, QMAX + 40), E4, QMAX + 40),
                                         mul(E6, E6, QMAX + 40))]

# ---------------------------------------------------------------- A: Cohen numbers are eigen
for k in (3, 4, 6, 8, 10):
    r = k - 1
    c = lambda N, r=r: cohen(r, N)
    good = all(kohnen_T(c, k, p, N) == (1 + Fr(p) ** (2 * k - 3)) * c(N)
               for p in (2, 3, 5, 7) for N in range(0, NMAX // 49 + 1) if N % 4 in (0, 3))
    ok(good, f"A  k={k}: H({r},N) is T(p^2)-eigen with 1+p^{2*k-3}, p<=7, N<={NMAX // 49}")

# ---------------------------------------------------------------- B: E8 root line, k = 4
def e8_vectors(maxnorm2):
    """E8 in doubled coordinates (D8 and the half-integer coset), with |u|^2 <= maxnorm2."""
    out = []
    for x in product(range(-4, 5, 2), repeat=8):           # integer vectors, coords in [-2, 2]
        if (sum(x) // 2) % 2 == 0 and sum(t * t for t in x) <= 4 * maxnorm2:
            out.append(x)
    for x in product((-3, -1, 1, 3), repeat=8):              # half-integer vectors
        if (sum(x) // 2) % 2 == 0 and sum(t * t for t in x) <= 4 * maxnorm2:
            out.append(x)
    return out


vecs = e8_vectors(6)
alpha = (2, -2, 0, 0, 0, 0, 0, 0)
counts = {}
for u in vecs:
    n2 = sum(t * t for t in u) // 4            # |u|^2
    r = sum(a * b for a, b in zip(u, alpha)) // 4
    counts[(n2 // 2, r)] = counts.get((n2 // 2, r), 0) + 1
ok(sum(v for (n, _), v in counts.items() if n == 1) == 240, "B  E8: 240 roots")
z5 = cohen(3, 0)
ok(z5 == Fr(-1, 252), "B  H(3,0) = zeta(-5) = -1/252")
ok(all(Fr(v) == cohen(3, 4 * n - r * r) / z5 for (n, r), v in counts.items()),
   "B  E8 root-line counts = H(3,4n-r^2)/zeta(-5) for |u|^2 <= 6 (E_{4,1} <-> Cohen)")

# ---------------------------------------------------------------- plus forms of cusp forms
def eis_jacobi(k):
    z = cohen(k - 1, 0)
    return lambda N: cohen(k - 1, N) / z if N >= 0 else Fr(0)


e41, e61 = eis_jacobi(4), eis_jacobi(6)


def times(a, h):
    """plus form of f(tau) phi(tau, z): N -> sum_m a(m) h(N - 4m)."""
    memo = {}

    def g(N):
        if N not in memo:
            memo[N] = sum(a[m] * h(N - 4 * m) for m in range(N // 4 + 1))
        return memo[N]
    return g


E44 = mul(E4, E4, QMAX + 40)
h10 = (lambda A, B: (lambda N: (A(N) - B(N)) / 144))(times(E6, e41), times(E4, e61))
h12 = (lambda A, B: (lambda N: (A(N) - B(N)) / 144))(times(E44, e41), times(E6, e61))
h14 = times(E4, h10)
ok((h10(3), h10(4), h12(3), h14(3)) == (1, -2, 1, 1), "C  c(3) = 1 for k = 10, 12, 14; "
   "phi_{10,1}: c(4) = -2")

# ---------------------------------------------------------------- C: lines k = 10, 12, 14
def eigenform(k):
    f = {18: mul(DELTA, E6, 60), 22: mul(mul(DELTA, E4, 60), E6, 60),
         26: mul(mul(DELTA, E44, 60), E6, 60)}[k]
    return f


for k, h in ((10, h10), (12, h12), (14, h14)):
    f = eigenform(2 * k - 2)
    for p in (2, 3, 5, 7):
        lam = h(3 * p * p) + kron_prime(-3, p) * Fr(p) ** (k - 2)
        ok(lam == f[p], f"C  k={k}: c(3p^2)+(-3/p)p^{k - 2} = a_p(weight {2 * k - 2}) = {lam} "
           f"at p={p}")
        ok(all(kohnen_T(h, k, p, N) == lam * h(N) for N in range(0, NMAX // (p * p) + 1)
               if N % 4 in (0, 3)), f"C  k={k}: T({p * p}) h = lambda h on N <= {NMAX // (p * p)}")
    for t in (3, 4):
        lift = [sum(kron(-t, d) * Fr(d) ** (k - 2) * h(t * (n // d) ** 2) for d in divisors(n))
                for n in range(1, 13)]
        ok(lift == [h(t) * f[n] for n in range(1, 13)],
           f"C  k={k}: Shimura lift A_{t}(n) = c({t}) a(n), n <= 12 (c({t}) = {h(t)})")

# ---------------------------------------------------------------- D: k = 16, dimension two
k = 16
b1, b2 = times(E6, h10), times(E4, h12)
Ns = (3, 4)
M = [[b1(N) for N in Ns], [b2(N) for N in Ns]]
det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
ok(det != 0, "D  E6 phi_{10,1}, E4 phi_{12,1} independent on N = 3, 4")


def coords(v):  # v = x b1 + y b2 on N = 3, 4
    x = (v[0] * M[1][1] - v[1] * M[1][0]) / det
    y = (M[0][0] * v[1] - M[0][1] * v[0]) / det
    return x, y


def charpoly(T):
    return (-(T[0][0] + T[1][1]), T[0][0] * T[1][1] - T[0][1] * T[1][0])


S30 = [mul(mul(DELTA, E6, 80), mul(E6, E6, 80), 80), mul(mul(DELTA, DELTA, 80), E6, 80)]


def hecke_level_one(f, p, kk, n):
    return f[p * n] + (Fr(p) ** (kk - 1) * f[n // p] if n % p == 0 else 0)


for p in (2, 3):
    cols = []
    for b in (b1, b2):
        img = [kohnen_T(b, k, p, N) for N in Ns]
        cols.append(coords(img))
        # the image is again in the span: check on more N
        x, y = coords(img)
        ok(all(kohnen_T(b, k, p, N) == x * b1(N) + y * b2(N)
               for N in range(0, NMAX // (p * p) + 1) if N % 4 in (0, 3)),
           f"D  T({p * p}) maps the basis into S+_(31/2) (checked N <= {NMAX // (p * p)})")
    Tplus = [[cols[0][0], cols[1][0]], [cols[0][1], cols[1][1]]]
    # T_p on S_30 in the basis g1 = Delta E6^3, g2 = Delta^2 E6, coordinates from a(1), a(2)
    g1, g2 = S30
    A = [[g1[1], g2[1]], [g1[2], g2[2]]]
    dA = A[0][0] * A[1][1] - A[0][1] * A[1][0]

    def c30(v):
        return ((v[0] * A[1][1] - A[0][1] * v[1]) / dA, (A[0][0] * v[1] - A[1][0] * v[0]) / dA)
    imgs = [c30([hecke_level_one(g, p, 30, n) for n in (1, 2)]) for g in (g1, g2)]
    T30 = [[imgs[0][0], imgs[1][0]], [imgs[0][1], imgs[1][1]]]
    ok(charpoly(Tplus) == charpoly(T30),
       f"D  charpoly of T({p * p}) on S+_(31/2) = charpoly of T_{p} on S_30: X^2 "
       f"+ ({charpoly(T30)[0]})X + ({charpoly(T30)[1]})")

# ---------------------------------------------------------------- E: the lift of Cohen's numbers
for k in (4, 6, 8):
    r = k - 1
    for t in (3, 4, 7, 8, 11):
        good = all(sum(kron(-t, d) * Fr(d) ** (k - 2) * cohen(r, t * (n // d) ** 2)
                       for d in divisors(n)) == cohen(r, t) * sigma(2 * k - 3, n)
                   for n in range(1, 8))
        ok(good, f"E  k={k}, t={t}: A_t(H({r},.)) = H({r},{t}) sigma_{2 * k - 3}(n), n <= 7")

print("all checks passed")
