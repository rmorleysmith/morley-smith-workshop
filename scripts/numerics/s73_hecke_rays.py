"""S73 §11 (round 7) calibration: Hecke rays, the weight-11/2 anisotropy, quaternion neighbours.

[Lean] S73/RayEuler.lean, S73/QuaternionNeighbours.lean, S73/LatticeSimilitude.lean.

Exact, asserted:
 (1) Hurwitz's recursion r3(p^2 n) = (p + 1 - (-n/p)) r3(n) - p r3(n/p^2), p <= 13, p^2 n <= N
     (Lean: HurwitzRecAt, decide witnesses hurwitzRecAt_r3_small);
 (2) the ray law r3(n0 m^2) = r3(n0) * sum_{d | m} mu(d) (-n0/d) sigma(m/d) for odd m and n0 with
     no odd square factor (Lean: ray_eq, rayFactor); r3(4n) = r3(n);
 (2') D_log = -d/ds on a ray: with a(p^k) = r3(n0 p^(2k)) / r3(n0), Newton's identity
     k a(p^k) = sum_{i=1..k} g_i a(p^(k-i)) holds with g_i = 1 + p^i - chi(p)^i, the ghost
     components of the Witt vector [1] + [p] - [chi(p)]: the Dirichlet coefficients of the
     logarithmic derivative are Lambda(p^i) g_i, so a zero of L(s, chi) of order m is a simple pole
     of D_log of the ray with residue m;
 (3) Pall's neighbour count: y in the shell p^2 n is hit 8 (1 + (-n/p)[p | y] + p [p^2 | y]) times
     by gamma x gamma-bar, gamma Lipschitz of norm p, x in the shell n (Lean: NeighbourCount,
     witnesses neighbourCount_*; hurwitzRecAt_of_neighbourCount);
 (4) the quaternion matrices g(gamma) satisfy g^T g = p^2 I; half-integer (Hurwitz) gamma give
     g = 4 * integral (Lean: isSimilitude_qmat, hurwitz_q*_dvd); the rotation average
     sum_gamma P4(g x) = 8 lambda_p P4(x), P4 = 5(x^4 + y^4 + z^4) - 3|x|^4, by sympy
     (Lean: sum_P4_qact_three ... thirteen);
 (5) the weight-11/2 relation B(p^2 n) + (-n/p) p^4 B(n) + p^9 B(n/p^2) = lambda_p B(n),
     B(n) = sum_{|k|^2 = n} P4(k), for every odd prime with p^2 <= N
     (Lean: heckeB_of_neighbourCount);
     lambda_p = a_p of f = eta(z)^8 eta(2z)^8 (2E2(2z) - E2(z)), the newform of level 2 and
     weight 10 (S_10(Gamma_0(2)) is one-dimensional); Deligne's bound lambda_p^2 < 4 p^9;
 (6) the tree: primitive Lipschitz quaternions of norm p^j number 8 (p + 1) p^(j - 1); the
     non-backtracking ensemble after j steps, sum over primitive gamma of norm p^j of P4(g x), is
     8 Lprim(p^j) P4(x), Lprim(p^j) = L(p^j) - p^8 L(p^(j-2)), L(p^(j+1)) = lambda_p L(p^j)
     - p^9 L(p^(j-1)) (the Hecke recursion of f), by sympy for p = 3, j <= 3 and p = 5, j <= 2
     (Lean, p = 3, j = 2: sum_P4_qact_nine, sum_P4_two_steps);
Floats, printed, not asserted:
 (7) the ray series sum_{m odd} r3(n0 m^2) m^-s at s = 5 against
     r3(n0) (1 - 2^-s) zeta(s) (1 - 2^(1-s)) zeta(s - 1) / L(s, chi) (Lean: LSeries_ray);
 (8) the ray through n0 = 3: chi = (-3/.) on odd m, so L(s, chi) = (1 + 2^-s) L(s, chi_-3); the
     factor 1 + 2^-s vanishes on s = pi i (2k + 1) / log 2, where the numerator does not, so the
     ray series has poles there, half-way between the points of the dyadic line (in the shell
     variable n = n0 m^2 at pi i (k + 1/2) / log 2; Lean: tendsto_norm_rayOne_half for n0 = 1);
     for n0 = 1 the trivial zeros rho = -1, -3, ... of L(s, chi_4) are not poles: zeta(rho - 1) = 0;
 (9) the anisotropy factor per step lambda_p / (p^4 (p + 1)) = 2 sqrt(p) cos(theta_p) / (p + 1)
     against the bound 2 sqrt(p) / (p + 1), and the non-backtracking factors
     c_j = Lprim(p^j) / (p^(4j) (p + 1) p^(j-1)) = p^(-j/2) p/(p+1) (U_j - U_(j-2)/p)(cos theta_p).
Run: ~/Math/.venv/bin/python scripts/numerics/s73_hecke_rays.py
"""
import itertools
import math
from collections import Counter

import mpmath as mp
import numpy as np
import sympy as sp

PRIMES = list(sp.primerange(3, 400))


def jacobi(a, n):
    """The Jacobi symbol (a/n) for odd n > 0."""
    a %= n
    t = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


# ---------- shells: r3(n) and B(n) = sum P4(k), exact integers ----------
N = 120000
R = math.isqrt(N) + 1
xs = np.arange(-R, R + 1)
x2 = xs * xs
x2 = x2[x2 <= N]
c1 = np.bincount(x2, minlength=N + 1)[:N + 1].astype(np.int64)
q1 = np.zeros(N + 1, np.int64)
np.add.at(q1, x2, x2.astype(np.int64) ** 2)


def conv(a, b):
    out = np.zeros(N + 1, np.int64)
    for i in np.nonzero(a)[0]:
        out[i:] += a[i] * b[:N + 1 - i]
    return out


c2 = conv(c1, c1)
q2 = 2 * conv(q1, c1)
r3 = conv(c1, c2)
q3 = conv(q1, c2) + conv(c1, q2)
nn = np.arange(N + 1, dtype=np.int64)
B = 5 * q3 - 3 * nn * nn * r3
assert list(r3[:12]) == [1, 6, 12, 8, 6, 24, 24, 0, 12, 30, 24, 24]

# (1) Hurwitz
for p in (3, 5, 7, 11, 13):
    for n in range(N // (p * p) + 1):
        rhs = (p + 1 - jacobi(-n, p)) * int(r3[n]) - (p * int(r3[n // (p * p)]) if n % (p * p) == 0
                                                     else 0)
        assert int(r3[p * p * n]) == rhs, (p, n)
print(f"(1) Hurwitz's recursion for p = 3, 5, 7, 11, 13 and p^2 n <= {N}  [exact]")

# (2) rays
mu = {d: int(sp.mobius(d)) for d in range(1, math.isqrt(N) + 2)}
sig = {d: int(sp.divisor_sigma(d)) for d in range(1, math.isqrt(N) + 2)}
nrays = 0
for n0 in range(1, 400):
    if any(n0 % (p * p) == 0 for p in PRIMES if p * p <= n0):
        continue
    for m in range(1, math.isqrt(N // n0) + 1, 2):
        fac = sum(mu[d] * jacobi(-n0, d) * sig[m // d] for d in sp.divisors(m))
        assert int(r3[n0 * m * m]) == int(r3[n0]) * fac, (n0, m)
    nrays += 1
assert all(r3[4 * n] == r3[n] for n in range(N // 4 + 1))
print(f"(2) r3(n0 m^2) = r3(n0) (sigma 1_odd * mu chi)(m) on {nrays} rays n0 < 400, n0 m^2 <= {N}; "
      f"r3(4n) = r3(n)  [exact]")
nchk = 0
for n0 in (1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22):
    for p in (3, 5, 7, 11, 13):
        chi = jacobi(-n0, p)
        a = [int(r3[n0 * p ** (2 * j)]) // int(r3[n0]) for j in range(8) if n0 * p ** (2 * j) <= N]
        for k in range(1, len(a)):
            assert k * a[k] == sum((1 + p ** i - chi ** i) * a[k - i] for i in range(1, k + 1))
            nchk += 1
print(f"(2') D_log on rays: Newton's identity with ghost components 1 + p^i - chi(p)^i, "
      f"{nchk} cases  [exact]")


# (3), (4) quaternions
def gmat(a, b, c, d):
    return [[a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c)],
            [2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b)],
            [2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d]]


def quats(m, primitive=False):
    r = math.isqrt(m)
    out = [g for g in itertools.product(range(-r, r + 1), repeat=4) if sum(t * t for t in g) == m]
    if primitive:
        out = [g for g in out if math.gcd(*g) == 1]
    return out


box = 7 * math.isqrt(40) + 2
pts = np.array(list(itertools.product(range(-box, box + 1), repeat=3)), dtype=np.int64)
nrm = (pts * pts).sum(1)
for p in (3, 5, 7):
    Gs = np.array([gmat(*g) for g in quats(p)], dtype=np.int64)
    assert len(Gs) == 8 * (p + 1)
    for n in range(1, 40):
        sh = pts[nrm == n]
        cnt = Counter(map(tuple, np.einsum('gij,kj->gki', Gs, sh).reshape(-1, 3)))
        target = pts[nrm == p * p * n]
        assert set(cnt) <= set(map(tuple, target))
        for y in map(tuple, target):
            w = 1 + (jacobi(-n, p) if all(t % p == 0 for t in y) else 0) \
                + (p if all(t % (p * p) == 0 for t in y) else 0)
            assert cnt.get(y, 0) == 8 * w, (p, n, y)
print("(3) Pall's neighbour counts 8 (1 + (-n/p)[p | y] + p [p^2 | y]), p = 3, 5, 7, n < 40  "
      "[exact]")

x, y, z = sp.symbols('x y z')
X = sp.Matrix([x, y, z])


def P4(v):
    return 5 * (v[0] ** 4 + v[1] ** 4 + v[2] ** 4) - 3 * (v[0] ** 2 + v[1] ** 2 + v[2] ** 2) ** 2


P4X = sp.expand(P4(X))


def rot_sum(qs):
    return sp.expand(sum(P4(sp.Matrix(gmat(*g)) * X) for g in qs))


lam_rot = {}
for p in (3, 5, 7, 11, 13):
    for g in quats(p):
        G = sp.Matrix(gmat(*g))
        assert G.T * G == p * p * sp.eye(3)
    ratio = sp.cancel(rot_sum(quats(p)) / P4X)
    assert ratio.is_integer and ratio % 8 == 0
    lam_rot[p] = int(ratio) // 8
for g in itertools.product((1, 3, -1, -3), repeat=4):
    assert all(v % 4 == 0 for row in gmat(*g) for v in row)
print(f"(4) g^T g = p^2 I; Hurwitz g = 4 * integral; sum_gamma P4(g x) = 8 lambda_p P4(x) with "
      f"lambda_p = {lam_rot}  [exact]")

# (5) weight 11/2 and the newform
lam = {}
for p in PRIMES:
    if p * p > N:
        break
    lp = None
    for k in range(N // (p * p) + 1):
        lhs = int(B[p * p * k]) + jacobi(-k, p) * p ** 4 * int(B[k]) \
            + (p ** 9 * int(B[k // (p * p)]) if k % (p * p) == 0 else 0)
        if lp is None and B[k] != 0:
            assert lhs % int(B[k]) == 0
            lp = lhs // int(B[k])
        assert lhs == (lp or 0) * int(B[k]), (p, k)
    lam[p] = lp
assert all(lam[p] == lam_rot[p] for p in lam_rot)
M = 400


def eta_pow(e, step):
    s = [0] * M
    s[0] = 1
    for n in range(1, M):
        if n * step >= M:
            break
        for _ in range(e):
            s = [s[i] - (s[i - n * step] if i >= n * step else 0) for i in range(M)]
    return s


def mul(a, b):
    out = [0] * M
    for i, ai in enumerate(a):
        if ai:
            for j in range(M - i):
                out[i + j] += ai * b[j]
    return out


sg = [0] + [int(sp.divisor_sigma(k)) for k in range(1, M)]
E = [1] + [24 * sg[k] - (48 * sg[k // 2] if k % 2 == 0 else 0) for k in range(1, M)]  # 2E2(2z)-E2
f = [0] + mul(mul(eta_pow(8, 1), eta_pow(8, 2)), E)[:M - 1]
assert f[1] == 1 and f[2] == 16
ap = {p: f[p] for p in lam if p < M}
assert all(ap[p] == lam[p] for p in ap)
assert all(lam[p] ** 2 < 4 * p ** 9 for p in lam)
print(f"(5) the weight-11/2 relation for B holds for {len(lam)} primes 3..{max(lam)}; "
      f"lambda_p = a_p of eta^8(z) eta^8(2z)(2E2(2z) - E2(z)) = q + 16q^2 + ...; "
      f"lambda_p^2 < 4 p^9  [exact]")
print(f"    a_p: {[ap[p] for p in PRIMES[:8]]}")

# (6) the tree
for p in (3, 5):
    for j in (1, 2, 3):
        assert len(quats(p ** j, primitive=True)) == 8 * (p + 1) * p ** (j - 1)


def Lfull(p, j):
    a, b = 1, lam[p]          # L(1), L(p)
    if j == 0:
        return 1
    for _ in range(j - 1):
        a, b = b, lam[p] * b - p ** 9 * a
    return b


def Lprim(p, j):
    return Lfull(p, j) - (p ** 8 * Lfull(p, j - 2) if j >= 2 else 0)


for p, jmax in ((3, 3), (5, 2)):
    for j in range(1, jmax + 1):
        assert sp.expand(rot_sum(quats(p ** j, primitive=True)) - 8 * Lprim(p, j) * P4X) == 0
        assert sp.expand(rot_sum(quats(p ** j)) - 8 * Lfull(p, j) * P4X) == 0
print("(6) primitive quaternions of norm p^j: 8(p+1)p^(j-1) (p = 3, 5; j <= 3); the ensemble after "
      "j steps acts on P4 by the Hecke recursion of f, all gamma and primitive gamma "
      "(p = 3, j <= 3; p = 5, j <= 2)  [exact]")

# ---------- floats ----------
mp.mp.dps = 30


def Lray(n0, s, mmax=20001):
    return mp.fsum(jacobi(-n0, m) * mp.mpf(m) ** (-s) for m in range(1, mmax, 2))


s = 5
print("(7) the ray series at s = 5 against r3(n0)(1-2^-s)zeta(s)(1-2^(1-s))zeta(s-1)/L(s, chi):")
for n0 in (1, 2, 3, 5, 6, 10):
    lhs = mp.fsum(int(r3[n0 * m * m]) * mp.mpf(m) ** (-s)
                  for m in range(1, math.isqrt(N // n0) + 1, 2))
    rhs = int(r3[n0]) * (1 - mp.mpf(2) ** (-s)) * mp.zeta(s) * (1 - mp.mpf(2) ** (1 - s)) \
        * mp.zeta(s - 1) / Lray(n0, s)
    print(f"    n0 = {n0}: partial sum {mp.nstr(lhs, 12)}, formula {mp.nstr(rhs, 12)}")


def L3(s):
    return mp.dirichlet(s, [0, 1, -1])


print(f"(8) n0 = 3: L(4, chi) = {mp.nstr(Lray(3, 4), 15)}, (1 + 2^-4) L(4, chi_-3) = "
      f"{mp.nstr((1 + mp.mpf(2) ** -4) * L3(4), 15)}")
for k in (0, 1):
    sk = mp.mpc(0, mp.pi * (2 * k + 1) / mp.log(2))
    num = 8 * (1 - mp.power(2, -sk)) * mp.zeta(sk) * (1 - mp.power(2, 1 - sk)) * mp.zeta(sk - 1)
    Fs = [8 * (1 - mp.power(2, -(sk + e))) * mp.zeta(sk + e) * (1 - mp.power(2, 1 - sk - e))
          * mp.zeta(sk + e - 1) / ((1 + mp.power(2, -(sk + e))) * L3(sk + e))
          for e in (mp.mpf('1e-6'), mp.mpf('1e-9'))]
    zk = abs(1 + mp.power(2, -sk))
    print(f"    s_{k} = pi i ({2 * k + 1}) / log 2: |1 + 2^-s| = {mp.nstr(zk, 3)}, "
          f"|numerator| = {mp.nstr(abs(num), 8)}, |L(s, chi_-3)| = {mp.nstr(abs(L3(sk)), 8)}; "
          f"eps |F(s_k + eps)| at eps = 1e-6, 1e-9: {mp.nstr(abs(Fs[0]) * 1e-6, 8)}, "
          f"{mp.nstr(abs(Fs[1]) * 1e-9, 8)}")
print(f"    in the shell variable the poles sit at pi i (k + 1/2) / log 2, spacing "
      f"{math.pi / math.log(2):.6f}, half-way between the dyadic points pi i k / log 2")


def L4(s):
    return mp.dirichlet(s, [0, 1, 0, -1])


def ray1(s):
    return (1 - mp.power(2, -s)) * mp.zeta(s) * (1 - mp.power(2, 1 - s)) * mp.zeta(s - 1) / L4(s)


e8 = mp.mpf('1e-8')
print("    n0 = 1 at the trivial zeros of L(s, chi_4): zeta(rho - 1) = 0 too, so the ray is "
      "finite; ray(rho -+ 1e-8) / r3(1) at rho = -1, -3, -5: "
      + ", ".join(f"{mp.nstr(ray1(r - e8), 8)} / {mp.nstr(ray1(r + e8), 8)}" for r in (-1, -3, -5)))

print("(9) the anisotropy factor per step, lambda_p / (p^4 (p+1)), against 2 sqrt(p) / (p+1):")
for p in PRIMES[:8]:
    print(f"    p = {p}: {lam[p] / (p ** 4 * (p + 1)):+.6f}  "
          f"(bound {2 * math.sqrt(p) / (p + 1):.6f}, cos theta_p = {lam[p] / (2 * p ** 4.5):+.6f})")
for p in (3, 5):
    th = math.acos(lam[p] / (2 * p ** 4.5))
    cs = [Lprim(p, j) / (p ** (4 * j) * (p + 1) * p ** (j - 1)) for j in range(1, 11)]
    U = [math.sin((j + 1) * th) / math.sin(th) for j in range(-1, 11)]
    pred = [p ** (-j / 2) * p / (p + 1) * (U[j + 1] - (U[j - 1] / p if j >= 2 else 0))
            for j in range(1, 11)]
    print(f"    p = {p}, non-backtracking c_j, j = 1..10: " + ", ".join(f"{c:+.3e}" for c in cs))
    print(f"           p^(-j/2) p/(p+1)(U_j - U_(j-2)/p):  " + ", ".join(f"{c:+.3e}" for c in pred))
