r"""Calibration for tau-track/TauTrack/HodgeRho/RankinPsiSqFE.lean (lane C, M4, 8 Dec 2026):
the sign W in Lambda(5 - s) = W Lambda(s) for L(f16 x f27, s), f16 = eta(4z)^6 and
f27 = eta(3z)^2 eta(9z)^2 Theta_A2(3z).

Lambda*(s) = Q^s Gamma(s) Gamma(s - 2) L(s), Q = 432/(4 pi^2), is the Mellin transform of
theta(y) = sum_n r_n phi(n y / Q), phi(x) = 2 x^{-1} K_2(2 sqrt x), with r_n the coefficients of
L(f16 x f27, s) = L(chi_12, 2s - 4) sum a_n b_n n^{-s}.  The functional equation is equivalent to
theta(1/y) = W y^5 theta(y).  Floats: calibration only, nothing in Lean is asserted from them.
Output on 8 Dec 2026: the ratio is 1.0 to 20 digits at y = 1.1 and y = 1.25, so W = +1.
"""
import numpy as np
import mpmath as mp

N = 30000

def euler(M):
    # prod_{n>=1} (1 - q^n) up to q^M via pentagonal numbers
    e = np.zeros(M + 1, dtype=np.int64)
    k = 0
    while True:
        for kk in ([k] if k == 0 else [k, -k]):
            g = kk * (3 * kk - 1) // 2
            if g <= M:
                e[g] += (-1) ** (kk % 2)
        k += 1
        if k * (3 * k - 1) // 2 > M:
            break
    return e

def mul(a, b, M):
    return np.convolve(a, b)[: M + 1]

def expand(a, d, M):
    r = np.zeros(M + 1, dtype=np.int64)
    idx = np.arange(len(a)) * d
    ok = idx <= M
    r[idx[ok]] = a[ok]
    return r

E = euler(N)
# f16 = q * E(q^4)^6
E4 = expand(E, 4, N)
p = E4.copy()
for _ in range(5):
    p = mul(p, E4, N)
a = np.zeros(N + 1, dtype=np.int64); a[1:] = p[: N]
# f27 = q * E(q^3)^2 E(q^9)^2 * Theta_A2(q^3)
E3 = expand(E, 3, N); E9 = expand(E, 9, N)
t = mul(mul(E3, E3, N), mul(E9, E9, N), N)
th = np.zeros(N + 1, dtype=np.int64)
R = int(np.sqrt(N)) + 2
for x in range(-R, R + 1):
    for y in range(-R, R + 1):
        v = 3 * (x * x + x * y + y * y)
        if v <= N:
            th[v] += 1
g = mul(t, th, N)
b = np.zeros(N + 1, dtype=np.int64); b[1:] = g[: N]
print("a[1..12]", a[1:13].tolist())
print("b[1..12]", b[1:13].tolist())
ab = [int(a[n]) * int(b[n]) for n in range(N + 1)]

def chi12(m):
    c4 = 0 if m % 2 == 0 else (1 if m % 4 == 1 else -1)
    c3 = 0 if m % 3 == 0 else (1 if m % 3 == 1 else -1)
    return c4 * c3

rs = [0] * (N + 1)
m = 1
while m * m <= N:
    c = chi12(m) * m ** 4
    if c:
        for k in range(1, N // (m * m) + 1):
            rs[m * m * k] += c * ab[k]
    m += 1
print("rs[1..13]", rs[1:14])

mp.mp.dps = 30
Q = mp.mpf(432) / (4 * mp.pi ** 2)

def phi(x):
    return 2 / x * mp.besselk(2, 2 * mp.sqrt(x))

def theta(y):
    s = mp.mpf(0)
    for n in range(1, N + 1):
        if rs[n]:
            x = n * y / Q
            if 2 * mp.sqrt(x) > 80:
                break
            s += rs[n] * phi(x)
    return s

for y in [mp.mpf(1), mp.mpf('1.1'), mp.mpf('1.25')]:
    t1 = theta(1 / y)
    t2 = y ** 5 * theta(y)
    print("y =", y, " theta(1/y) / (y^5 theta(y)) =", mp.nstr(t1 / t2, 20))
