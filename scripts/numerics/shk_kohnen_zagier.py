"""Round 9 of the D = -4 lift (TauTrack/ShimuraKohnen/LiftWitness.lean, LiftHecke.lean).

Exact integers (asserted):
  * phi_{10,1} = eta^18 theta_1^2, normalised by c(3) = 1, gives the plus form h = sum c(N) q^N of
    weight 19/2 (lambda = 9): c(3) = 1, c(4) = -2, c(12) = -272, c(27) = -4284.
  * The lift at t = 4: sum_{de = n} chi_{-4}(d) d^8 c(4 e^2) = c(4) tau_18(n) = -2 tau_18(n), with
    Delta E_6 = sum tau_18(n) q^n (Lean: liftCoeff_hTen, A(n) = C_9 c(4) tau_18(n), C_9 = 2048).
  * Kohnen's eigenvalue ev(p) = c(3p^2) + (-3/p) p^8 equals tau_18(p) (Lean: heckeAF_evTen).

Floats (printed, never asserted): Kohnen-Zagier at fundamental D < 0 (lambda = 9 is odd, so
(-1)^lambda D > 0 means D < 0). Kohnen-Zagier [memory]:
    c(|D|)^2 / <h, h> = ((lambda - 1)! / pi^lambda) |D|^(lambda - 1/2) L(f, D, lambda) / <f, f>,
f = Delta E_6, L(f, D, s) = sum (D/n) tau_18(n) n^-s. The Petersson norms cancel in
    R_D = c(|D|)^2 / (|D|^(17/2) L(f, D, 9)),
which should not depend on D. L(f, D, 9) is computed by the rapidly convergent series
    L(f, D, 9) = 2 sum_n (D/n) tau_18(n) n^-9 Gamma(9, 2 pi n / |D|) / Gamma(9),
from Lambda(s) = (|D| / 2 pi)^s Gamma(s) L(f, D, s) = Lambda(18 - s) (root number
(-1)^9 (D/-1) = +1 for D < 0). The split point t of the Mellin integral is varied as a check of
the functional equation.
"""
from collections import defaultdict

import mpmath as mp

mp.mp.dps = 30

PREC = 150   # Jacobi q-exponents
NTAU = 420   # coefficients of Delta E_6


def mul(a, b, prec):
    c = [0] * (prec + 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j in range(0, min(len(b), prec - i + 1)):
            c[i + j] += x * b[j]
    return c


def euler(prec):
    """prod_{k >= 1} (1 - q^k) by the pentagonal number theorem."""
    s = [0] * (prec + 1)
    k = 0
    while True:
        done = True
        for kk in ([k] if k == 0 else [k, -k]):
            e = kk * (3 * kk - 1) // 2
            if e <= prec:
                s[e] += (-1) ** (abs(kk) % 2)
                done = False
        if done and k > 0:
            break
        k += 1
    return s


def power(a, n, prec):
    r = [1] + [0] * prec
    for _ in range(n):
        r = mul(r, a, prec)
    return r


def sigma(n, k):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


# ---- phi_{10,1} and its plus form -------------------------------------------------------------
P = power(euler(PREC), 18, PREC)
coef = defaultdict(int)  # (n, r) -> coefficient of q^n zeta^r, unnormalised
amax = int((8 * PREC) ** 0.5) + 3
for a in range(-amax, amax + 1, 2):
    if a % 2 == 0:
        continue
    for b in range(-amax, amax + 1, 2):
        if b % 2 == 0:
            continue
        e8 = 6 + a * a + b * b
        n0 = e8 // 8
        if n0 > PREC:
            continue
        sign = (-1) ** (((a - 1) // 2 + (b - 1) // 2) % 2)
        r = (a + b) // 2
        for k in range(0, PREC - n0 + 1):
            if P[k]:
                coef[(n0 + k, r)] += sign * P[k]
scale = coef[(1, 1)]
c = {}
for (n, r), v in coef.items():
    N = 4 * n - r * r
    if N <= 0 or abs(r) > 1:
        continue
    assert v % scale == 0
    c[N] = v // scale
assert c[3] == 1 and c[4] == -2 and c[7] == -16 and c[8] == 36
assert c[12] == -272 and c[27] == -4284
for N in range(1, 4 * PREC - 2):
    if N % 4 in (1, 2):
        assert c.get(N, 0) == 0

# ---- Delta E_6 -------------------------------------------------------------------------------
DELTA = [0] + power(euler(NTAU), 24, NTAU - 1)
E6 = [1] + [-504 * sigma(n, 5) for n in range(1, NTAU + 1)]
tau18 = mul(DELTA, E6, NTAU)
assert tau18[1] == 1 and tau18[2] == -528 and tau18[3] == -4284


def chi4(d):
    return {1: 1, 3: -1}.get(d % 4, 0)


# the lift: sum_{de = n} chi_{-4}(d) d^8 c(4 e^2) = c(4) tau_18(n)
nmax = int(((4 * PREC - 2) / 4) ** 0.5)
for n in range(1, nmax + 1):
    s = sum(chi4(d) * d ** 8 * c[4 * (n // d) ** 2] for d in range(1, n + 1) if n % d == 0)
    assert s == c[4] * tau18[n], (n, s, tau18[n])
print(f"lift identity  sum chi(d) d^8 c(4e^2) = -2 tau_18(n):  n = 1..{nmax}  ok")

# Kohnen's eigenvalue ev(p) = c(3p^2) + (-3/p) p^8 = tau_18(p)


def kron(D, n):
    """Kronecker symbol (D/n) for a discriminant D and n >= 1."""
    res = 1
    while n % 2 == 0:
        n //= 2
        if D % 2 == 0:
            return 0
        res *= 1 if D % 8 in (1, 7) else -1
    # Jacobi symbol (D/n), n odd
    a, m = D % n, n
    t = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if m % 8 in (3, 5):
                t = -t
        a, m = m, a
        if a % 4 == 3 and m % 4 == 3:
            t = -t
        a %= m
    return res * (t if m == 1 else 0)


for p in [2, 3, 5, 7]:
    if 3 * p * p in c:
        assert c[3 * p * p] + kron(-3, p) * p ** 8 == tau18[p], p
print("ev(p) = c(3p^2) + (-3/p) p^8 = tau_18(p):  p = 2, 3, 5, 7  ok")

# ---- Kohnen-Zagier, Petersson-free ------------------------------------------------------------
k, lam = 18, 9


def Lambda(D, s, t):
    """Lambda(s) of f x chi_D with the Mellin integral split at t."""
    A = abs(D)
    tot = mp.mpf(0)
    for n in range(1, NTAU + 1):
        b = kron(D, n) * tau18[n]
        if b == 0:
            continue
        x = 2 * mp.pi * n / A
        tot += b * ((1 / x) ** s * mp.gammainc(s, x * t) + (1 / x) ** (k - s) *
                    mp.gammainc(k - s, x / t))
    return tot


def Lcentral(D):
    A = abs(D)
    lam_val = Lambda(D, lam, 1)
    return lam_val / ((A / (2 * mp.pi)) ** lam * mp.gamma(lam)), lam_val


fund = [-3, -4, -7, -8, -11, -15, -19, -20, -23, -24]
rows = {}
for D in fund:
    L, lv = Lcentral(D)
    fe = abs(Lambda(D, lam, mp.mpf(5) / 4) - lv) / abs(lv)
    R = mp.mpf(c[abs(D)]) ** 2 / (mp.mpf(abs(D)) ** (mp.mpf(17) / 2) * L)
    rows[D] = (L, fe, R)
R4 = rows[-4][2]
print("\n   D   c(|D|)   L(f,D,9)                     FE check (t = 1 vs 1.25)   R_D / R_-4")
for D in fund:
    L, fe, R = rows[D]
    print(f"{D:5d} {c[abs(D)]:8d}   {mp.nstr(L, 22):28s} {mp.nstr(fe, 3):26s} "
          f"{mp.nstr(R / R4, 18)}")
print("\nR_-4 =", mp.nstr(R4, 20), " ( = (8!/pi^9) <h,h>/<f,f> by Kohnen-Zagier [memory] )")
spread = max(abs(rows[D][2] / R4 - 1) for D in fund)
print("max |R_D / R_-4 - 1| over the", len(fund), "discriminants:", mp.nstr(spread, 3))
