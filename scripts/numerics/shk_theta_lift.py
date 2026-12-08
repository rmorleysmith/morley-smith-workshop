#!/usr/bin/env python3
"""Float calibration of the Shintani-Niwa kernel, tau side (Lane B, round 3, 8 Dec 2026).

Floats are only ever bounded (a residual below a tolerance), never asserted equal.

Forms Q = [a, b, c], Delta = b^2 - 4ac, z = x + iy, Q(z,1) = az^2 + bz + c,
Q_z = (a|z|^2 + bx + c)/y, so |Q(z,1)|^2/y^2 = Q_z^2 + Delta.  For t >= 1 and a weight W(Q)
the kernel component mu in {0, 1} is

  K_mu(tau, z) = sum_{Q in comp mu} W(Q) Q(z,1)^lam y^(-2 lam) e(u Delta/(4t))
                 exp(-pi v (Delta + 2 Q_z^2)/(2t)),           tau = u + iv,  lam = k - 1,

and L = v^(1/2) K.  Two weights:
  * untwisted: t = 1, W = 1 on all forms, mu = b mod 2;
  * twisted by a fundamental D < 0, t = |D|: W = chi_D(Q) (genus character) on the forms with
    D | Delta and D' = Delta/D = 0, 1 (mod 4), mu = D' mod 4.

Checks:
  A. lam odd (k even): the untwisted kernel vanishes (Q -> -Q), |K| / sum|terms| < 1e-13.
  B. lam even, untwisted: L(-1/tau) = sqrt(tau)^(2k-1) e(-1/8)/sqrt2 [[1,1],[1,-1]] L(tau), and
     L_mu(tau+1) = e(mu^2/4) L_mu(tau) (the Weil representation rho of A1 + U; Borcherds Thm 4.1).
  C. lam odd, D = -3, -4: L(-1/tau) = s sqrt(tau)^(2k-1) (1+i)/2 [[1,1],[1,-1]] L(tau) with a
     unit s found once and then bounded; L_mu(tau+1) = e(-mu^2/4) L_mu(tau): the plus-space type
     rho* (the law of (h0, h1) in Siegel/PlusSpaceConverse.lean: hMu0_S, hMu1_S).
  D. Scalar: Theta(tau) = sum_mu L_mu(4 tau) satisfies Theta(g tau) = j(g,tau)^(2k-1) Theta(tau),
     j = theta(g tau)/theta(tau), for g = (1 0; 4 1), (3 2; 4 3), (5 2; 12 5), (1 1; 0 1):
     v^(1/2) Theta has weight k - 1/2 on Gamma0(4), as h does (PlusCuspForm.transform).
  E. The lift Phi(z) = int_{SL2(Z)\\H} sum_mu h_mu(tau) conj(L_mu(tau, z)) v^(k-1/2) dmu,
     D = -3, -4:
     k = 10: Phi/(Delta E6) is constant in z;  k = 16: Phi(h_i)/f_i is constant in z for both
     Hecke eigenforms, and r_1/r_2 = c_1(t)/c_2(t) with t = |D|: the D-twisted kernel realises
     the class t = |D|.

Run: ~/Math/.venv/bin/python scripts/numerics/shk_theta_lift.py
Result (8 Dec 2026): all checks pass (A: |K| <= 6e-16 relative; B, C: residuals <= 4e-14, C with
s = 1; D: <= 2e-13; E: D = -3 realises t = 3, D = -4 realises t = 4).
"""
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb

import numpy as np

rng = np.random.default_rng(20261208)


def ok(flag, msg):
    print(("ok   " if flag else "FAIL ") + msg)
    assert flag, msg


# ---------------------------------------------------------------- exact plus forms (as in
# shk_cohen_kohnen.py)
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
    if D % p == 0:
        return 0
    if p == 2:
        return 1 if D % 8 in (1, 7) else -1
    return 1 if pow(D % p, (p - 1) // 2, p) == 1 else -1


def kron(D, n):
    """(D/n) for n != 0; (D/-1) = sign D."""
    out = -1 if (n < 0 and D < 0) else 1
    for p, e in factor(abs(n)).items():
        out *= kron_prime(D, p) ** e
    return out


@lru_cache(None)
def bernoulli(n):
    if n == 0:
        return Fr(1)
    return -sum(comb(n + 1, j) * bernoulli(j) for j in range(n)) / (n + 1)


def fundamental(N):
    sq = 1
    for p, e in factor(N).items():
        sq *= p ** (e // 2)
    s = N // (sq * sq)
    if (-s) % 4 == 1:
        return -s, sq
    return -4 * s, sq // 2


@lru_cache(None)
def L_neg(D, r):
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
    if N == 0:
        return -bernoulli(2 * r) / (2 * r)
    if N < 0 or N % 4 in (1, 2):
        return Fr(0)
    D, f = fundamental(N)
    tw = sum(mobius(d) * kron(D, d) * d ** (r - 1) * sigma(2 * r - 1, f // d) for d in divisors(f))
    return L_neg(D, r) * tw


def kohnen_T(c, k, p, N):
    v = c(p * p * N) + kron_prime(-N, p) * Fr(p) ** (k - 2) * c(N)
    if N % (p * p) == 0:
        v += Fr(p) ** (2 * k - 3) * c(N // (p * p))
    return v


QM = 140


def eis(k, M):
    cst = {4: 240, 6: -504}[k]
    return [Fr(1)] + [Fr(cst * sigma(k - 1, n)) for n in range(1, M)]


def mul(a, b, M):
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(M)]


E4, E6 = eis(4, QM), eis(6, QM)
E44 = mul(E4, E4, QM)
DELTA = [(x - y) / 1728 for x, y in zip(mul(E44, E4, QM), mul(E6, E6, QM))]


def eis_jacobi(k):
    z = cohen(k - 1, 0)
    return lambda N: cohen(k - 1, N) / z if N >= 0 else Fr(0)


e41, e61 = eis_jacobi(4), eis_jacobi(6)


def times(a, h):
    memo = {}

    def g(N):
        if N not in memo:
            memo[N] = sum(a[m] * h(N - 4 * m) for m in range(N // 4 + 1))
        return memo[N]
    return g


h10 = (lambda A, B: (lambda N: (A(N) - B(N)) / 144))(times(E6, e41), times(E4, e61))
h12 = (lambda A, B: (lambda N: (A(N) - B(N)) / 144))(times(E44, e41), times(E6, e61))
NH = 120  # plus coefficients used, N <= NH

# ---------------------------------------------------------------- the kernel
LAT_CACHE = {}


def forms(z, R):
    """All Q with Q_z^2 + |Q(z,1)|^2/y^2 <= R: the Siegel majorant at z is a positive definite
    form Q^T M Q, so |Q_j| <= sqrt(R (M^-1)_jj) bounds a box, which is then filtered."""
    key = (z, R)
    if key in LAT_CACHE:
        return LAT_CACHE[key]
    x, y = z.real, z.imag
    l1 = np.array([x * x + y * y, x, 1.0]) / y
    l2 = np.array([z * z, z, 1.0]) / y
    Mm = np.outer(l1, l1) + np.outer(l2.real, l2.real) + np.outer(l2.imag, l2.imag)
    Mi = np.linalg.inv(Mm)
    bd = [int(np.sqrt(R * Mi[j, j])) + 1 for j in range(3)]
    a, b, c = np.meshgrid(*[np.arange(-B, B + 1) for B in bd], indexing="ij")
    Q = np.stack([a.ravel(), b.ravel(), c.ravel()], axis=1).astype(np.int64)
    maj = np.einsum("ij,jk,ik->i", Q.astype(float), Mm, Q.astype(float))
    arr = Q[maj <= R]
    LAT_CACHE[key] = arr
    return arr


def genus_char(D, a, b, c):
    """chi_D(Q) for D in {-3, -4} on forms with D | Delta, Delta/D = 0, 1 mod 4; else 0."""
    Dl = b * b - 4 * a * c
    if Dl % D != 0 or (Dl // D) % 4 not in (0, 1):
        return 0
    for (X, Y) in ((1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2)):
        n = a * X * X + b * X * Y + c * Y * Y
        if n % abs(D) != 0 and (D != -4 or n % 2 != 0):
            return kron(D, n)
    return 0


W_CACHE = {}


def weights(Qs, D, key=None):
    if key is not None and key in W_CACHE:
        return W_CACHE[key]
    out = _weights(Qs, D)
    if key is not None:
        W_CACHE[key] = out
    return out


def _weights(Qs, D):
    a, b, c = Qs[:, 0], Qs[:, 1], Qs[:, 2]
    Dl = b * b - 4 * a * c
    if D == 1:
        return np.ones(len(Qs)), (b % 2), 1
    W = np.array([genus_char(D, *q) for q in Qs.tolist()], dtype=float)
    mu = ((Dl // D) % 4 == 1).astype(int)
    return W, mu, abs(D)


def kernel_L(taus, z, lam, D, R=None, conjpoly=False, terms=False):
    """L_mu(tau, z) = v^(1/2) K_mu, for an array of taus; returns array (len(taus), 2)."""
    x, y = z.real, z.imag
    t = 1 if D == 1 else abs(D)
    vmin = min(tt.imag for tt in taus)
    if R is None:
        R = (2 * t * lam / (np.pi * vmin)) * 4 + 120 * t / (np.pi * vmin)
    Qs = forms(z, R)
    W, mu, t = weights(Qs, D, (z, R, D))
    sel = W != 0
    Qs, W, mu = Qs[sel], W[sel], mu[sel]
    a, b, c = (Qs[:, i].astype(float) for i in range(3))
    Dl = b * b - 4 * a * c
    Qz = (a * (x * x + y * y) + b * x + c) / y
    Qh = a * z * z + b * z + c
    if conjpoly:
        Qh = np.conj(Qh)
    maj = Qz ** 2 + np.abs(Qh) ** 2 / y ** 2
    logpoly = lam * np.log(np.abs(Qh) / y ** 2 + 1e-300)
    ph = np.exp(1j * lam * np.angle(Qh))
    out = np.zeros((len(taus), 2), dtype=complex)
    tot = np.zeros(len(taus))
    for i, tau in enumerate(taus):
        u, v = tau.real, tau.imag
        mag = np.exp(logpoly - np.pi * v * maj / (2 * t))
        term = W * ph * mag * np.exp(2j * np.pi * u * Dl / (4 * t))
        out[i, 0] = np.sqrt(v) * term[mu == 0].sum()
        out[i, 1] = np.sqrt(v) * term[mu == 1].sum()
        tot[i] = np.sqrt(v) * np.abs(term).sum()
    return (out, tot) if terms else out


def rand_tau(n, vlo=0.6, vhi=1.6):
    return [complex(rng.uniform(-0.5, 0.5), rng.uniform(vlo, vhi)) for _ in range(n)]


def rand_z(n):
    return [complex(rng.uniform(-0.5, 0.5), rng.uniform(0.9, 1.5)) for _ in range(n)]


SMAT = np.array([[1, 1], [1, -1]], dtype=complex)

# ---------------------------------------------------------------- A: untwisted, lam odd
for lam in (9, 15):
    worst = 0.0
    for z in rand_z(2):
        L, tot = kernel_L(rand_tau(3), z, lam, 1, terms=True)
        worst = max(worst, float(np.max(np.abs(L).sum(axis=1) / tot)))
    ok(worst < 1e-13, f"A  lam={lam}: untwisted kernel vanishes, |K|/sum|terms| <= {worst:.1e}")

# ---------------------------------------------------------------- B: untwisted, lam even
for lam in (8, 10):
    k = lam + 1
    worst, worstT = 0.0, 0.0
    for z in rand_z(2):
        for conjpoly in (False, True):
            taus = rand_tau(3, 0.8, 1.4)
            L = kernel_L(taus, z, lam, 1, conjpoly=conjpoly)
            LS = kernel_L([-1 / tt for tt in taus], z, lam, 1, conjpoly=conjpoly)
            LT = kernel_L([tt + 1 for tt in taus], z, lam, 1, conjpoly=conjpoly)
            for i, tt in enumerate(taus):
                pred = np.sqrt(tt) ** (2 * k - 1) * np.exp(-2j * np.pi / 8) / np.sqrt(2) \
                    * (SMAT @ L[i])
                worst = max(worst, float(np.abs(LS[i] - pred).max() / np.abs(pred).max()))
                predT = L[i] * np.array([1, 1j])
                worstT = max(worstT, float(np.abs(LT[i] - predT).max() / np.abs(L[i]).max()))
    ok(worst < 1e-9, f"B  lam={lam}: untwisted L(-1/tau) = sqrt(tau)^(2k-1) rho(S) L(tau), "
       f"rel. residual <= {worst:.1e} (both Q(z,1)^lam and its conjugate)")
    ok(worstT < 1e-12, f"B  lam={lam}: L_mu(tau+1) = e(mu^2/4) L_mu(tau), residual <= {worstT:.1e}")

# ---------------------------------------------------------------- C: twisted, lam odd
UNIT = {}
for D in (-3, -4):
    for lam in (9, 15):
        k = lam + 1
        ratios, worstT = [], 0.0
        for z in rand_z(2):
            for conjpoly in (False, True):
                taus = rand_tau(3, 0.8, 1.4)
                L = kernel_L(taus, z, lam, D, conjpoly=conjpoly)
                LS = kernel_L([-1 / tt for tt in taus], z, lam, D, conjpoly=conjpoly)
                LT = kernel_L([tt + 1 for tt in taus], z, lam, D, conjpoly=conjpoly)
                for i, tt in enumerate(taus):
                    pred = np.sqrt(tt) ** (2 * k - 1) * (1 + 1j) / 2 * (SMAT @ L[i])
                    ratios.extend(list(LS[i] / pred))
                    predT = L[i] * np.array([1, -1j])
                    worstT = max(worstT, float(np.abs(LT[i] - predT).max() / np.abs(L[i]).max()))
        ratios = np.array(ratios)
        s = ratios[0]
        spread = float(np.abs(ratios - s).max())
        UNIT[(D, lam)] = s
        ok(spread < 1e-8 and abs(abs(s) - 1) < 1e-8,
           f"C  D={D}, lam={lam}: L(-1/tau) = s sqrt(tau)^(2k-1) rho*(S) L(tau) with "
           f"s = {s.real:+.6f}{s.imag:+.6f}i, spread {spread:.1e}")
        ok(worstT < 1e-12, f"C  D={D}, lam={lam}: L_mu(tau+1) = e(-mu^2/4) L_mu(tau) "
           f"(the plus-space type), residual <= {worstT:.1e}")


# ---------------------------------------------------------------- D: scalar law on Gamma0(4)
def theta(tau):
    n = np.arange(-30, 31)
    return np.exp(2j * np.pi * n * n * tau).sum()


def mob(g, tau):
    (p, q), (r, s) = g
    return (p * tau + q) / (r * tau + s)


GAM = (((1, 0), (4, 1)), ((3, 2), (4, 3)), ((5, 2), (12, 5)), ((1, 1), (0, 1)))
for D, lam in ((-3, 9), (-4, 9), (-4, 11)):
    k = lam + 1
    worst = 0.0
    for z in rand_z(2):
        for g in GAM:
            # base points balancing Im(4 tau) and Im(4 g tau): tau = -s/r + eps + i t, t ~ 1/r
            (p_, q_), (r_, s_) = g
            if r_ == 0:
                taus = [complex(rng.uniform(-0.5, 0.5), rng.uniform(0.25, 0.45)) for _ in range(2)]
            else:
                taus = [complex(-s_ / r_ + rng.uniform(-0.2, 0.2) / r_,
                                (1 + 0.3 * rng.uniform(-1, 1)) / r_) for _ in range(2)]
            A = kernel_L([4 * tt for tt in taus], z, lam, D)
            B = kernel_L([4 * mob(g, tt) for tt in taus], z, lam, D)
            for i, tt in enumerate(taus):
                j = theta(mob(g, tt)) / theta(tt)
                lhs, rhs = B[i].sum(), j ** (2 * k - 1) * A[i].sum()
                worst = max(worst, abs(lhs - rhs) / abs(rhs))
    ok(worst < 1e-7, f"D  D={D}, k={k}: Theta(g tau) = j_theta(g,tau)^(2k-1) Theta(tau) on four "
       f"elements of Gamma0(4), rel. residual <= {worst:.1e}")

# ---------------------------------------------------------------- E: the lift
GL_U = np.polynomial.legendre.leggauss(28)
GL_V = np.polynomial.legendre.leggauss(40)


def fd_nodes(V=11.0):
    """Gauss-Legendre nodes and weights on {|u| <= 1/2, |tau| >= 1, v <= V}, measure du dv/v^2."""
    nodes, wts = [], []
    for xu, wu in zip(*GL_U):
        u = 0.5 * xu
        v0 = np.sqrt(1 - u * u)
        for (lo, hi) in ((v0, 2.2), (2.2, V)):
            for xv, wv in zip(*GL_V):
                v = lo + (hi - lo) * (xv + 1) / 2
                nodes.append(complex(u, v))
                wts.append(0.5 * wu * (hi - lo) / 2 * wv / v ** 2)
    return nodes, np.array(wts)


NODES, WTS = fd_nodes()


def h_components(cfun, taus):
    """(h0, h1)(tau) = sum_{N = -mu^2 (4)} c(N) e(N tau / 4)."""
    Ns = np.arange(1, NH + 1)
    cs = np.array([complex(cfun(int(N))) for N in Ns])
    out = np.zeros((len(taus), 2), dtype=complex)
    for i, tt in enumerate(taus):
        e = cs * np.exp(2j * np.pi * Ns * tt / 4)
        out[i, 0] = e[Ns % 4 == 0].sum()
        out[i, 1] = e[Ns % 4 == 3].sum()
    return out


def lift(hvals, z, lam, D):
    k = lam + 1
    L = kernel_L(NODES, z, lam, D)
    v = np.array([tt.imag for tt in NODES])
    integrand = (hvals * np.conj(L)).sum(axis=1) * v ** (k - 0.5)
    return (integrand * WTS).sum()


def qexp(coeffs, z):
    n = np.arange(len(coeffs))
    return (np.array([float(c) for c in coeffs]) * np.exp(2j * np.pi * n * z)).sum()


ZS = [complex(0.11, 1.07), complex(-0.31, 1.21), complex(0.27, 0.98), complex(0.04, 1.43)]
f18 = mul(DELTA, E6, QM)
for D in (-3, -4):
    hv = h_components(h10, NODES)
    rs = [lift(hv, z, 9, D) / qexp(f18[:60], z) for z in ZS]
    spread = max(abs(r - rs[0]) for r in rs) / abs(rs[0])
    ok(spread < 1e-6, f"E  k=10, D={D}: Phi(h10)/(Delta E6) constant in z (4 points), "
       f"spread {spread:.1e}, value {rs[0]:.6e}")

# k = 16: eigenforms of T(4) on span(E6 phi10, E4 phi12) and T_2 on S_30
k = 16
b1, b2 = times(E6, h10), times(E4, h12)
Ns = (3, 4)
M = np.array([[float(b1(N)) for N in Ns], [float(b2(N)) for N in Ns]])
img = np.array([[float(kohnen_T(b, k, 2, N)) for N in Ns] for b in (b1, b2)])
# img = T M  in the basis rows, so T = img M^{-1}; eigenvectors of T^t act on coefficient rows
Tm = img @ np.linalg.inv(M)
evals, evecs = np.linalg.eig(Tm.T)
g1 = mul(mul(DELTA, E6, QM), mul(E6, E6, QM), QM)
g2 = mul(mul(DELTA, DELTA, QM), E6, QM)
G = np.array([[float(g1[n]) for n in range(1, 60)], [float(g2[n]) for n in range(1, 60)]])
# eigenforms f = x g1 + y g2 with a(1) = 1, T_2 eigenvalue = a(2): solve via T_2 on S_30
A = np.array([[float(g1[1]), float(g2[1])], [float(g1[2]), float(g2[2])]])
T2img = []
for g in (g1, g2):
    vec = [float(g[2 * n] + (Fr(2) ** 29 * g[n // 2] if n % 2 == 0 else 0)) for n in (1, 2)]
    T2img.append(np.linalg.solve(A, vec))
T2 = np.array(T2img).T
ev30, evec30 = np.linalg.eig(T2)
fs = []
for lam_p in evals:
    j = int(np.argmin(np.abs(ev30 - lam_p)))
    ok(abs(ev30[j] - lam_p) / abs(lam_p) < 1e-10, f"E  k=16: T(4) eigenvalue {lam_p:.6e} "
       f"matches T_2 on S_30")
    xy = evec30[:, j]
    f = (xy[0] * np.array([float(c) for c in g1[:60]])
         + xy[1] * np.array([float(c) for c in g2[:60]]))
    fs.append(f / f[1])
for D in (-3, -4):
    t = abs(D)
    rvals, cvals = [], []
    for i in range(2):
        x_, y_ = evecs[:, i]
        hfun = (lambda x_, y_: (lambda N: x_ * float(b1(N)) + y_ * float(b2(N))))(x_, y_)
        hv = h_components(hfun, NODES)
        rs = [lift(hv, z, 15, D) / qexp(fs[i], z) for z in ZS[:3]]
        spread = max(abs(r - rs[0]) for r in rs) / abs(rs[0])
        ok(spread < 1e-6, f"E  k=16, D={D}: Phi(h_{i + 1})/f_{i + 1} constant in z, "
           f"spread {spread:.1e}")
        rvals.append(rs[0])
        cvals.append(hfun(t))
    ratio_r = rvals[0] / rvals[1]
    for tt in (3, 4):
        x0, y0 = evecs[:, 0]
        x1, y1 = evecs[:, 1]
        ct = (x0 * float(b1(tt)) + y0 * float(b2(tt))) / (x1 * float(b1(tt)) + y1 * float(b2(tt)))
        print(f"     D={D}: r1/r2 = {ratio_r:.8e}, c1({tt})/c2({tt}) = {ct:.8e}")
    ct = cvals[0] / cvals[1]
    ok(abs(ratio_r - ct) / abs(ct) < 1e-6, f"E  k=16, D={D}: r1/r2 = c1({t})/c2({t}): the "
       f"D-twisted kernel realises t = {t}")

print("all checks passed")
