"""Brandt traces and Ramanujan's tau from one vector of class numbers (STRUCTURES 1.308; numerical cross-check).

For a prime m and t^2 < 4m, the Hurwitz class numbers H(4m - t^2) are read three ways:

  (a) weight 2, level 1 (Kronecker-Hurwitz):   sum_t H(4m - t^2)           = 2 sigma(m) - lambda(m);
  (b) weight 12, level 1 (Eichler-Selberg):    sum_t P_12(t, m) H(4m - t^2) = -2 tau(m) - lambda_11(m);
  (c) weight 2, level p, definite quaternions (Eichler):  tr B(m) = sum_t H_p(4m - t^2),
      where H_p(0) = (p - 1)/24 and, for D > 0, H_p(D) = (1/2) sum_f h'(-D/f^2) c_p(-D/f^2), with
      h' = 2h/w and c_p = 1 - (d_K/p) if p does not divide the conductor of -D/f^2, and 0 if it does.

(c) is checked for every m <= MMAX prime to p (not only primes), and also as
      tr B(m) = sigma_1(m) + tr T_m | S_2(Gamma_0(p))     (Eichler's correspondence; PARI's mfheckemat).
B(m) is built from the quaternion lattices of scripts/numerics/bocherer389/qalg.py:
      tr B(m) = sum_i #{x in O_i : nrd x = m} / |O_i^x|.

(d) Weight k = 4, 6, 8, 12 (Eichler; Hijikata; Pizer): the weight-k Brandt trace, with x acting on Sym^{k-2} of the
    trace-zero part (character P_k(trd x, nrd x)), computed three ways:
      sum_i sum_{x in O_i, nrd x = m} P_k(trd x, m) / |O_i^x|   (lattice vectors)
      = sum_t P_k(t, m) H_p(4m - t^2)                           (class numbers: the same H_p as weight 2)
      = tr T_m | S_k^new(Gamma_0(p))                            (Jacquet-Langlands; PARI's mftraceform).
(e) Weight 12: tr T_m | S_12(Gamma_0(p)) = sum_t P_12(t, m) H_p(4m - t^2) + 2 tau(m). The old part of S_12(Gamma_0(p))
    is Delta(z), Delta(pz), so tau(m) is the difference between the class-number sums with H and with H_p:
      -2 tau(m) = sum_t P_12(t, m) H(4m - t^2) + lambda_11(m)   (level one, (b)).
Every assertion is exact (Fractions and integers). Run with ~/Math/.venv/bin/python -I under a 4G cap.
The last line printed is "ALL BRANDT TRACE CHECKS PASSED".
"""
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'bocherer389'))
import qalg  # noqa: E402
from qalg import pari  # noqa: E402

MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 100
LEVELS = [11, 17, 19, 37, 43, 53, 61, 67, 73, 89, 109, 113, 389]
NCHECK = 0


def check(cond, msg):
    global NCHECK
    NCHECK += 1
    if not cond:
        raise AssertionError(msg)


def H(n):
    """Hurwitz class number, H(0) = -1/12."""
    v = pari.qfbhclassno(n)
    return Fr(int(pari.numerator(v)), int(pari.denominator(v)))


def hprime(d):
    """h'(d) = 2 h(d)/w(d) for a negative discriminant d."""
    w = 6 if d == -3 else 4 if d == -4 else 2
    return Fr(2 * int(pari.qfbclassno(d)), w)


def fund_and_conductor(d):
    dk = int(pari.coredisc(d))
    g = int(pari.sqrtint(d // dk))
    return dk, g


def Hp(D, p):
    if D == 0:
        return Fr(p - 1, 24)
    s = Fr(0)
    f = 1
    while f * f <= D:
        if D % (f * f) == 0 and (-D // (f * f)) % 4 in (0, 1):
            d = -D // (f * f)
            dk, g = fund_and_conductor(d)
            c = 0 if g % p == 0 else 1 - int(pari.kronecker(dk, p))
            s += hprime(d) * c
        f += 1
    return s / 2


def sigma(m, k=1, p=None):
    return sum(d ** k for d in range(1, m + 1) if m % d == 0 and (p is None or d % p))


def lam(m, k=1):
    return sum(min(d, m // d) ** k for d in range(1, m + 1) if m % d == 0)


def P(k, t, m):
    """(rho^(k-1) - rhobar^(k-1))/(rho - rhobar), rho + rhobar = t, rho rhobar = m."""
    a, b = 0, 1          # P_1 = 0, P_2 = 1
    for _ in range(k - 2):
        a, b = b, t * b - m * a
    return b


def trace_terms(m):
    ts = [t for t in range(-2 * int(m ** 0.5) - 2, 2 * int(m ** 0.5) + 3) if t * t <= 4 * m]
    return ts


# (a), (b): level one, every m (H(0) = -1/12 when m is a square)
for m in range(1, 60):
    ts = trace_terms(m)
    check(sum(H(4 * m - t * t) for t in ts) == 2 * sigma(m) - lam(m), f"Kronecker-Hurwitz at {m}")
    tau = int(pari.ramanujantau(m))
    check(sum(P(12, t, m) * H(4 * m - t * t) for t in ts) == -2 * tau - lam(m, 11),
          f"Eichler-Selberg for tau at {m}")
print(f"level 1: Kronecker-Hurwitz and Eichler-Selberg (tau) agree for m < 60")

WEIGHTS = [4, 6, 8, 12]


def traces_by_norm(L, M):
    """For each class i: {m: [trd x for x in O_i with nrd x = m]}, m <= M, from the right orders' lattices."""
    out = []
    for Or in L.right_orders:
        G = qalg.int_gram(L.B, Or)                     # x^T G x = 2 nrd x in the basis Or
        d = {}
        for c, q in qalg.short_vectors(G, 2 * M):
            x = [sum(c[j] * Or[j][k] for j in range(4)) for k in range(4)]
            t = L.B.trd(x)
            assert Fr(t).denominator == 1 and L.B.nrd(x) * 2 == q
            d.setdefault(q // 2, []).append(int(t))
        out.append(d)
    return out


# (c): level p
for p in LEVELS:
    L = qalg.Level(p)
    TB = traces_by_norm(L, MMAX)
    ks = WEIGHTS
    trf = {k: [int(c) for c in pari.mfcoefs(pari.mftraceform([p, k], 0), MMAX)] for k in ks}
    tr12 = [int(c) for c in pari.mfcoefs(pari.mftraceform([p, 12], 1), MMAX)] if 12 in ks else None
    mf = pari.mfinit([p, 2], 1)
    rows = []
    for m in range(1, MMAX + 1):
        if m % p == 0:
            continue
        trB = sum(Fr(qalg.count_norm(L.gram(i, i), 2 * m), L.units[i]) for i in range(L.h))
        ts = trace_terms(m)
        cls = sum(Hp(4 * m - t * t, p) for t in ts)
        check(trB == cls, f"Eichler trace formula at p={p}, m={m}: {trB} vs {cls}")
        trT = int(pari.trace(pari.mfheckemat(mf, m))) if int(pari.mfdim(mf)) > 0 else 0
        check(trB == sigma(m, 1, p) + trT, f"Eichler correspondence at p={p}, m={m}")
        for k in [2] + ks:
            lat_side = sum(Fr(sum(P(k, t, m) for t in TB[i].get(m, [])), L.units[i]) for i in range(L.h))
            cls_k = sum(P(k, t, m) * Hp(4 * m - t * t, p) for t in ts)
            check(lat_side == cls_k, f"weight-{k} Brandt trace, lattice vs class numbers, p={p}, m={m}")
            if k == 2:
                check(lat_side == trB, f"weight-2 lattice trace = tr B(m), p={p}, m={m}")
            else:
                check(lat_side == trf[k][m], f"Jacquet-Langlands trace S_{k}^new({p}), m={m}")
        if tr12 is not None:
            tau = int(pari.ramanujantau(m))
            check(tr12[m] == sum(P(12, t, m) * Hp(4 * m - t * t, p) for t in ts) + 2 * tau,
                  f"S_12(Gamma_0({p})) = new + 2 copies of Delta, m={m}")
        rows.append((m, trB))
    print(f"p={p}: h={L.h}, mass={L.mass}; weights {[2] + ks}: lattice trace = class-number trace = Hecke trace, "
          f"m <= {MMAX} prime to p" + ("; S_12(p) old part = 2 tau(m)" if tr12 else "")
          + f"; tr B(2..5) = {[int(r[1]) for r in rows if 2 <= r[0] <= 5]}")

print(f"{NCHECK} checks")
print("ALL BRANDT TRACE CHECKS PASSED")
