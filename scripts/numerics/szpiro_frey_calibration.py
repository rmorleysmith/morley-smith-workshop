"""Frey curves of Reyssat's abc triple 2 + 3^10 * 109 = 23^5 (quality 1.6299...), as a calibration
for tau-track/TauTrack/Szpiro/ (Ratios.lean: Szpiro ratios; FaltingsHeight.lean: heights).

For a + b + c = 0 the Frey curve E_{a,b}: y^2 = x (x - a)(x + b) has Delta = 16 a^2 b^2 c^2 and
conductor rad(abc) up to the prime 2 (Frey 1986; Serre 1987, section 4.1).  We take the six
orderings of (a, b, c) = (2, 3^10 * 109, -23^5) and, for each, PARI's minimal model and conductor
(ellglobalred, Tate's algorithm), the Szpiro ratio sigma = log|Delta_min| / log N and the Faltings
height of the minimal model.  Every assertion is an exact integer statement (apart from the
check of Silverman's height formula to 10^-20); the logarithms and heights are printed only.

Outcome: the six orderings give one (N, |Delta_min|, j); the equation is already minimal,
Delta_min = 16 (abc)^2 = 109833904946803852249841111616, N = 2^5 * 3 * 23 * 109 = 240672, and
5.39 < sigma < 5.40 (exact bracket N^539 < |Delta_min|^100 < N^540); h = 5.828, h / log N = 0.470.
"""
from itertools import permutations
from math import gcd

import cypari2
import mpmath as mp

pari = cypari2.Pari()
pari.set_real_precision(40)
mp.mp.dps = 30

A, B, C = 2, 3 ** 10 * 109, 23 ** 5
assert A + B == C and B == 6436341 and C == 6436343
assert gcd(A, B) == 1


def radical(n):
    n = abs(n)
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1
    return r * (n if n > 1 else 1)


rad = radical(A * B * C)
assert rad == 2 * 3 * 23 * 109 == 15042
# quality log c / log rad(abc) > 1.6299: c^10000 > rad^16299 and c^10000 < rad^16300
assert C ** 10000 > rad ** 16299 and C ** 10000 < rad ** 16300
print("abc triple 2 + 3^10*109 = 23^5, rad(abc) =", rad,
      " quality =", mp.nstr(mp.log(C) / mp.log(rad), 12))

TWO_PI = 2 * mp.pi


def delta(tau):
    q = mp.exp(2j * mp.pi * tau)
    p, qn = mp.mpc(1), mp.mpc(1)
    while True:
        qn *= q
        if abs(qn) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return q * p
        p *= (1 - qn) ** 24


rows = []
seen = set()
for (a, b, c) in permutations((A, B, -C)):
    assert a + b + c == 0
    ainv = [0, b - a, 0, -a * b, 0]                 # y^2 = x(x - a)(x + b)
    E = pari.ellinit(ainv)
    disc = int(E.disc())
    assert disc == 16 * a ** 2 * b ** 2 * c ** 2
    gr = pari.ellglobalred(E)
    N = int(gr[0])
    Em = pari.ellminimalmodel(E)
    dmin = int(Em.disc())
    assert disc % dmin == 0 and (disc // dmin) in (1, 2 ** 12)  # u in {1, 2}: Delta/u^12
    assert dmin % N == 0                             # Ogg: f_p <= v_p(Delta_min)
    # N is rad(abc) times a power of 2 (semistable away from 2)
    odd = N
    while odd % 2 == 0:
        odd //= 2
    assert odd == rad // 2
    for p in (3, 23, 109):
        assert dmin % p == 0 and N % (p * p) != 0      # multiplicative at 3, 23, 109
    assert all(dmin % p == 0 for p in (3, 23, 109))
    j = pari(Em.j())
    key = (N, abs(dmin), str(j))
    om = Em.omega()
    w1 = mp.mpc(str(pari.real(om[0])), str(pari.imag(om[0])))
    w2 = mp.mpc(str(pari.real(om[1])), str(pari.imag(om[1])))
    area = abs(mp.im(mp.conj(w1) * w2))
    h = -mp.log(area) / 2
    tau = w1 / w2 if mp.im(w1 / w2) > 0 else w2 / w1
    arch = -mp.log(mp.im(tau) ** 6 * abs(delta(tau))) / 12
    assert abs(h - (mp.log(abs(dmin)) / 12 + arch - mp.log(TWO_PI))) < mp.mpf(10) ** -20
    sigma = mp.log(abs(dmin)) / mp.log(N)
    rows.append((a, b, c, N, dmin, sigma, h, key))

print(f"{'(a, b, c)':>34s} {'N':>8s} {'Delta_min':>34s} {'sigma':>10s} {'h':>10s}"
      f" {'h/log N':>8s}")
for (a, b, c, N, dmin, sigma, h, key) in rows:
    print(f"{str((a, b, c)):>34s} {N:>8d} {dmin:>34d} {mp.nstr(sigma, 8):>10s}"
          f" {mp.nstr(h, 8):>10s} {mp.nstr(h / mp.log(N), 6):>8s}")

# exact Szpiro-ratio brackets for each ordering: N^p < |Delta_min|^q < N^(p+1) with q = 100
for (a, b, c, N, dmin, sigma, h, key) in rows:
    p = int(mp.floor(100 * sigma))
    assert N ** p < abs(dmin) ** 100 < N ** (p + 1)
    assert N ** 5 < abs(dmin) < N ** 6                 # 5 < sigma < 6 for every ordering
best = max(rows, key=lambda r: r[5])
print("largest Szpiro ratio:", mp.nstr(best[5], 12), "at (a, b, c) =", best[:3],
      " N =", best[3])
print("distinct (N, |Delta_min|, j) over the six orderings:", len({r[7] for r in rows}))
print("2 log|abc| / log N =", mp.nstr(2 * mp.log(A * B * C) / mp.log(best[3]), 10),
      " (|Delta| = 16 (abc)^2: sigma ~ 2 log|abc| / log rad(abc))")
print("all exact checks passed")
