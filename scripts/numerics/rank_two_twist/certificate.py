"""Exact rational certificate for sum_m a_m K(m x) > 0, x = 2 pi / sqrt(10051) (RankTwoTwist/Analytic.lean).

The Lean file checks the same inequality in exact arithmetic; this script recomputes it with
Fractions and prints the constants. Floats are used only to choose the tangent points k_m.

  ell = l^2 * sum_{j<8} chordLowK(u, u', q, q', j)        <= K(x)       (dyadic chords on [1, 256])
  U_m = tanU(k_m, l', u', q', m)                          >= K(m x)     (tangent of log at 2^k)
  tail = 2 C' u'^3 q'^(M+1) / ((M + 1)(1 - q'))           >= sum_{m>M} |a_m| K(m x)  (|a_m| <= m^2)
  check: tail - sum_{2<=m<=M} min(a_m, 0) U_m < ell.
Run: ~/Math/.venv/bin/python -I certificate.py
"""
from fractions import Fraction as Fr
import math
import subprocess
import sys
import os

M, J = 100, 8
here = os.path.dirname(os.path.abspath(__file__))
# a_m from the generator (pure Python point counts)
src = subprocess.run([sys.executable, "-I", os.path.join(here, "gen_coeffs.py")], capture_output=True,
                     text=True).stdout
v = eval(src.split("v =", 1)[1].split("\n", 1)[0])
assert len(v) == M + 1

# enclosures (all exact rationals); the Lean file proves each from Mathlib's pi and log 2 bounds
s_lo, s_hi = Fr(1002546757, 10 ** 7), Fr(1002546758, 10 ** 7)   # sqrt(10051)
assert s_lo ** 2 < 10051 < s_hi ** 2
pi_lo, pi_hi = Fr(3141592, 10 ** 6), Fr(3141593, 10 ** 6)        # Real.pi_gt_d6, pi_lt_d6
x_lo, x_hi = Fr(62672228, 10 ** 9), Fr(62672250, 10 ** 9)
assert x_lo < 2 * pi_lo / s_hi and 2 * pi_hi / s_lo < x_hi
u_lo, u_hi = Fr(15956025, 10 ** 6), Fr(15956031, 10 ** 6)
assert u_lo < 1 / x_hi and 1 / x_lo < u_hi
l_lo, l_hi = Fr(6931471803, 10 ** 10), Fr(6931471808, 10 ** 10)  # Real.log_two_gt_d9, lt_d9


def exp_taylor(t, n):
    return sum(t ** i / math.factorial(i) for i in range(n))


def exp_err(t, n):  # Real.exp_bound: |exp t - sum_{i<n} t^i/i!| <= |t|^n (n+1)/(n! n)
    return abs(t) ** n * Fr(n + 1, math.factorial(n) * n)


n = 6
E_lo_true = exp_taylor(-x_hi, n) - exp_err(-x_hi, n)
E_hi_true = exp_taylor(-x_lo, n) + exp_err(-x_lo, n)
q_lo, q_hi = Fr(9392512, 10 ** 7), Fr(9392514, 10 ** 7)
assert q_lo <= E_lo_true and E_hi_true <= q_hi, (float(E_lo_true), float(E_hi_true))


def chordA(j, u):
    return j ** 2 * u + 2 * j * u ** 2 / 2 ** j + 2 * u ** 3 / Fr(4) ** j


def chordB(j, u):
    return (j + 1) ** 2 * u + 2 * (j + 1) * u ** 2 / 2 ** j + 2 * u ** 3 / Fr(4) ** j


def chordLowK(u, u2, q, q2, j):
    return q ** (2 ** j) * chordA(j, u) - q2 ** (2 ** (j + 1)) * chordB(j, u2)


def tanA(k, l2):
    return k * l2 - 1 + Fr(1, 2 ** k)


def tanU(k, l2, u2, q2, m):
    A, w = tanA(k, l2), u2 / m
    return q2 ** m * (A ** 2 * w + 2 * A * w ** 2 / 2 ** k + 2 * w ** 3 / Fr(4) ** k)


def tanU_float(k, m):
    x = 2 * math.pi / math.sqrt(10051)
    A, w = k * math.log(2) - 1 + 2.0 ** -k, 1 / (m * x)
    return math.exp(-m * x) * (A * A * w + 2 * A * w * w / 2 ** k + 2 * w ** 3 / 4 ** k)


ks = [0] * (M + 1)
for m in range(2, M + 1):
    if v[m] < 0:
        ks[m] = min(range(12), key=lambda k: tanU_float(k, m))
S = sum(chordLowK(u_lo, u_hi, q_lo, q_hi, j) for j in range(J))
assert S >= 0
ell = l_lo ** 2 * S
neg = sum(min(v[m], 0) * tanU(ks[m], l_hi, u_hi, q_hi, m) for m in range(2, M + 1))
tail = 2 * 1 * u_hi ** 3 * q_hi ** (M + 1) / ((M + 1) * (1 - q_hi))
print("ell =", float(ell), " negative bound =", float(-neg), " tail =", float(tail))
print("margin ell - (tail - neg) =", float(ell - (tail - neg)))
assert tail - neg < ell
print("ks =", ks)
print("constants: s", s_lo, s_hi, " x", x_lo, x_hi, " u", u_lo, u_hi, " q", q_lo, q_hi)
