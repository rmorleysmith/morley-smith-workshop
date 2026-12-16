"""Ramanujan's Delta: its period polynomials from PARI's level-1 modular symbols, read as ratios of the completed
L-values Lambda(Delta, s) = (2 pi)^(-s) Gamma(s) L(Delta, s) (docs/VOLUMES-PACKAGE.md, section 7).

r_n = int_0^{i oo} Delta(z) z^n dz is i^(n+1) Lambda(Delta, n + 1) up to one constant per parity of n, and the
coefficient of x^(10 - n) in the period polynomial is binom(10, n) (-1)^n r_n. Exact rational arithmetic throughout.
Checks: the odd values against the corpus's Lean relations 691 Lambda(1) = 1620 Lambda(3) and 14 Lambda(5) = 9 Lambda(3)
(ShimuraKohnen/DeltaCriticalValuesPos), the symmetry Lambda(s) = Lambda(12 - s), and the even values
Lambda(2) : Lambda(4) : Lambda(6) = 48 : 25 : 20.

Run: ~/Math/.venv/bin/python -I delta_period_check.py
"""
from fractions import Fraction as Fr
from math import comb
import cypari2

pari = cypari2.Pari()
pari.allocatemem(256 * 10**6)

def period_poly(sign):
    P = pari('my(M = msinit(1, 12, %d), S = mscuspidal(M)); mseval(M, S[1][,1], [oo, 0])' % sign)
    return [Fr(int(pari.polcoef(P, j).numerator()), int(pari.polcoef(P, j).denominator())) for j in range(11)]

def lam(coeffs, n):                       # Lambda(Delta, n + 1) up to one constant per parity of n
    e = (-1) ** (n // 2) if n % 2 == 0 else (-1) ** ((n + 1) // 2)
    return coeffs[10 - n] * (-1) ** n / (comb(10, n) * e)

plus, minus = period_poly(1), period_poly(-1)
assert plus == [Fr(c) for c in [-36, 0, 691, 0, -2073, 0, 2073, 0, -691, 0, 36]], plus
assert minus == [Fr(c) for c in [0, 4, 0, -25, 0, 42, 0, -25, 0, 4, 0]], minus
L = {n + 1: lam(plus if n % 2 == 0 else minus, n) for n in range(11)}
assert 691 * L[1] == 1620 * L[3] and 14 * L[5] == 9 * L[3]          # the corpus's Lean relations
assert all(L[s] == L[12 - s] for s in range(1, 12))                 # the functional equation
assert L[2] / 48 == L[4] / 25 == L[6] / 20                       # the even values
assert all(v > 0 for v in L.values())                               # positivity, as proved in Lean
print("even sign:", "36x^10 - 691x^8 + 2073x^6 - 2073x^4 + 691x^2 - 36  (2073 = 3*691)")
print("odd sign: ", "4x^9 - 25x^7 + 42x^5 - 25x^3 + 4x")
print("Lambda(1) : Lambda(3) : Lambda(5) =", " : ".join(str(L[s] / L[3]) for s in (1, 3, 5)))
print("Lambda(2) : Lambda(4) : Lambda(6) = 48 : 25 : 20")
print("ALL DELTA PERIOD CHECKS PASSED")
