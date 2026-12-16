"""Smith-Minkowski-Siegel mass of the even unimodular lattices of rank 8 and 16 (docs/VOLUMES-PACKAGE.md, V6).

For even unimodular lattices of rank n = 8k the mass is
    sum over classes 1/|Aut L| = |B_{n/2}|/n * prod_{j=1}^{n/2-1} |B_{2j}|/(4j)
(Minkowski-Siegel; the factor 2 of tau(SO) = 2 is already inside this normalisation).
Rank 8: one class, E8, |Aut E8| = |W(E8)| = 696729600.
Rank 16: two classes, E8+E8 and D16+, |Aut| = 2*|W(E8)|^2 and 2^15 * 16!.
Exact rationals only.
"""
from fractions import Fraction as Fr
from math import comb, factorial


def bernoulli(m):
    B = [Fr(1)]
    for n in range(1, m + 1):
        B.append(-sum(comb(n + 1, k) * B[k] for k in range(n)) / (n + 1))
    return B[m]


def mass(n):
    k = n // 2
    m = abs(bernoulli(k)) / n
    for j in range(1, k):
        m *= abs(bernoulli(2 * j)) / (4 * j)
    return m


W_E8 = 696729600
assert W_E8 == 2**14 * 3**5 * 5**2 * 7
m8 = mass(8)
assert m8 == Fr(1, W_E8), m8
aut_E8E8 = 2 * W_E8**2
aut_D16 = 2**15 * factorial(16)
m16 = mass(16)
assert m16 == Fr(1, aut_E8E8) + Fr(1, aut_D16), (m16, Fr(1, aut_E8E8) + Fr(1, aut_D16))
print("rank 8:  mass =", m8, "= 1/|W(E8)|")
print("rank 16: mass =", m16, "= 1/|Aut(E8+E8)| + 1/|Aut(D16+)|")
print("numerator 691 (Ramanujan's prime, from B_12 = -691/2730):", m16.numerator)
print("ALL RANK 8 AND 16 MASS CHECKS PASSED")
