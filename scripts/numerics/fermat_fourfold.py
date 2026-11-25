"""S42 stage 8: the Fermat quartic fourfold Y : x0^4 + ... + x5^4 = 0 in P^5, explained.

Built on part E of s42_evidence.py (imported): the 960 planes {x_a = z1 x_b, x_c = z2 x_d, x_e = z3 x_f}
(a matching of {0..5} into three pairs, z_i^4 = -1), encoded over F_17, and common_dim(P, R), the dimension
of the intersection of the two planes as linear 3-spaces (3: equal, 2: a line, 1: a point, 0: disjoint).

A (stage 8(a)). The intersection numbers, a second way.
   1. Chern classes: for a plane P in a smooth hypersurface Y_d of degree d in P^5,
      c(N_{P/Y}) = (1 + h)^3 / (1 + d h), so P.P = c_2 = d^2 - 3d + 3;  for planes meeting along a line l,
      the excess bundle T_Y|_l / T_{P^3}|_l gives P.P' = (6 - d) - 4 = 2 - d.
      d = 4: 7 and -2. d = 3: 3 and -1, the values for cubic fourfolds.
   2. From the planes alone: the linear section Y n {x_a = z1 x_b, x_c = z2 x_d} is the union of the 4 planes
      with x_e = z x_f, so H^2 = P_1 + P_2 + P_3 + P_4 (720 such groups). Imposing H^2 . P = deg P = 1 for every
      plane P and every group gives three linear equations in the unknown values v_k of an intersection of
      common dimension k; with v_0 = 0 (disjoint planes) the only solution is v = (0, 1, -2, 7).
      Also: H^2 . H^2 = 4 = deg Y, and the sum of all 960 planes is 240 H^2.
B (stage 8(b)). The Galois character (142, 0, 42, 0), a second way.
   The characters of mu_4^6 / mu_4 for Y are a in {1,2,3}^6 with sum = 0 mod 4 (183 of them): levels 2, 3, 4
   occur 21, 141, 21 times. Level 3 is type (2,2). Weil: for p = 1 mod 4,
     #Y(F_p) = 1 + p + p^2 + p^3 + p^4 + sum_a j(a),  j(a) = g(chi^a1) ... g(chi^a6) / p,
   computed exactly from Jacobi sums (all 183 terms, all p = 1 mod 4 below 200, against the point count).
   For the 141 characters of level 3:  j(a) = p^2 (2/p)^{n_1(a)},  n_1(a) = the number of entries equal to 1.
   So Frobenius at p = 5 mod 8 (which acts on Q(zeta_8) as zeta_8 -> zeta_8^5, fixing i) acts on the class of
   a by (-1)^{n_1(a)}: it is defined over Q(i) iff n_1(a) is even (91 = 1 + 90 characters: shapes (2^6) and
   (1^2 3^2 2^2)), and over Q(zeta_8) otherwise (50 = 30 + 20: shapes (1 3 2^4) and (1^3 3^3)).
   For p = 3 mod 4, x^4 and x^2 take the same values: Y(F_p) is a non-split quadric, #Y = 1 + p + p^3 + p^4, and
   the one Frobenius-fixed character (2,2,2,2,2,2) has eigenvalue -p^2 (all others are swapped in pairs a, -a).
   Hence, with the class h^2,
     t(k) = 1 + chi_-4(k) + [k = 1 mod 4] sum over the other 140 of chi_8(k)^{n_1(a)} = (142, 0, 42, 0),
   which is the character computed geometrically from the planes in s42_evidence.py, part E.
"""
import contextlib
import io
import os
import runpy
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
with contextlib.redirect_stdout(io.StringIO()):
    E = runpy.run_path(os.path.join(HERE, "s42_evidence.py"))   # part E, with its own assertions
planes, keys, common_dim, GEO_TRACE = E["planes"], E["keys"], E["common_dim"], E["trace"]
count_points = E["count_points"]
assert len(planes) == 960 and GEO_TRACE == {1: 142, 3: 0, 5: 42, 7: 0}

# ---------------------------------------------------------------- A1. Chern classes
def chern_planes(d):                                  # (1 + h)^3 / (1 + d h) to order h^2, on a plane
    num = [1, 3, 3]                                   # (1 + h)^3 truncated
    inv = [1, -d, d * d]                              # 1 / (1 + d h)
    c = [sum(num[i] * inv[k - i] for i in range(k + 1)) for k in range(3)]
    self_int = c[2]                                   # c_2(N_{P/Y})
    line_int = (6 - d) - 4                            # c_1(T_Y|l) - c_1(T_{P^3}|l)
    return self_int, line_int
assert chern_planes(4) == (7, -2) and chern_planes(3) == (3, -1)
assert all(chern_planes(d)[0] == d * d - 3 * d + 3 for d in range(1, 10))

# ---------------------------------------------------------------- A2. from the planes alone
group_of = {}
for idx, (mi, z) in enumerate(keys):
    for free in range(3):
        group_of.setdefault((mi, free, tuple(z[k] for k in range(3) if k != free)), []).append(idx)
groups = list(group_of.values())
assert len(groups) == 720 and all(len(g) == 4 for g in groups)
assert all(common_dim(planes[a], planes[b]) == 2 for g in groups for a in g for b in g if a != b)
patterns = Counter()
for g in groups:
    for P in range(960):
        patterns[tuple(sorted(common_dim(planes[P], planes[q]) for q in g))] += 1
assert set(patterns) == {(0, 0, 0, 1), (1, 1, 1, 2), (2, 2, 2, 3)}
# equations sum v_k = 1 over each pattern; with v_0 = 0:
v = {0: Fraction(0)}
v[1] = 1 - 3 * v[0]                                   # (0, 0, 0, 1)
v[2] = 1 - 3 * v[1]                                   # (1, 1, 1, 2)
v[3] = 1 - 3 * v[2]                                   # (2, 2, 2, 3)
assert v == {0: 0, 1: 1, 2: -2, 3: 7}
assert all(sum(v[k] for k in pat) == 1 for pat in patterns)
assert 4 * v[3] + 12 * v[2] == 4                      # (P1 + ... + P4)^2 = H^2 . H^2 = deg Y
# for each choice of the free pair the 240 groups partition the 960 planes: sum of all planes = 240 H^2
for free in range(3):
    part = [g for key, g in group_of.items() if key[1] == free]
    assert len(part) == 240 and sorted(P for g in part for P in g) == list(range(960))
print("A. P.P = c_2((1+h)^3/(1+dh)) = d^2 - 3d + 3 = 7, P.P' = (6 - d) - 4 = -2 (d = 4; cubic: 3, -1); "
      "and from H^2 = sum of 4 planes (720 groups), H^2.P = 1 forces (v_0, v_1, v_2, v_3) = (0, 1, -2, 7); "
      "sum of all planes = 240 H^2")

# ---------------------------------------------------------------- B. characters and Jacobi sums
def is_prime(n): return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))
IPOW = [(1, 0), (0, 1), (-1, 0), (0, -1)]
def gmul(u, w): return (u[0] * w[0] - u[1] * w[1], u[0] * w[1] + u[1] * w[0])
def primitive_root(p):
    fac = [q for q in range(2, p) if (p - 1) % q == 0 and is_prime(q)]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fac))
CH6 = [a for a in product((1, 2, 3), repeat=6) if sum(a) % 4 == 0]
def level(a): return sum(a) // 4
assert Counter(level(a) for a in CH6) == {2: 21, 3: 141, 4: 21}
LEVEL3 = [a for a in CH6 if level(a) == 3]
def shape(a): return tuple(sorted(a))
SHAPES = Counter(shape(a) for a in LEVEL3)
assert SHAPES == {(2, 2, 2, 2, 2, 2): 1, (1, 2, 2, 2, 2, 3): 30, (1, 1, 2, 2, 3, 3): 90, (1, 1, 1, 3, 3, 3): 20}
def weil_terms(p):                                    # {a: j(a)} for p = 1 mod 4, exact in Z[i]
    g = primitive_root(p); ind = [0] * p; x = 1
    for k in range(p - 1):
        ind[x] = k; x = x * g % p
    J = {}
    for r in (1, 2, 3):
        for s in (1, 2, 3):
            c = [0, 0, 0, 0]
            for t in range(2, p):
                c[(r * ind[t] + s * ind[(1 - t) % p]) % 4] += 1
            J[r, s] = (c[0] - c[2], c[1] - c[3])
    def j_of(a):
        coef, cur = (1, 0), None
        for r in a:                                   # g(r) g(s) = J(r, s) g(r + s), or chi^r(-1) p
            if cur is None:
                cur = r; continue
            if (cur + r) % 4:
                coef = gmul(coef, J[cur, r]); cur = (cur + r) % 4
            else:
                coef = gmul(gmul(coef, IPOW[(cur * ind[p - 1]) % 4]), (p, 0)); cur = None
        assert cur is None and coef[0] % p == 0 and coef[1] % p == 0
        return (coef[0] // p, coef[1] // p)
    return {a: j_of(a) for a in CH6}
def legendre2(p): return 1 if p % 8 in (1, 7) else -1
checked = 0
for p in [q for q in range(5, 200) if is_prime(q) and q % 4 == 1]:
    js = weil_terms(p)
    total = sum(v[0] for v in js.values())
    assert all(v[1] == 0 for v in [js[a] for a in LEVEL3])
    assert count_points(p) == 1 + p + p ** 2 + p ** 3 + p ** 4 + total, p     # Weil, all 183 terms
    sumim = sum(v[1] for v in js.values())
    assert sumim == 0
    for a in LEVEL3:
        assert js[a] == (p * p * legendre2(p) ** a.count(1), 0), (p, a)
    checked += 1
for p in [q for q in range(3, 200) if is_prime(q) and q % 4 == 3]:
    assert count_points(p) == 1 + p + p ** 3 + p ** 4, p                    # the non-split quadric
def chi_m4(k): return {1: 1, 3: -1, 5: 1, 7: -1}[k]
def chi_8(k): return {1: 1, 3: -1, 5: -1, 7: 1}[k]
others = [a for a in LEVEL3 if a != (2,) * 6]
t = {k: 1 + chi_m4(k) + (sum(chi_8(k) ** a.count(1) for a in others) if k % 4 == 1 else 0)
     for k in (1, 3, 5, 7)}
assert t == GEO_TRACE == {1: 142, 3: 0, 5: 42, 7: 0}
over_Qi = 1 + sum(1 for a in LEVEL3 if a.count(1) % 2 == 0)
assert over_Qi == 92 and (t[1] + t[5]) // 2 == 92 and sum(t.values()) // 4 == 46
print(f"B. 183 characters (levels 2, 3, 4: 21, 141, 21); #Y(F_p) = 1 + p + ... + p^4 + sum j(a) exactly "
      f"({checked} primes p = 1 mod 4 < 200); level 3: j(a) = p^2 (2/p)^(number of 1s)")
print("   shapes (2^6) 1, (1 2^4 3) 30, (1^2 2^2 3^2) 90, (1^3 3^3) 20: classes over Q(i) for an even number "
      "of 1s (1 + 90 = 91), over Q(zeta_8) otherwise (30 + 20 = 50)")
print("   t(k) = 1 + chi_-4(k) + [k = 1 mod 4] sum chi_8(k)^(n_1) = (142, 0, 42, 0) = the plane-lattice "
      "character; 46 / 92 / 142 classes over Q / Q(i) / Q(zeta_8)")
print("all stage 8(a)(b) assertions passed")
