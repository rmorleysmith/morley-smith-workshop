"""Certificates for the explicit height bounds on the twists E^(-7), E^(-8) of 11a1.

Model: y^2 = x^3 - 4D x^2 - 160 D^2 x - 1264 D^3 (tau-track `twistModel D`).
Duplication forms: F(a,b) = a^4 - b4 a^2 b^2 - 2 b6 a b^3 - b8 b^4,
                   G(a,b) = b (4 a^3 + b2 a^2 b + 2 b4 a b^2 + b6 b^3).

Outputs, all by exact integer arithmetic, every claim asserted:
  * cofactors A, B, A', B' in Z[a,b] (degree 3) with A F + B G = eps a^7, A' F + B' G = eps b^7;
  * n and a split point sp with  n F - a^4 - b^4 >= 0 for a <= 0 and for a >= sp b,
    and n G - a^4 - b^4 >= 0 for 0 <= a <= sp b (b > 0), each by a nonnegative-coefficient form;
  * K = sum of |coefficients| of F (which exceeds that of G);
  * the bound Bmax = floor((M^3 K (n eps)^36)^(1/108)) for an integral point R with
    m R = T (m >= 3), where M = |x(2T)|.
Run: ~/Math/.venv/bin/python height_bound_11a1_twists.py
"""
from fractions import Fraction as Fr
from math import gcd
from sympy import symbols, Poly, expand, integer_nthroot, factorint

a, b, s, t = symbols('a b s t')


def forms(D):
    a2, a4, a6 = -4 * D, -160 * D ** 2, -1264 * D ** 3
    b2, b4, b6, b8 = 4 * a2, 2 * a4, 4 * a6, 4 * a2 * a6 - a4 ** 2
    F = a ** 4 - b4 * a ** 2 * b ** 2 - 2 * b6 * a * b ** 3 - b8 * b ** 4
    G = b * (4 * a ** 3 + b2 * a ** 2 * b + 2 * b4 * a * b ** 2 + b6 * b ** 3)
    return expand(F), expand(G)


def mons(d):
    return [a ** (d - i) * b ** i for i in range(d + 1)]


def vec(P, d):
    P = Poly(expand(P), a, b)
    return [int(P.coeff_monomial(m)) for m in mons(d)]


def solve_rat(cols, rhs):
    """Solve the square system sum_j z_j cols[j] = rhs over Q by Gaussian elimination."""
    n = len(rhs)
    M = [[Fr(cols[j][i]) for j in range(n)] + [Fr(rhs[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                M[r] = [v - M[r][c] * w for v, w in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def cofactors(D):
    F, G = forms(D)
    cols = [vec(m * F, 7) for m in mons(3)] + [vec(m * G, 7) for m in mons(3)]
    out = {}
    for name, idx in (('a', 0), ('b', 7)):
        z = solve_rat(cols, [1 if i == idx else 0 for i in range(8)])
        eps = 1
        for v in z:
            eps = eps * v.denominator // gcd(eps, v.denominator)
        out[name] = (eps, [int(v * eps) for v in z])
    eps = out['b'][0]
    assert eps % out['a'][0] == 0
    k = eps // out['a'][0]
    out['a'] = (eps, [k * v for v in out['a'][1]])
    for name, var in (('a', a), ('b', b)):
        c = out[name][1]
        A = sum(ci * m for ci, m in zip(c[:4], mons(3)))
        B = sum(ci * m for ci, m in zip(c[4:], mons(3)))
        assert expand(A * F + B * G - eps * var ** 7) == 0
        out[name] = (eps, A, B)
    return out


def arch(D, n, sp):
    F, G = forms(D)
    p1 = Poly(expand((n * F - a ** 4 - b ** 4).subs(a, -s)), s, b)
    p2 = Poly(expand(sp ** 4 * (n * G - a ** 4 - b ** 4).subs({a: s, b: (s + t) / sp})), s, t)
    p3 = Poly(expand((n * F - a ** 4 - b ** 4).subs(a, s + sp * b)), s, b)
    ok = all(c >= 0 for p in (p1, p2, p3) for c in p.coeffs())
    return ok, p1, p2, p3


if __name__ == "__main__":
    for D, n, sp, M in ((-7, 32, 118, 96), (-8, 36, 134, 49)):
        F, G = forms(D)
        print("=" * 20, "D =", D)
        print("F =", F)
        print("G =", G)
        co = cofactors(D)
        eps = co['a'][0]
        print("eps =", eps, factorint(eps))
        for name in ('a', 'b'):
            print(f"identity eps*{name}^7:  A =", co[name][1], "\n   B =", co[name][2])
        ok, p1, p2, p3 = arch(D, n, sp)
        assert ok
        print("arch n =", n, "split =", sp)
        print("  a = -s:", p1.as_expr())
        print("  a = s, sp*b = s + t (times sp^4):", p2.as_expr())
        print("  a = s + sp*b:", p3.as_expr())
        K = sum(abs(c) for c in Poly(F, a, b).coeffs())
        assert K >= sum(abs(c) for c in Poly(G, a, b).coeffs())
        N = M ** 3 * K * (n * eps) ** 36
        B, _ = integer_nthroot(N, 108)
        assert B ** 108 <= N < (B + 1) ** 108
        print("K =", K, " n*eps =", n * eps, " Bmax =", B)
