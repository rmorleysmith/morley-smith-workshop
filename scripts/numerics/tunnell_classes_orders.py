"""Orders of level 32 and 64 in the Hamilton quaternions for Tunnell's classes n = 1, 2 (mod 8).

For K = Q(sqrt(-n)) with 2 ramified, Gross's local order at 2 of conductor 2^c is
O_K + P^(c-1), P the maximal ideal of the Hurwitz order at 2.  Globally this script studies

  R1  = Z[omega]  + 4 O_H   (2 inert:  n = 3 mod 8; the corpus's order, for calibration)
  S   = Z[i]      + 4 O_H   (K_2 = Q_2(i):          n = 1 mod 8, with f32)
  U   = Z[i+j]    + 4 O_H   (K_2 = Q_2(sqrt(-2n')): n = 2n', with f32; contains i+j+2k)
  V5  = Z[i+2j]   + 4 O_H   (K_2 = Q_2(sqrt(-5)):   n = 5 mod 8, sign -1)
  S1  = Z[i]      + 4(1+i)O_H   (level 64; n' = 1 mod 8, with f64 over Q(sqrt(-n')))
  S5  = Z[i+2j]   + 4(1+i)O_H   (level 64; n' = 5 mod 8, with f64 over Q(sqrt(-n')))

and asserts, in exact arithmetic:
  * reduced discriminants, class numbers, unit groups, masses;
  * the type number: whether every right order is conjugate to the first one (isometry of Gross's
    ternary lattices {2x - tr x});
  * the Brandt operators T(m), m in {3, 5, 7, 9, 11, 13, 17}, and the eigenspaces of
    f32 = eta(4z)^2 eta(8z)^2 and f64 = f32 (x) chi_8;
  * the theta identities (to q^40) that express f32, f64 by the theta series of the classes.
It prints reduced Gram matrices of the class lattices (the data used in Lean).

Run:  ~/Math/.venv/bin/python scripts/numerics/tunnell_classes_orders.py
"""
from fractions import Fraction as Fr
from itertools import product

import sympy as sp

from tunnell_classes_lib import (B, OH, OMEGA, QI, QJ, ONE, add, scal, gross_order, order_gen,
                                 reduced_disc, class_set, pure_basis, gross_lattice, tern_gram, tern_counts,
                                 pair_counts, f32_coeffs, f64_coeffs, right_order, gram_ij,
                                 short_vectors)

MS = (3, 5, 7, 9, 11, 13, 17)
P5 = [scal(4, (1, 1, 0, 0)), scal(4, (1, 0, 1, 0)), scal(4, (1, 0, 0, 1)), scal(8, ONE)]  # 4(1+i)O_H


def orders():
    return {
        'R1': gross_order(OMEGA),
        'S': gross_order(QI),
        'U': gross_order(add(QI, QJ)),
        'V5': gross_order(add(QI, scal(2, QJ))),
        'S1': order_gen([QI], P5),
        'S5': order_gen([add(QI, scal(2, QJ))], P5),
    }


EXPECT = {  # name: (reduced disc, class number, sorted unit counts, mass)
    'R1': (32, 2, [2, 6], Fr(2, 3)),
    'S': (32, 4, [4, 4, 4, 4], Fr(1)),
    'U': (32, 2, [2, 2], Fr(1)),
    'V5': (32, 2, [2, 2], Fr(1)),
    'S1': (64, 6, [2, 2, 4, 4, 4, 4], Fr(2)),
    'S5': (64, 4, [2, 2, 2, 2], Fr(2)),
}


def tern_isometric(G1, G2):
    """Are two positive definite integral ternary Gram matrices Z-equivalent?  (brute force)"""
    n = 3
    bound = max(G2[i][i] for i in range(n))
    M = sp.Matrix(G1).inv()
    lims = [int(sp.floor(sp.sqrt(bound*M[i, i]))) for i in range(n)]   # |x_i|^2 <= q(x) (G1^-1)_ii
    vecs = list(product(*[range(-l, l+1) for l in lims]))
    def q(x, y):
        return sum(x[i]*G1[i][j]*y[j] for i in range(3) for j in range(3))
    cands = [[x for x in vecs if q(x, x) == G2[j][j]] for j in range(3)]
    for a in cands[0]:
        for b in cands[1]:
            if q(a, b) != G2[0][1]:
                continue
            for c in cands[2]:
                if q(a, c) == G2[0][2] and q(b, c) == G2[1][2]:
                    return True
    return False


def brandt_ops(reps, us):
    H = len(reps)
    return {m: sp.Matrix(H, H, lambda i, j, P=pair_counts(reps, m): sp.Rational(P[i][j], us[i]))
            for m in MS}


def eigenspace(Ts, coeffs):
    """Common eigenspace of the T(m) with eigenvalues coeffs[m]."""
    H = Ts[MS[0]].shape[0]
    M = sp.Matrix.vstack(*[Ts[m] - coeffs[m]*sp.eye(H) for m in MS])
    return M.nullspace()


def theta_counts(reps, i, j, N):
    """Coefficients r(0..N) of the theta series of I_j^{-1} I_i (normalised norm)."""
    G = gram_ij(B, reps[j], reps[i])
    r = [0]*(N+1)
    for _, qv in short_vectors(G, 2*N):
        r[qv//2] += 1
    return r, G


def analyse(name, O, verbose=True):
    disc = reduced_disc(O)
    reps, us = class_set(O)
    H = len(reps)
    mass = sum(Fr(1, u) for u in us)
    assert (disc, H, sorted(us), mass) == EXPECT[name], (name, disc, H, us, mass)
    ords = [right_order(B, I) for I in reps]
    G0 = [[int(v) for v in r] for r in tern_gram(gross_lattice(ords[0]))]
    types = 1
    for Oi in ords[1:]:
        Gi = [[int(v) for v in r] for r in tern_gram(gross_lattice(Oi))]
        if not tern_isometric(G0, Gi):
            types += 1
    Ts = brandt_ops(reps, us)
    a32, a64 = f32_coeffs(20), f64_coeffs(20)
    V32 = eigenspace(Ts, a32)
    V64 = eigenspace(Ts, a64)
    if verbose:
        print(f"== {name}: basis {[tuple(str(c) for c in x) for x in O]}")
        print(f"   reduced discriminant {disc}, class number {H}, units {us}, mass {mass}, "
              f"{'all right orders conjugate' if types == 1 else 'more than one type'}")
        print(f"   ternary form nrd on {{2x - tr x}}: {G0}")
        for m in MS:
            print(f"   T({m}) = {Ts[m].tolist()}")
        print(f"   f32-eigenspace: dim {len(V32)} {[list(v) for v in V32]}")
        print(f"   f64-eigenspace: dim {len(V64)} {[list(v) for v in V64]}")
    return reps, us, Ts, V32, V64, types


def main():
    Os = orders()
    out = {}
    for name, O in Os.items():
        out[name] = analyse(name, O)
    N = 40
    a32, a64 = f32_coeffs(N), f64_coeffs(N)

    # R1 (calibration): two types, f32 = (theta_R1 - theta_I12)/6, eigenvector (1, -1)
    reps, us, Ts, V32, V64, types = out['R1']
    assert types == 2 and len(V32) == 1 and len(V64) == 0
    r00, _ = theta_counts(reps, 0, 0, N)
    r01, _ = theta_counts(reps, 0, 1, N)
    assert all(r00[m] - r01[m] == 6*a32[m] for m in range(N+1))

    # S: one type, classes form (Z/2)^2, f32 twice
    reps, us, Ts, V32, V64, types = out['S']
    assert types == 1 and len(V32) == 2 and len(V64) == 0
    th = {}
    for j in range(4):
        th[j], G = theta_counts(reps, 0, j, N)
        print(f"   S: Gram of I_{j}^-1 (2 nrd / nrd(I)): {G}, r(1..8) = {th[j][1:9]}")
    # which class is 'ab' (reached by T(5)), which are 'a', 'b' (reached by T(3))
    ab = [j for j in range(1, 4) if Ts[5][0, j] != 0]
    assert len(ab) == 1
    ab = ab[0]
    a, b = [j for j in range(1, 4) if j != ab]
    assert th[a] == th[b]
    assert all(th[0][m] - th[ab][m] == 4*a32[m] for m in range(N+1))
    # the group law on classes: P(m) is a group matrix for (Z/2)^2
    for m in MS:
        T = Ts[m]
        perm = {0: [0, 1, 2, 3]}
        perm[ab] = [ab, None, None, 0]
        for g, img in ((a, {0: a, a: 0, b: ab, ab: b}), (b, {0: b, b: 0, a: ab, ab: a}),
                       (ab, {0: ab, ab: 0, a: b, b: a})):
            assert all(T[i, j] == T[img[i], img[j]] for i in range(4) for j in range(4))
    print(f"   S: classes 0, a = {a}, b = {b}, ab = {ab}: theta_0 - theta_ab = 4 f32, "
          f"theta_a = theta_b (to q^{N}); P(m) is a group matrix of (Z/2)^2")
    # Eisenstein parts: theta_0 + theta_ab + 2 theta_a has eigenvalue sigma(m) at odd m, and
    # theta_0 + theta_ab - 2 theta_a has eigenvalue chi_{-4}(m) sigma(m)
    for m in MS:
        ev = sorted(Ts[m].eigenvals(multiple=True))
        s = sum(d for d in range(1, m+1) if m % d == 0)
        chi = 1 if m % 4 == 1 else -1
        assert sorted([s, chi*s, a32[m], a32[m]]) == ev, (m, ev)

    # U: one type, f32 = (theta_U - theta_J)/2, eigenvector (1, -1)
    reps, us, Ts, V32, V64, types = out['U']
    assert types == 1 and len(V32) == 1 and len(V64) == 0
    assert list(V32[0]) in ([1, -1], [-1, 1])
    r00, G00 = theta_counts(reps, 0, 0, N)
    r01, G01 = theta_counts(reps, 0, 1, N)
    print(f"   U: Gram of U {G00}; Gram of the other class {G01}")
    assert all(r00[m] - r01[m] == 2*a32[m] for m in range(N+1))
    print(f"   U: (theta_U - theta_J)/2 = f32 (to q^{N})")

    # V5: no f32 (sign -1 for n = 5 mod 8)
    assert len(out['V5'][3]) == 0 and len(out['V5'][4]) == 0
    print("   V5: neither f32 nor f64 occurs")

    # level 64: f64 twice in S1 (with f32 twice) and twice in S5 (without f32)
    assert (len(out['S1'][3]), len(out['S1'][4])) == (2, 2)
    assert (len(out['S5'][3]), len(out['S5'][4])) == (0, 2)
    print("   S1: f32 and f64 each with multiplicity 2;  S5: f64 with multiplicity 2, no f32")
    print("all assertions passed")


if __name__ == "__main__":
    main()
