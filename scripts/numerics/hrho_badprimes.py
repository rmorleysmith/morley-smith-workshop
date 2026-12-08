"""H^4 of A = E_i^2 x E_rho^2 at the bad primes 2 and 3: inertia invariants against 1.169.

HodgeRho, round 9 (lane C). Exact arithmetic only (sympy); nothing is asserted in floating point.

At p = 2, E_rho (27a3) has good supersingular reduction (a_2 = 0) and E_i (32a2) additive
reduction; at p = 3 the roles swap (a_3(E_i) = 0, E_rho additive). Let V = V_i^2 + V_rho^2 in
the CM eigenbasis (v, vbar, v, vbar, w, wbar, w, wbar), as in TauTrack/HodgeRho/FourfoldGalois.

Local model at the additive curve: inertia acts on its V through a finite nonabelian group,
irreducibly, with trivial determinant (the cyclotomic character is unramified at p):
  p = 2: Q8 = <g, s>, g = diag(i, -i), s = [[0, -1], [1, 0]] (CM by Z[i], 2 ramified in Q(i): the
         Hecke character has order 4 on inertia and some inertia element swaps the eigenlines);
  p = 3: the dicyclic group of order 12, g = diag(z6, z6^-1), s as above (CM by Z[rho]).
Inertia acts trivially on the good curve's V. A Frobenius lift F acts on the good curve's V
with characteristic polynomial X^2 + p (a_p = 0; p is inert in the CM field, so F swaps the
eigenlines), and on the additive curve's V as sqrt(p) times the identity (it normalizes inertia
and has determinant p; on inertia invariants only det F and Schur's lemma matter).

The script computes (Lambda^4 V)^I as the common kernel of g - 1, s - 1 on Lambda^4 (4x4 minors),
the matrix of F on it, and det(1 - X F | (Lambda^4 V)^I). It checks:
  * dim (Lambda^4 V)^I = 20 at p = 2 and p = 3;
  * det(1 - X F | (Lambda^4 V)^I) = (1 - p^2 X)^14 (1 + p^2 X)^6
                                  = (1 - p^2 X)^11 (1 + p^2 X)^3 (1 - p^4 X^2)^3,
    the Euler factor at p of 1.169's product
      zeta(s-2)^11 L(chi_-3, s-2)^3 L(chi_-4, s-2)^3 L(chi_12, s-2) L(f16, s-1)^2 L(f27, s-1)^2
      L_K(alpha^2, s-1) L_K(beta^2, s-1) L_K(Psi, s-1)^8 L_K(Psi^2, s),
    read off by hand: at 2, chi_-3(2) = -1, chi_-4(2) = chi_12(2) = 0, f16 has a_2 = 0 at level
    16, f27 (weight 3, nebentypus chi_-3) gives (1 - 16X^2)^2, L_K(beta^2) gives (1 - 16X^2),
    and alpha^2, Psi, Psi^2 are ramified at the prime of K above 2; at 3 symmetrically with
    chi_-4(3) = -1, f16 giving (1 - 81X^2)^2 and L_K(alpha^2) giving (1 - 81X^2);
  * the Psi^2 monomials v v w w and vbar vbar wbar wbar (index sets {0,2,4,6}, {1,3,5,7}) have
    zero coefficient in every inertia invariant: L_K(Psi^2, s) has Euler factor 1 at 2 and 3;
  * with only the diagonal part <g> of inertia (a reducible image) the count is 26, not 20: the
    element swapping the eigenlines is what the count uses.

Lean: TauTrack/HodgeRho/InertiaInvariants.lean proves dim (Lambda^4 V)^I = 20 for the genuine
l-adic action (finrank_inertia_two, finrank_inertia_three), given the four local properties of I.
"""

from itertools import combinations

import sympy as sp

X = sp.symbols("X")


def compound(M, r):
    """The r-th exterior power of M on the basis of r-subsets in lexicographic order."""
    n = M.shape[0]
    subs = list(combinations(range(n), r))
    C = sp.zeros(len(subs), len(subs))
    for a, rows in enumerate(subs):
        for b, cols in enumerate(subs):
            C[a, b] = M.extract(list(rows), list(cols)).det()
    return C


def blockdiag(*blocks):
    return sp.diag(*blocks)


def local_model(p):
    """Generators of inertia and a Frobenius lift on V = V_i^2 + V_rho^2 at p = 2 or 3."""
    s = sp.Matrix([[0, -1], [1, 0]])
    one = sp.eye(2)
    if p == 2:
        g = sp.diag(sp.I, -sp.I)
        Fadd = sp.sqrt(2) * one
        Fgood = sp.Matrix([[0, -2], [1, 0]])  # X^2 + 2
        gens = [blockdiag(g, g, one, one), blockdiag(s, s, one, one)]
        F = blockdiag(Fadd, Fadd, Fgood, Fgood)
    else:
        z6 = sp.Rational(1, 2) + sp.sqrt(3) * sp.I / 2
        g = sp.diag(z6, sp.conjugate(z6))
        Fadd = sp.sqrt(3) * one
        Fgood = sp.Matrix([[0, -3], [1, 0]])  # X^2 + 3
        gens = [blockdiag(one, one, g, g), blockdiag(one, one, s, s)]
        F = blockdiag(Fgood, Fgood, Fadd, Fadd)
    return gens, F


def invariant_factor(gens, F):
    for M in gens:  # F normalizes inertia (here it commutes with it)
        assert sp.simplify(F * M - M * F) == sp.zeros(8, 8)
    G4 = [compound(M, 4) for M in gens]
    F4 = compound(F, 4)
    stacked = sp.Matrix.vstack(*[M - sp.eye(M.shape[0]) for M in G4])
    basis = stacked.nullspace(simplify=True)
    B = sp.Matrix.hstack(*basis)
    # F preserves the invariants: solve B * A = F4 * B for A.
    A = (B.T * B).inv() * B.T * (F4 * B)
    A = A.applyfunc(sp.nsimplify)
    assert sp.simplify(B * A - F4 * B) == sp.zeros(*B.shape)
    charpoly = sp.expand(sp.simplify((sp.eye(A.shape[0]) - X * A).det()))
    subs = list(combinations(range(8), 4))
    psi2 = [subs.index((0, 2, 4, 6)), subs.index((1, 3, 5, 7))]
    psi2_zero = all(sp.simplify(B[r, c]) == 0 for r in psi2 for c in range(B.shape[1]))
    return len(basis), sp.factor(charpoly), psi2_zero


def main():
    for p in (2, 3):
        gens, F = local_model(p)
        dim, poly, psi2_zero = invariant_factor(gens, F)
        target = sp.expand((1 - p**2 * X) ** 11 * (1 + p**2 * X) ** 3 * (1 - p**4 * X**2) ** 3)
        print(f"p = {p}: dim (Lambda^4 V)^I = {dim}")
        print(f"  det(1 - X F | invariants) = {poly}")
        assert dim == 20
        assert sp.expand(poly - target) == 0
        assert sp.expand(target - (1 - p**2 * X) ** 14 * (1 + p**2 * X) ** 6) == 0
        print("  = (1 - p^2 X)^11 (1 + p^2 X)^3 (1 - p^4 X^2)^3, 1.169's factor at p")
        assert psi2_zero
        print("  Psi^2 monomials: no inertia invariants (Euler factor 1)")
        # reducible inertia (only the diagonal g): more invariants, the count changes
        dim_red, _, _ = invariant_factor(gens[:1], F)
        print(f"  with only the diagonal part of inertia: dim = {dim_red}")
        assert dim_red != 20


if __name__ == "__main__":
    main()
