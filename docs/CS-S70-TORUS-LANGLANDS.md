# CS-S70: the torus shadow of geometric Langlands, built from our lattices

Construction sheet, 1 Dec 2026 (owner's request). No novelty is claimed. Every ingredient below is
classical: Frenkel–Lepowsky–Meurman, Borcherds, Mason, Laumon/Rothstein (Fourier–Mukai as geometric
class field theory), Beilinson–Drinfeld, Frenkel–Ben-Zvi. The aim is the **derivation**: to wire the
abelian case of geometric Langlands to the objects we already have in Lean and scripts, so that our own
construction is better understood and has a way to meet the real (non-abelian) programme. Companion
notes: `docs/S70-VOA-NOTES.md`. ROADMAP row S70.

## Objects

**O1. Lattice data `(L, g)`.**
- `L` is an even lattice and `g` a finite-order isometry of it.
- Attached to `g`: its frame shape `∏ k^{a_k}` (from the characteristic polynomial), the eta product
  `η_g = ∏ η(kz)^{a_k}`, and the fixed lattice `L^g`.
- Examples: `A₂` (the Eisenstein lattice), `E₈`, `E₈³`, Leech; the odd lattice `ℤ[i]` gives the super case.
- Corpus: S54/S56 theta series, `Θ_{E₈}`, `Θ_{A₂}`; `scripts/numerics/s70_twined_frames.py`.

**O2. A CM curve `E = ℂ/𝔬`, with `𝔬 = ℤ[i]` or `ℤ[ρ]`, and the torus `T_L = L ⊗ ℂ^×`.**
- The moduli of degree-0 `T_L`-bundles on `E` is the abelian variety `Bun⁰_{T_L}(E) = E ⊗_ℤ L`, of
  dimension `rank L`.
- The dual torus has character lattice `L*`, so `Bun⁰_{T^∨}(E) = E ⊗ L*`, the dual abelian variety.
- The form on `L` gives the polarisation `E ⊗ L → E ⊗ L*`, with kernel `E ⊗ (L*/L)`. It is principal
  exactly when `L` is unimodular (`E₈`).
- When `L` is itself an `𝔬`-lattice, `E ⊗_ℤ L` splits into CM pieces. For example
  `E_ρ ⊗ A₂ ≅ E_ρ × E_ρ`, the abelian surface of S43/S47 ("four curves give everything").

**O3. The lattice vertex algebra `V_L`.**
- Its modules are `V_{L+λ}` for `λ ∈ L*/L`; it also has `g`-twisted modules.
- Corpus: S52 `FockDerivation` and the S53 Fock-space plan give the Heisenberg half; `ℂ[L]` comes from
  O1.

**O4. Hecke characters and their theta series.**
- `ψ` on `K = ℚ(ζ₁₂)` splits as `Φ₁∘N₁ · Φ₂∘N₂` (S69 `HeckeSplit.psi_split`).
- `f₂ = θ_{Φ₂} = η(2z)³η(6z)³` (S69 stage 1(c)); `η(4z)⁶ = θ_{λα²}` over `ℤ[i]` (S62).

## Morphisms

**M1. Hecke correspondences.** A sublattice `L' ⊂ L` of index `p`, or a modification at a point
`x ∈ E`, gives an isogeny `E ⊗ L' → E ⊗ L` with kernel `E ⊗ (L/L')`. On `Bun_T` the Hecke functor at
`x` for a cocharacter `λ ∈ L` is translation by `λ(x)`. On theta series these act as Hecke operators
(Eichler's commutation relation).

**M2. Automorphisms and their fixed loci.** `g` acts on `E ⊗ L`, on `V_L` and on its characters. The
fixed locus is `E ⊗ L^g`. Observed numerically (1 Dec 2026): for the frame shapes `2·6` and `4²` of
`W(E₈)`, `L^g` is the CM order `ℤ[√−3]` or `ℤ[i]` (rescaled), and `η_g` (on `E₈³`) is the CM form
`f₂` or `η(4z)⁶`.

**M3. CM action.** `𝔬` acts on `E`, so `E ⊗ L` is an `𝔬`-module. Endomorphisms become `Hom` between CM
factors, which is the cross-term part of S43's split ("theta sees the diagonal blocks, Hodge lives in
`Hom`").

**M4. Change of field.** The norm maps `K → ℚ(i)` and `K → ℚ(ρ)`, and induction back:
`Ind ψ = Ind Φ₁ ⊗ Ind Φ₂` (Mackey). This is the morphism behind Rankin–Selberg: `L(P) = L(f₁ ⊗ f₂)`.
Geometrically it is a product of two CM tori (an external tensor product).

## Invariants (what the functors output)

- **I1, characters: theta over eta.** `ch V_L = Θ_L/η^{rank}`; the twined character is `Θ_{L^g}/η_g`;
  the module characters `Θ_{L+λ}/η^r` form a vector-valued form for the Weil representation
  (S62/S65).
- **I2, conformal blocks are theta functions.** The level-1 theta functions on `E ⊗ L` form a space of
  dimension `|L*/L|`, the number of `V_L`-modules. Over `ℍ` they are the `Θ_{L+λ}`.
- **I3, tau.** `Δ = η²⁴` is the trace on 24 bosons (the determinant line at central charge 24). Since
  `Θ_{E₈}³ = E₄³`, `j = E₄³/Δ`, and Ramanujan's 691 congruence compares lattice and Fock pieces.
- **I4, zeta: Frobenius traces.** On `E ⊗ L` over `𝔽_p`, `#(E ⊗ L)(𝔽_p) = det(1 − Frob | H¹(E) ⊗ L)`,
  with Frobenius on `H¹(E)` having eigenvalues the CM Hecke values `π`, `π̄`. The L-functions of the
  eigenforms in O4 are the Euler products of these traces (the function–sheaf dictionary). This is
  checkable by point counts, the corpus's own style (`zeta12_*` scripts, S54 `Gauss27`/`Gauss32`).

## The dictionary to geometric Langlands (abelian case)

| geometric Langlands for a torus `T` | here |
|---|---|
| `Bun_T(E)` | `E ⊗ L` (O2) |
| `Loc_{T^∨}(E)`, local systems for the dual torus | rank-one local systems with monodromy in `L* ⊗ ℂ^×`; de Rham side, S36 |
| Fourier–Mukai `D(Bun_T) ≅ QCoh(Loc_{T^∨})` | Poincaré bundle on `(E ⊗ L) × (E ⊗ L*)`; theta functions (I2) |
| Hecke eigensheaf | line bundle on `E ⊗ L` with translation eigenvalues; theta series as eigenforms |
| Hecke functor `H_{λ,x}` | translation by `λ(x)`; index-`p` sublattices (M1) |
| chiral algebra, factorisation | `V_L` spread over `E` (O3) |
| function–sheaf: trace of Frobenius | point counts on `E ⊗ L` (I4); our Euler factors |
| global ε-factor = product of local ones (Laumon's product formula, 1987, via the ℓ-adic Fourier transform; Deligne's conjecture) | the analytic sign of `Λ_ψ` equals Tate's `W = W_∞·χ_u(12)·τ(χ_f)/√144` (S69 stage 6, `completedRS_four_sub_tateW`; S68 local constants) |

**Where the non-abelian programme might attach.** `V_{A₂}` and `V_{E₈}` are the level-1 affine VOAs of
`sl₃` and `e₈` (Frenkel–Kac). These are non-abelian Kac–Moody algebras built from lattices, so the
torus picture embeds in the `G = SL₃` and `E₈` pictures at level 1. Geometric Langlands for `G` uses
the critical level, `−h^∨`, not level 1. The route between the two would be the coset / level-rank
constructions. This is an open direction, from memory, to be read up before any claim.

## Wiring already in place (the interesting part)

- **Theta = lattice-point norms.** S54 lattice series, S56 ladders, S62 `IdealSum`, S67 `ℤ[ρ]` ideal
  sums.
- **Eta = Fock trace, via Jacobi's identity.** S54 `TripleSpecial`, `Eta16Series`, `Eta32Series`; S69
  `Eta26Series`.
- **An eigenform as both theta and eta.** For `f₂` this is in progress in S69 (C2/C3 lattice identity
  over `a² + 3b² = n`); for `η(4z)⁶` it is in S54/S62.
- **Hecke.** S56 `LadderMul`; S69 `HeckeLadder` and `ThetaCoeffs` (Hecke sequences at every prime).
- **Rankin–Selberg as a tensor product (M4).** S69 `LocalRankin`, `rankin_local_P`; the completed
  `Λ_ψ` entire with `Λ(ψ, 4 − t) = W·Λ(ψ̄, t)` and `W` Tate's root number (S69 stages 5–6). In the
  dictionary above this is the number-field counterpart of the ε-factor row: the sign computed
  globally (unfolding) equals the product of local constants.
- **Siegel / higher genus.** S58, S62, S65: the genus-`g` partition functions (speculative link).
- **The abelian surface `E_ρ × E_ρ` and its Hodge classes.** S43, S47 (O2's CM splitting).

## Tests (numerical first, exact arithmetic)

- **T1.** Theta functions on `E_ρ ⊗ A₂`: check that level-1 sections give `Θ_{A₂+λ}`, `λ ∈ A₂*/A₂ ≅ ℤ/3`
  (3 blocks).
- **T2.** `#(E_ρ ⊗ A₂)(𝔽_p) = #E_ρ(𝔽_p)²` versus `det(1 − Frob ⊗ id)` at split and inert primes.
- **T3.** Twined characters with lifting phases: confirm `Θ_{L^g}/η_g` for frame shapes `2·6` and `4²`
  (traces of `g` on low-weight spaces of `V_{E₈}`).
- **T4.** `f₁` (weight 2, coefficients in `ℚ(√−2)`): search frame shapes and twisted modules (Leech,
  `Co₀`) for a source.
- **T5.** M1 on characters: the index-`p` sublattice sums of `Θ_{A₂}` against the Hecke eigenvalues of
  `f₂`.

## What is missing (Lean)

- A vertex-algebra structure: check Mathlib's `Algebra/Vertex/` by listing; otherwise build it on
  Hahn series.
- Bundles on an elliptic curve as an abelian variety (`E ⊗ L`): beyond Mathlib today. Work in the
  analytic model `ℂ^r/(𝔬 ⊗ L)` instead.
- Fourier–Mukai and local systems: not available. Keep to exposition and numerics.

## What to read

- Frenkel–Lepowsky–Meurman, *Vertex Operator Algebras and the Monster*.
- Kac, *Vertex Algebras for Beginners*.
- Frenkel–Ben-Zvi, *Vertex Algebras and Algebraic Curves*.
- E. Frenkel, *Lectures on the Langlands Program and Conformal Field Theory* (2005).
- Laumon (1996) and Rothstein (1996) on Fourier–Mukai for `Bun` of a torus.
- Mason (1985) on `M₂₄` and eta products.
- Dummit–Kisilevsky–McKay on multiplicative eta products.
