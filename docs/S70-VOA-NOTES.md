# S70 notes: lattice vertex algebras and how they meet the corpus

Recorded 1 Dec 2026 at the owner's request (a side discussion during S69). Proposed, not staged;
ROADMAP row S70. To be revisited once S69 (the Rankin–Selberg functional equation of `L(P, s)`)
is complete, to see what it unlocks.

## What a VOA is

Over `ℂ`, a vertex operator algebra has:
- a graded space `V = ⊕ V_n`, with `V_n` finite-dimensional and the grading bounded below;
- a vacuum `|0⟩` and a translation operator `T`;
- a field `Y(a, z) = Σ a_(n) z^{−n−1}` for every state.

The axioms are:
- vacuum: `Y(|0⟩, z) = id` and `Y(a, z)|0⟩ = a + O(z)`;
- translation: `[T, Y(a, z)] = ∂_z Y(a, z)`;
- **locality**: `(z − w)^N [Y(a, z), Y(b, w)] = 0` for `N` large.

A conformal vector `ω` gives a Virasoro action `L_n`, with `L₀` the grading and `L₋₁ = T`.

For an even lattice `L` (Frenkel–Lepowsky–Meurman, Borcherds), `V_L = Fock ⊗ ℂ[L]`, with
`Y(e^α, z) = ε · exp(Σ α_(−n) zⁿ/n) exp(−Σ α_(n) z^{−n}/n) e^α z^{α₀}`. The 2-cocycle `ε` fixes the
signs that make locality hold. Locality is the hard part in Lean: it rests on normal-ordering
identities between exponentials and on formal distributions. Mathlib has `Algebra/Vertex/`
(vertex operators as Hahn series); whether it bundles the axioms has not been checked by listing.

## The link to the corpus: characters are theta over eta

`ch V_L = Tr q^{L₀ − c/24} = Θ_L(q)/η(q)^{rank L}`.
- The Fock space gives `1/η^r`, our `pentagonalSeries` inverted.
- `ℂ[L]` gives `Θ_L`, a sum over lattice-point norms.

So the lattice VOA is the algebra whose graded dimensions are the eta–theta ladder.
- `A₂` (the Eisenstein lattice, norm `2(x² − xy + y²)`): `V_{A₂}` is level-1 affine `sl₃`, with
  character `Θ_{A₂}/η²`.
- `E₈`: `Θ_{E₈}/η⁸ = E₄/η⁸ = j^{1/3}`. The 24-boson Fock space has character `1/Δ = 1/η²⁴`, so
  Ramanujan's `τ` lives in the inverse character, and the 691 congruence compares `E₈³` with `Δ`.
- `ℤ[i]` is odd. It gives a vertex superalgebra whose even and odd sectors are the two half-spin
  modules and the parity `(−1)^F` of S49.
- The modules `V_{L+λ}`, for `λ ∈ L*/L`, have characters forming a vector-valued modular form for
  the Weil representation, the same representation behind the S62/S65 Siegel theta work.

## Speculation (owner and Claude, 1 Dec 2026; not claims)

- **Higher genus.** Genus-`g` partition functions of `V_L` are Siegel theta series over chiral
  determinants. Our Siegel forms of increasing genus (S58, S62, S65; `χ₁₀`, `χ₁₂`, `E⁽²⁾_k`) would
  then be the higher-genus partition functions of lattice VOAs.
- **Hecke.** Hecke operators on `Θ_L` correspond to index-`p` sublattices (Eichler's commutation
  relation). S69's Hecke sequences might read as Hecke operators on twisted-module characters.
- **Rankin–Selberg.** The integral `∫ f ḡ E(z, s)` over the fundamental domain integrates products of
  characters against an Eisenstein series, a one-loop amplitude in physics (Zagier's Rankin–Selberg
  method). S69 stage 2 (twisted theta inversion) is the same Poisson step that makes `Θ_L` modular,
  so it is shared work.
- **The package as a VOA** (owner's idea): perhaps the whole package is best presented as a VOA, or
  as objects and morphisms in a geometric category (lattices, their automorphisms, their modules,
  the Hecke correspondences between them), with the L-functions as invariants. The owner is
  thinking about whether this is a new construction. Nothing is claimed here.

## Numerical check: our CM eta quotients are twined denominators (1 Dec 2026)

Classical background:
- Mason (1985), and Dummit–Kisilevsky–McKay for the multiplicative eta products: an automorphism `g`
  of `L` with characteristic polynomial `∏(x^k − 1)^{a_k}` (frame shape `∏ k^{a_k}`) gives
  `η_g = ∏ η(kz)^{a_k}`.
- The trace of `g` on the Fock space is `1/η_g`, so the twined character of `V_L` is `Θ_{L^g}/η_g`,
  up to phases from lifting `g` to `V_L`.

`scripts/numerics/s70_twined_frames.py` samples `W(E₈)` with exact integer matrices. It finds 59 frame
shapes, among them `2·6` and `4²`, and computes the fixed sublattices:

| frame on `E₈` | on `E₈³` | `η_g` | fixed lattice `L^g` (rank 2) | twined character on `E₈` |
|---|---|---|---|---|
| `2·6` | `2³6³` | **`η(2z)³η(6z)³` = `f₂` of S69** | Gram `diag(2, 6)`: norm `2(x² + 3y²)`, i.e. `ℤ[√−3]` scaled | `Σ q^{x²+3y²} / η(2z)η(6z)` |
| `4²` | `4⁶` | **`η(4z)⁶`** (S62, CM by `ℚ(i)`) | Gram `diag(4, 4)`: `ℤ[i]` with norm scaled by 4 | `Σ q^{2(x²+y²)} / η(4z)²` |

**So each of the two CM forms in our programme is the eta product of an automorphism of `E₈`, taken
three times on `E₈³`, and the fixed lattice of that automorphism is the CM order itself (rescaled).**
- `f₂` has CM by `ℚ(√−3)`, and its fixed lattice is `ℤ[√−3]`.
- `η(4z)⁶` has CM by `ℚ(i)`, and its fixed lattice is `ℤ[i]`.

The `ℤ[√−3]` lattice is the lattice `a² + 3b² = n` that appears in S69's proof of
`f₂ = η(2z)³η(6z)³`, the lattice identity of part C2.

**Classical vs new.** That these frame shapes occur, and Mason's correspondence itself, are classical.
The match between the fixed lattice and the CM order is observed here numerically for these two cases
and not checked against the literature; it is a link worth naming, with no novelty claimed.

**Not yet checked:**
- the lifting phases;
- whether `E₈³` or the Leech lattice is the right ambient lattice (frame shapes of `Co₀`);
- the analogue for `f₁`. It has weight 2 and coefficients in `ℚ(√−2)`, so it is not an eta product;
  a twisted module may be needed.

## Parallels with geometric Langlands (discussion, 1 Dec 2026; speculation, not claims)

Classical facts, from memory, to be checked before any public use:
- Beilinson–Drinfeld chiral algebras are the geometric form of vertex algebras: a VOA spreads over
  a curve as a factorisation algebra.
- The Feigin–Frenkel centre of affine `ĝ` at the critical level is the algebra of functions on opers
  for the Langlands dual group. This is where VOAs enter geometric Langlands.
- For a torus `T` (the abelian case), geometric Langlands is the Fourier–Mukai transform on
  `Bun_T`. The lattice VOA `V_L` is the vertex algebra of the torus `T_L = L ⊗ ℂ^×`.

A dictionary for our objects (owner's "theta / eta / tau / zeta"):

| ours | geometric Langlands / VOA side |
|---|---|
| lattice `L`, theta `Θ_L` | sections of line bundles on `Bun_{T_L}(E) = E ⊗ L` (an abelian variety), conformal blocks of `V_L` |
| eta `η`, `1/η^r` | the Heisenberg (Fock) part, a chiral determinant (determinant line bundle) |
| tau, `Δ = η²⁴` | the determinant line at central charge 24; the 24-boson Fock space |
| Hecke operators, index-`p` sublattices | Hecke modifications at a point; Hecke functors as correspondences |
| zeta and L-functions | traces of Frobenius (the function–sheaf dictionary); our Euler factors |
| CM curves `E_i`, `E_ρ` | the curve `E` on which `Bun_T` lives: `E_ρ ⊗ A₂ ≅ E_ρ²`, the abelian surface of S43/S47 |
| automorphism `g` of `L`, fixed lattice = CM order (table above) | twisted (twined) sectors, a fixed-point locus |

Shape of a possible presentation:
- **objects**: pairs (even lattice `L` with an automorphism `g`, CM curve `E`);
- **morphisms**: Hecke correspondences (sublattices of index `p`), twists, and inclusions of fixed
  lattices;
- **invariants**: the twined characters `Θ_{L^g}/η_g` and the L-functions of the eigenforms.

This is the abelian (torus) shadow of geometric Langlands. Whether it is a new construction is the
owner's open question. First tests, once S69 is done:
1. Check that `Bun_{T_{A₂}}(E_ρ) = E_ρ ⊗ A₂` and that its theta functions give `Θ_{A₂}`.
2. Find where the Hecke eigenvalues of `f₂` act on that space.
