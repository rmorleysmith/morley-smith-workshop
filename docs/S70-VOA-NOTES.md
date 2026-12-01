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
- whether `E₈³` or the Leech lattice is the right ambient lattice (frame shapes of `Co₀`): **both carry
  `2³6³`**; see the next section;
- the analogue for `f₁`. It has weight 2 and coefficients in `ℚ(√−2)`, so it is not an eta product;
  a twisted module may be needed.

## `f₂` is the eta product of a Leech-lattice automorphism (1 Dec 2026)

The question came from the file name `Eta26`: does it point to the 26 sporadic groups? The name only
records the levels 2 and 6. But the check below finds that `f₂ = η(2z)³η(6z)³` is the eta product of an
automorphism of the Leech lattice. That brings in two sporadic groups, `M₂₄` and `Co₁ = Co₀/{±1}`. The
26 that does belong here is the bosonic string's: see "Coxeter groups" below for the 26-dimensional
lattice `II₂₅,₁`.

`scripts/numerics/s70_leech_frames.py` (asserting; exact integer arithmetic) checks the following.

1. **`M₂₄` from Conway's generators.** The maps `x + 1`, `2x`, `−1/x` and `δ` (`x³/9` on squares, `9x³`
   on non-squares) on `PL(23) = {∞, 0, …, 22}` generate a group of order `244823040 = |M₂₄|`.
2. **Mason's list.** The 21 cycle shapes of `M₂₄` all occur. Each eta product `η_g` is multiplicative
   on coprime pairs up to `q⁴⁰⁰`. In the corpus:
   - `1²11²` is the curve 11a (S47, S48);
   - `4⁶` is `η(4z)⁶` (S54, S62);
   - `3⁸` is `η(3z)⁸`, Schoen's form (S68);
   - `1²⁴` is `Δ`.
3. **`2³6³` is not a cycle shape of `M₂₄`.** The elements of order 6 have shapes `1²2²3²6²` and `6⁴`
   only. Nor is `3²9²` (the form `η(3z)²η(9z)²` of 27a), since `M₂₄` has no element of order 9.
4. **The Golay code.** It is built from the quadratic-residue code: 4096 words, weight enumerator
   `1, 759, 2576, 759, 1`, invariant under the four generators.
5. **`2³6³` is a frame shape of the monomial group `2¹²:M₂₄ ⊂ Co₀`.** This group consists of sign changes
   along Golay words followed by `M₂₄` (that it preserves the Leech lattice is classical, `[memory]`). A
   `k`-cycle whose signs multiply to `−1` has characteristic polynomial `xᵏ + 1`, that is, frame `(2k)/k`.
   The explicit witness:
   - take `g` of cycle shape `1⁶3⁶` (class 3A of `M₂₄`, eta product `η(z)⁶η(3z)⁶`);
   - flip signs on a Golay word that contains 3 of its 6 fixed points and meets 3 of its six
     3-cycles in an odd number of points;
   - each flipped fixed point turns `1` into `2`, and each flipped 3-cycle turns `3` into `6`.

   So **`f₂` is the sign-twisted form of `η(z)⁶η(3z)⁶`**: the same `ℚ(√−3)` symmetry, with half the
   cycles negated.
6. **The positive frame shapes found in `2¹²:M₂₄`** (a lower bound from sampling) are the 21 of `M₂₄`
   plus `2³6³`, `4²8²`, `4·20` and `2·22`. All four eta products are multiplicative.

**Classical vs new.** Frame shapes of `Co₀` and their eta products are classical (Kondo; the
multiplicative eta products of Dummit–Kisilevsky–McKay; `[memory]`, not yet checked for `2³6³`
specifically). What the corpus adds is the explicit witness and its reading as a twist of 3A. No
novelty is claimed.

**Still open.**
- Elements of `Co₀` outside `2¹²:M₂₄`, among them those of order 9, for `3²9²`.
- Whether the twined character `Θ_{Λ^g}/η_g` on `V_Λ` has the CM order as its fixed lattice, as on
  `E₈³`.

## Coxeter groups: where they classify the symmetries (survey, 1 Dec 2026)

The owner asked whether Coxeter groups give a better way to classify these symmetries. Earlier the
same day, on the periods 8 and 12 of S68, he had pointed to Cartan and Coxeter.

**What the corpus has.** Listing by `grep -i "coxeter|weyl group|W(E|root system|reflection group"` over
`docs/`, `tau-track/TauTrack/` and `scripts/`, 1 Dec 2026:
- **S30(a)** `Orbifold/Triangle.lean`: the `(2, 3, ∞)` Coxeter group (Mathlib's `CoxeterMatrix.Group`) acts
  on `ℍ` by the reflections in the sides of the triangle `i, ρ, ∞`, and `SL(2, ℤ)` acts through it.
  `Siegel/FundamentalDomain.lean` proves the covering half.
- **S68** "Coxeter reading of the periods":
  - `ℤ[i]` and `ℤ[ρ]` are the root lattices of `B₂` and `G₂`;
  - their Weyl groups are `I₂(4)` and `I₂(6)`;
  - the Coxeter numbers `4` and `6` are `|μ_K|`.
- **S70** `s70_twined_frames.py`: frame shapes of `W(E₈)`, sampled (59 found).
- **NUMERICS, S46**: `mass(8) = 1/|W(E₈)|`.
- **PHYSICS-LINKS A**: the reflection group of `U ⊕ ⟨−2⟩²` at `ρ = 4`, kept for later.

**What the libraries have.** From octo searches, then listings of the directories, 1 Dec 2026, TauCeti
at pin `522d48f`.
- **Mathlib:**
  - `GroupTheory/Coxeter/` (`CoxeterMatrix`, `CoxeterSystem`, `CoxeterMatrix.E₈`);
  - `LinearAlgebra/RootSystem/WeylGroup.lean` (`RootPairing.weylGroup`);
  - `CartanMatrix.E₈`.
- **TauCeti, Coxeter groups:**
  - `GroupTheory/Coxeter/` (Bruhat order, longest element, Poincaré series, Hecke algebra, Coxeter
    elements);
  - `LinearAlgebra/RootSystem/Coxeter/Element/` (`Charpoly`, `Conj`, `Regular`);
  - `charpoly_e8SimplyConnectedRootDatum` and `ActsBy.charpoly_weylGroupRootRep`.
- **TauCeti, sporadic groups and Leech:**
  - `GroupTheory/SpecificGroups/CFSG/Sporadic/Mathieu/TwentyFour/` (`M24` in `Perm (Fin 24)`, `card_M24`,
    the Golay code);
  - `Sporadic/Conway/` (presentations of `Co₁`, `Co₂`, `Co₃`);
  - `LinearAlgebra/IntegralLattice/Rank24/Leech/`.

**Assessment.**
1. **The frame shape is the invariant behind `η_g`.** It is the characteristic polynomial of `g` on the
   lattice, so it is a class function for any group acting there. Coxeter structure is not needed to
   build `η_g`; it helps to list the classes.
2. **Where the symmetry group is a Weyl group** (`E₈`, `A₂`, `D₄`, …), Carter's classification by
   Carter diagrams (1972, `[memory]`) lists the conjugacy classes and gives each characteristic
   polynomial from the diagram. This would turn the sampled list of 59 `W(E₈)` frame shapes into an
   exhaustive one. TauCeti's Coxeter-element charpoly files are the Lean entry point.
3. **The Leech lattice has no roots** (no vectors of norm 2). Its reflection group is trivial, so `Co₀`
   is not a Coxeter group, and its classes are labelled by frame shapes and ATLAS names, not by Coxeter
   diagrams.
4. **`Co₀` enters a Coxeter group in 26 dimensions** (Conway 1983, `[memory]`). The even unimodular
   Lorentzian lattice `II₂₅,₁` has a reflection group:
   - its Coxeter diagram is the Leech lattice itself, with one simple root for each Leech vector;
   - `Aut(II₂₅,₁) = W ⋊ (Λ ⋊ Co₀)`, so `Co₀` acts as the symmetries of the diagram.

   Borcherds's fake Monster Lie algebra has root lattice `II₂₅,₁`, and its denominator identity involves
   `Δ = η²⁴`. Its twisted denominator identities for `g ∈ Co₀` involve `η_g` (Borcherds; Scheithauer's
   generalised Kac–Moody algebras for elements of `Co₀`; `[memory]`). **This is the bosonic string's
   26 = 24 + 2:**
   - the 24 transverse oscillators give `1/η²⁴`;
   - `II₂₅,₁` is the momentum lattice;
   - `f₂ = η_g` is the twist of the 24 oscillators by a Leech symmetry.

**Proposals (not staged).**
- (a) Exhaustive `W(E₈)` frame shapes by Carter diagrams; compare with the 59 sampled.
- (b) Check whether `2³6³` appears among the twisted denominator identities of Borcherds or Scheithauer,
  and what Lie algebra it gives.
- (c) In Lean, on TauCeti's `M24` and Golay code: the explicit signed permutation of item 5 and its
  characteristic polynomial `(x² − 1)³(x⁶ − 1)³`, by `decide`. This would put `f₂ = η_g` on an element of
  `Aut(Λ)` in Lean.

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
