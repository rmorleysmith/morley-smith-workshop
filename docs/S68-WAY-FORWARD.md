# S68: where the cycles stand, and the next move read from our foundations

1 December 2026. This is a review written after step C2d of `docs/CS-GKS-TRIPLE.md`. Section 1
says what we have. Section 2 reads it through the corpus's foundations: spectral arithmetic, the four
curves, and their compositions and relatives. Section 3 sets out the options for the next move. None
of them is agreed.

## 1. What we have

| Layer | Result | Where |
|---|---|---|
| Signs | Root numbers of every piece `f_{ψ_i^j} ⊗ f_{ψ_ρ^l}` of `H*(E_i^a × E_ρ^b)` over ℚ. The mixed law is derived from local constants, with conductors from unit filtrations. | `ForcedZeros`, `ForcedTotal`, `MixedSignLocal` |
| Forced zeros | Counted in every degree. The first mixed one is `M = f_{ψ_i} ⊗ f_{ψ_ρ²} ⊂ H³(E_i × E_ρ²)`, with `L′(M, 2) ≈ 5.69`. | S68 §4 |
| The cycle | `Δ_GKS` on `C ×_k C ×_k C` over TauCeti's Chow groups. Every projection to `C` and `C²` kills it as a cycle. Its class vanishes in a Künneth model of every genus. | `GKSCycle`, `GKSKunneth` |
| Test 1, Picard curve | `(∧³H¹(y³ = x⁴ + 1))^{μ₁₂} = 0`. The `μ₆` piece is `h¹(36a1)(−1)`, with sign `+1` and rank 0. Both agree with Laga–Shnidman's torsion theorem. On the family `t = 2, …, 5`, the sign `−1` comes with non-torsion `κ`, and `t = 4` has a zero of even order. | `PicardInvariants`, `zeta12_picard_ceresa.py` |
| Test 2, quotients of `F₁₂` | `M` itself is on no cyclic quotient. Its relative `P` is the whole invariant part of `∧³H¹` for `C₁₂ : y¹² = x(1 − x)²` (genus 4). `P` has conductor `𝔭₂²𝔭₃` over `ℚ(ζ₁₂)` and root number `−1`. On the cyclic quotients of `F₂₄` and `F₃₆` the only orbits of `M`'s infinity type are `P` pulled back. | `FermatQuotientInvariants`, `zeta12_fermat_quotients.py`, `zeta12_fermat_quotients_n.py` |

Library state (listed 1 Dec 2026): Chow groups and pushforward exist. There are no cycle class maps,
Abel–Jacobi maps, heights of cycles, modular parametrisations or `GL₂` local constants.

## 2. Reading it through the foundations

### 2.1 Spectral arithmetic

The two numbers that decide everything are spectral. Each piece is the `L`-function of a Hecke
character, and its sign is a product of local constants: conductors from unit filtrations, and the
infinity type. The infinity type is the Hodge spectrum of the piece, the vector of Hodge counts over
the four embeddings of `ℚ(ζ₁₂)`. Our forced zero is the Galois orbit of `(3, 1, 2, 0)`.

On a curve with a cyclic symmetry, the condition that a cycle can see a piece is that its characters
sum to zero mod 12. In the twelve-tone language of S39 these are trichords that resolve. The four
invariant ones on `C₁₂` are `{1, 2, 9}`, `{2, 3, 7}`, `{3, 10, 11}`, `{5, 9, 10}`.

The `L`-function of `P` is an ideal sum over `ℤ[ζ₁₂]`, a Jacobi-sum character. This is the natural
next rung of the central object (`IdealSum` over `ℤ[i]`, `IdealSumRho` over `ℤ[ρ]`) on the
compositum.

### 2.2 The four curves

On `E × E` the four curves `E × 0`, `0 × E`, `Δ`, `Γ_i` span the Hodge classes, and the split
separates the diagonal blocks from the cross terms. `Δ_GKS` is the same device one dimension up.
- The small diagonal `Δ₁₂₃` has its axis parts removed by the partial diagonals through `e`, which
  play the role of `E × 0` and `0 × E`.
- Inclusion–exclusion leaves the pure cross term `H¹ ⊗ H¹ ⊗ H¹`. This is the formula
  `∫(a − a(e))(b − b(e))(c − c(e))` of `GKSKunneth`.

So the cycle is the four-curve decomposition of the triple diagonal with the four-curve parts
subtracted.

The graphs `Γ_i`, `Γ_ρ` of complex multiplication act by composition and project onto isotypic
pieces. They cannot create a piece the curve does not carry. Composing a cycle with `(1, σ, τ)`
multiplies its component on a triple by a root of unity, so a component that is zero stays zero.
The four-curve devices sort; the curve supplies.

### 2.3 Compositions and relatives

`C₁₂` is a composition of relatives of the four curves:
- the quotient `y ↦ y³` maps it to a genus-1 curve with CM by `ℚ(i)` (an `E_i` relative);
- `y ↦ y²` maps it to one with CM by `ℚ(ρ)` (an `E_ρ` relative);
- the remaining part of its Jacobian is a surface `A` with CM by `ℚ(ζ₁₂)`, geometrically `E_ρ²`.

Its invariant piece takes one character from each: `P ⊂ H¹(A) ⊗ H¹(E_ρ′) ⊗ H¹(E_i′)`. So `P` is `M`
with the second `E_ρ` replaced by `A`, twisted by a finite character of `ℚ(ζ₁₂)` that does not come
from `ℚ(ρ)`. The relation is exact on the infinity types and fails on the finite part, which is why
the traces differ. Both are odd: `M` has sign `−1` from our local law, and `P` has sign `−1` from
PARI.

A caution from the literature. Lilienfeldt–Shnidman find sign `−1` for the `(3,0)+(0,3)` motive of
`y³ = x⁴ + x`, whose Ceresa cycle is nevertheless torsion (Beauville–Schoen; their Remark 4.3). A
forced zero predicts *some* cycle in that part of `CH²`, not that the curve's own cycle is the one.
For `C₁₂` this has to be tested, not assumed.

## 3. The way forward (options, not agreed)

1. **`P` on `C₁₂` as the working example** (recommended). Everything is canonical and defined over
   ℚ: the curve, the base point `(0, 0)`, the cycle (`GKSCycle` applies as it stands), and the
   automorphism group. If Singerman's maximality of the triangle group `(4, 6, 12)` holds, that group
   is `μ₁₂`. The steps:
   - (a) **The sign exactly. Done 1 Dec 2026** (`zeta12_root_number_local.py`, CS-GKS-TRIPLE C2d).
     - `ψ` is fitted from our Jacobi sums: infinity type `(2, 0, 3, 1)`, conductor `𝔭₂²𝔭₃`.
     - The Gauss sum is exact, `τ = −12`, with `γ = 12`, so `W(P) = −1` in every convention.
     - Locally `W₂ = +1` and `W₃ = −1`, where `τ₃ = −3` is Stickelberger's pure quartic Gauss sum
       over `𝔽₉`.
     - Lean (`RootNumberLocal`): the local Gauss sums `τ₂ = 4`, `τ₃ = −3`, `τ = −12` (also for `χ̄`).
       Also proved: `χ_f` is the unique character with the unit values forced by the infinity type
       and conductor `𝔭₂²` at 2. So the sign depends only on the infinity type and the conductor.
     - Connected up in Lean (`JacobiHecke`, `TateGlobal`, 1 Dec 2026):
       - Mathlib Jacobi sums of the residue symbol equal `χ_f(π)π^T` at the twelve split primes
         below 300.
       - The Jacobi sum at 13 replaces the conductor as an input.
       - The product formula holds on units.
       - `γ = 12` is admissible.
       - The global `τ = −12`, and Tate's `W = −1` over `ℂ` in every convention.
       - Open:
         - Hecke's functional equation for `ψ`; Mathlib defines the L-function but has no
           functional equation;
         - Weil's theorem at all primes.
     - The split (1 Dec 2026, `zeta12_rankin_split.py`, exact): `ψ = Φ₁∘N_{K/ℚ(i)} · Φ₂∘N_{K/ℚ(ρ)}`.
       - So `L(P, s) = L(f₁ ⊗ η(2z)³η(6z)³, s)`, a Rankin–Selberg product of a Gaussian theta
         series (weight 2, level 288, coefficients in `ℚ(√−2)`) and Dedekind's eta quotient
         (weight 3, level 12).
       - This gives a route to Hecke's functional equation with finite unit groups only, by
         extending `RankinSelberg/` beyond level 1 and 11.
       - The other route is Hecke over `K` itself, building on the TauCeti `main` partial-zeta
         functional equation, which needs a pin bump.
   - (b) **The test that matters: harmonic volume.**
     - Approach: compute the complex Abel–Jacobi image of `κ(C₁₂)` in the `P`-component.
     - Why it matters: `P` has Hodge type `(3,0)`, so it lies outside the algebraic part of the
       intermediate Jacobian. A non-torsion image there shows that `κ(C₁₂)` is non-torsion
       **modulo algebraic equivalence**, a theorem and not a conjecture. This is the route of Harris,
       Bloch, Kimura and Tadokoro for the Fermat and Klein quartics.
     - What it needs: for Fermat quotients the image reduces to iterated integrals of
       `x^α(1 − x)^β dx` on the branch cut, that is, Beta values and their generalisations at
       twelfth roots of unity. These are the periods of the four curves' world (`Γ(1/4)`, `Γ(1/3)`,
       Chowla–Selberg; `Period27` already has `B(1/3, 1/6)`).
     - The link: Jacobi sums at `p` give the sign, and Beta values at `∞` give the cycle, as the two
       faces of one Hecke character.
   - (c) **`L′(P, 2) ≠ 0` rigorously**, by interval arithmetic: `L′ ≈ 2.630`, conductor `144²`.
2. **`M` itself on `X₀(864)`**, with Yuan–Zhang–Zhang as a named input. This needs modular
   parametrisations, which is library-scale work.
3. **The `ψ_ρ³` relative on `C^12_{1,4}`** (Schoen's family). Its base change has sign `−1`. Open:
   which descent is the piece, and how the extra automorphism acts on it.
4. **Searching further for `M` itself.**
   - Partly done: the cyclic quotients of `F₂₄` (12 curves) and `F₃₆` (14 curves) give only `P`
     again, pulled back along `y ↦ y²` and `y ↦ y³` (`zeta12_fermat_quotients_n.py`).
   - Open: the non-cyclic quotients of `F₁₂`.
   - So far `P` is the Fermat avatar of `M`'s infinity type, and `M` itself looks modular rather
     than Fermat.

Option 1(b) is the one that could turn the sign into a statement about a cycle without waiting for
heights. It also uses the corpus's own period machinery.

**Update, 1 Dec 2026: 1(b) done numerically** (`CS-GKS-TRIPLE.md` §C3).
- The coordinates of the cycle of `C₁₂` in `P` are the real numbers `R = ₃F₂(1)/(B·B)` of the three
  `(3,0)` pairs and the one `(2,1)` pair.
- None is in `ℚ(√3)` with coefficients up to `10¹⁵` at 80 digits. The pairs that theory forces into
  `ℚ(√3)` are there, and the three `(3,0)` pairs satisfy the `ℚ(√3)`-linear relations that the
  symmetry of the cycle demands.
- Calibration agrees with the known cases: hyperelliptic gives `1/2`; Picard gives torsion; the Klein
  quartic gives non-torsion.
- Done the same day:
  - **non-triviality certified** (§C3b): with the log (Lie) normalisation, the point in `J(P)` has
    coordinates `n` with `k·n ∉ ℤ⁴` for every `k ≤ 1000` (Arb). So the Gross–Kudla–Schoen cycle of
    `C₁₂` is not algebraically equivalent to zero. The named input is the iterated-integral formula
    for the Abel–Jacobi map.
  - **the symmetry relations proved** (§C3c) by Stokes on the three faces of the dessin. Lean
    `HarmonicStokes` derives them from the face identities and shuffles.
- Next, not agreed: 1(a), the sign by local constants; the same programme for `C^12_{1,4}`.
