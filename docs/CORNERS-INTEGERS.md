# The integers of the modular triangle: area plus corner defects

The modular triangle has angles `π/2`, `π/3`, `0` at `i`, `ρ` and the cusp, and area `π/6`. This
package proves, in Lean, that several integers of the theory are an area plus corner defects
(Gauss–Bonnet), and that the Platonic rotation groups are the modular triangle group reduced at
levels `3`, `4`, `5`. It continues `docs/VOLUMES-PACKAGE.md` §12 and `docs/CORNERS-MAP.md`
(sections B, F, L2, L3). All results are classical; no novelty is claimed.

Lean files: `tau-track/TauTrack/Corners/Integers/` (five modules). Script:
`scripts/numerics/corners/integers/corner_integers.py` (exact assertions only).

## 1. The genus of `X₀(N)` (`GenusCorners.lean`)

For `H ≤ SL(2, ℤ)` of finite index with `d = [SL(2, ℤ) : ±H]`, the curve `X(H)` is tiled by `2d`
modular triangles.

| Theorem | Statement |
|---|---|
| `covolume_map_sl2zToPSL2R` | area of `X(H)` is `2d · π/6` (index times TauCeti's `π/3` at level one) |
| `gaussBonnet_map_sl2zToPSL2R` | `2d · π/6 = 2π (2g − 2 + ε₂(1 − ½) + ε₃(1 − ⅓) + ε∞)` |
| `twelve_mul_genus_add_corners` | `12g + 3ε₂ + 4ε₃ + 6ε∞ = 12 + d` |
| `genus_eq_area_sub_corners` | `g = 1 + d/12 − ε₂/4 − ε₃/3 − ε∞/2` |
| `genus_X0` | the same for `Γ₀(N)`, with `ε₂, ε₃` the root counts of `x² + 1`, `x² − x + 1` mod `N` and `ε∞ = ∑_{g ∣ N} φ(gcd(g, N/g))` |
| `genus_X0_prime` | `g(X₀(p)) = (p + 1)/12 − (1 + χ₄(p))/4 − (1 + (p/3))/3`, every prime `p` |
| `genus_X0_prime_of_five_le` | for `p ≥ 5`: `ε₂ = 2[p ≡ 1 (4)]`, `ε₃ = 2[p ≡ 1 (3)]` |
| `sub_thirteen_le_twelve_mul_genus_X0_prime` | area bound `12g ≥ p − 13` |
| `genus_X0_prime_eq_zero_iff` | `g = 0` exactly for `p = 2, 3, 5, 7, 13` |
| `genus_X0_prime_eq_one_iff` | `g = 1` exactly for `p = 11, 17, 19` |
| `genus_X0_37_389_5077` | `g = 2, 32, 422` |
| `genus_X0_eleven_eq_finrank_cuspForm` | `g(X₀(11)) = dim S₂(Γ₀(11)) = 1` |

The Gauss–Bonnet derivation combines TauCeti's signature area formula
(`Subgroup.IsCofinite.covolume_eq_two_pi_mul_signature`), the elliptic defect
`Subgroup.finsum_mem_ellipticOrbits_map_sl2zToPSL2R`, and the index formula
`covolume_eq_index_mul_covolume`. TauCeti reaches the same genus formula through Riemann–Hurwitz
(`Subgroup.genus_compactifiedQuotient_map_sl2zToPSL2R_eq`, `TauCeti/Analysis/Complex/ModularForms/
CongruenceSubgroups/Genus.lean`); the two routes agree. This is Shimura's genus formula
(Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Prop. 1.40, 1.43).

**Correction to `docs/CORNERS-MAP.md` L3.2.** That entry records the assembled genus formula as
missing from TauCeti. It is present: `CongruenceSubgroup.twelve_mul_genus_compactifiedQuotient_Gamma0_add`,
`twenty_four_mul_genus_compactifiedQuotient_Gamma1_add`,
`twelve_mul_genus_compactifiedQuotient_Gamma_add` and `genus_compactifiedQuotient_Gamma0_eleven`
in the file above. The earlier search covered `TauCeti/NumberTheory/ModularForms` but not
`TauCeti/Analysis/Complex/ModularForms`.

## 2. The class number of `B_{p,∞}` (`ClassNumberCorners.lean`)

**Normalisation.** `MassFormula` states Eichler's mass formula as `∑ 1/#O_i^× = (p − 1)/24`. This
package writes `w_i = #O_i^×/2` (the `w` field of `ClassList`), so the mass is
`∑ 1/w_i = (p − 1)/12` (`ClassList.sum_inv_w`), and a class of weight `1/w` has defect `1 − 1/w`.

| Theorem | Statement |
|---|---|
| `ClassList.card_leftClass_eq_mass_add_defect` | `h = (p − 1)/12 + ∑_i (1 − 1/w_i)`, every class list, every prime |
| `ClassList.card_leftClass_eq_mass_add_defect'` | the same as a sum over the left ideal classes, `w(I) = #O_R(I)^×/2` |
| `ClassList.card_leftClass_sub_genus` | for `p ≥ 5`: `h − (g(X₀(p)) + 1) = ∑(1 − 1/w_i) − (½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)])` |
| `ClassList.corner_counts_mod` | for `p ≥ 5`, weights in `{1, 2, 3}`: `#{w = 2} ≡ [p ≡ 3 (4)] (mod 2)`, `#{w = 3} ≡ [p ≡ 2 (3)] (mod 3)` |
| `ClassList.corner_package` | under `CornerW` (decidable): `h = (p − 1)/12 + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)]`; one class with `#O^× = 4` iff `p ≡ 3 (4)`; one with `#O^× = 6` iff `p ≡ 2 (3)`; `h = g(X₀(p)) + 1` |
| `corners11`, …, `corners197` | the package at `p = 11, 17, 19, 43, 53, 61, 67, 73, 89, 109, 113, 163, 197`, with `CornerW` checked by `decide` on the `TernarySplit` weights |
| `card_leftClass_eleven_eq_finrank_modularForm` | `h(B_{11,∞}) = dim M₂(Γ₀(11)) = 2` |

The defects `½` and `⅔` of the classes with `w = 2` (containing `ℤ[i]`) and `w = 3` (containing
`ℤ[ρ]`) are the cone defects `1 − 1/2`, `1 − 1/3` of the elliptic points. A corner of the modular
triangle that does not split in `X₀(p)` reappears as a class with extra units; the identity
`card_leftClass_sub_genus` is this complementarity, `ε₂ + 2#{w = 2} = 2` and `ε₃ + 2#{w = 3} = 2`.
Classical: Eichler's mass formula (1938, 1955), Deuring's correspondence with supersingular
`j`-invariants (1941), and `h = g + 1` (Gross 1987, §1).

## 3. Platonic groups as modular triangle groups (`Platonic.lean`, `BinaryTetrahedral.lean`)

| Theorem | Statement |
|---|---|
| `redPSL`, `redPSL_surjective` | reduction `SL(2, ℤ) →* PSL(2, ℤ/N)` is onto |
| `triangleHom`, `triangleHom_surjective` | `Δ(2, 3, N) →* PSL(2, ℤ/N)`, `x ↦ S`, `y ↦ ST`, onto, when `(STS)^N ≡ ±1` |
| `natCard_psl_three/four/five` | `|PSL(2, ℤ/N)| = 12, 24, 60` |
| `trianglePSLThree/Four/Five` | `Δ(2, 3, N) ≃* PSL(2, ℤ/N)` for `N = 3, 4, 5` |
| `pslThreeEquivAlternating`, `pslFourEquivPerm`, `pslFiveEquivAlternating` | `PSL(2, 𝔽₃) ≅ A₄`, `PSL(2, ℤ/4) ≅ S₄`, `PSL(2, 𝔽₅) ≅ A₅` |
| `orderOf_redPSL_S`, `orderOf_redPSL_ST`, `orderOf_redPSL_STS_three/four/five` | the corner rotations have orders `2`, `3`, `N` |
| `eps2_Gamma`, `eps3_Gamma` | `Γ(N)` has no elliptic points, `N ≥ 2` (TauCeti) |
| `euler_regularMap_Gamma` | `V − E + F = 2 − 2g(X(N))` with `V = #cusps = μ/N`, `E = μ/2`, `F = μ/3`, `N ≥ 2` |
| `platonic_maps` | `(V, E, F, g) = (4, 6, 4, 0), (6, 12, 8, 0), (12, 30, 20, 0), (12, 36, 24, 1), (24, 84, 56, 3)` at `N = 3, …, 7` |
| `natCard_psl_seven`, `triangleHom_seven_surjective`, `orderOf_redPSL_corners_seven` | `PSL(2, 𝔽₇)` (order `168`) is a quotient of `Δ(2, 3, 7)`; `S`, `ST`, `STS` of orders `2`, `3`, `7` |
| `hurwitzUnitsEquivSL3` | the `24` Hurwitz units `≃* SL(2, 𝔽₃)` by reduction mod `3` |
| `hurwitzUnitsModCenterEquiv` | `𝒪^× ⧸ Z(𝒪^×) ≃* A₄` |

The isomorphisms are a surjection and a count: the relations `S² = −1`, `(ST)³ = −1` and
`(STS)^N = ±1` are finite checks in `SL(2, ℤ/N)`; `S` and `T` generate `SL(2, ℤ)`
(`SpecialLinearGroup.SL2Z_generators`); TauCeti's coset enumerations give `|Δ(2, 3, N)|`
(`TriangleGroup.natCard_two_three_three/four/five`). The Hurwitz map uses `I = !![0, −1; 1, 0]`,
`J = !![1, 1; 1, −1]`, `ζ ↦ !![−1, −1; 0, −1]` mod `3`; multiplicativity on coordinates holds up
to multiples of `3` (`hurMat3_mul`), the reduced norm becomes the determinant (`det_hurMat3`), and
the kernel is trivial by a check on the `24` units. Classical: Klein, *Vorlesungen über das
Ikosaeder* (1884); Hurwitz (1896).

**The regular map.** In `euler_regularMap_Gamma` the counts `E = μ/2` and `F = μ/3` are the
triangle-incidence counts (each edge midpoint, an image of `i`, takes `4` of the `2μ` triangles;
each face centre, an image of `ρ`, takes `6`). That every image of `i` and `ρ` takes the full
number is `ε₂ = ε₃ = 0` for `Γ(N)`, proved. The images of `i` are edge midpoints of `{3, N}`, not
elliptic points of `Γ(N)`.

## 4. The valence formula as Gauss–Bonnet (`Valence.lean`)

| Theorem | Statement |
|---|---|
| `twelve_mul_weightedOrder_mem` | `12 · ord_P(f)/e_P ∈ 4ℕ + 6ℕ` |
| `weight_eq_corners` | `k = 4a + 6b + 12 · ord_∞(f)` for every nonzero level-one form |
| `modularForm_weight_two_eq_zero` | `M₂(SL(2, ℤ)) = 0` |
| `modularForm_eq_zero_of_weight_neg`, `modularForm_eq_zero_of_odd_weight` | no forms of negative or odd weight |
| `one_le_qExpansionOrderAtCusp` | a nonzero cusp form has `ord_∞ ≥ 1` |
| `cuspForm_eq_zero_of_weight_lt_twelve` | `S_k(SL(2, ℤ)) = 0` for `k < 12` |

The valence formula is TauCeti's `TauCeti.ModularForm.valence_formula_weighted`, cited. A zero at
`ρ` contributes `12/3 = 4`, a zero at `i` contributes `12/2 = 6`: the weights of nonzero forms lie
in the semigroup `⟨4, 6⟩` generated by the corner weights (those of `E₄`, `E₆`). Mathlib's
dimension formula (`Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula`) proves the same
vanishing by division by `Δ`. Classical: Serre, *A Course in Arithmetic*, VII §3.

## 5. Axioms

`#print axioms` on the 45 headline declarations (all of the theorems and equivalences named in
the tables above, including all thirteen `corners{p}`) prints `[propext, Classical.choice,
Quot.sound]` for each. No `sorry`, `axiom` or `native_decide`; `decide` is used for finite checks
in `SL(2, ℤ/N)` (`N ≤ 5`), on the `TernarySplit` weight lists, and on the `24` Hurwitz unit
coordinates.

## 6. Numerics (`corner_integers.py`)

Exact assertions: genus of `X₀(N)` equals PARI's `dim S₂(Γ₀(N))` for `N ≤ 600`; the prime closed
form for `p < 2000` and the genus-zero and genus-one primes; the number of supersingular
`j ∈ 𝔽_{p²}` (roots of the Hasse invariant) equals `(p − 1)/12 + ½[p ≡ 3 (4)] + ⅔[p ≡ 2 (3)] =
g(X₀(p)) + 1` for `5 ≤ p < 400`, with `j = 1728` supersingular iff `p ≡ 3 (4)` and `j = 0` iff
`p ≡ 2 (3)`; the `TernarySplit` weights at the thirteen levels; `|SL(2, ℤ/N)|` by brute force,
generation and corner orders in `PSL(2, ℤ/N)`, and `(V, E, F, g)` for `N = 3, …, 7`; the Hurwitz
units mod `3`; `M_k(SL(2, ℤ)) ≠ 0` iff `k ∈ ⟨4, 6⟩` for `k ≤ 60`.

## 7. Building

The modules import TauCeti modules that are not built in the shared package checkout at the
pinned revision: the closure of `TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus`
(about 355 modules), `TauCeti.GroupTheory.TriangleGroup.Polyhedral`,
`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Three`,
`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card`,
`TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Card` and
`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero` (about 370 in all),
and the 27 corpus modules of `TauTrack.MassFormula.UniformLevels`. They build without errors.
The largest resident set of a single build of this package was 5.7 GB (`ClassNumberCorners`,
which loads the thirteen `MassFormula` levels).

## 8. Open

1. **Uniform corner counts.** For every prime `p ≥ 5` and every class list: all `w_i ∈ {1, 2, 3}`,
   `#{w = 2} = [p ≡ 3 (4)]` and `#{w = 3} = [p ≡ 2 (3)]` (Eichler's embedding numbers for `ℤ[i]`
   and `ℤ[ρ]`, or Deuring's `j = 1728` and `j = 0`). With these, `corner_package` holds at every
   prime. Proved here: the congruences `corner_counts_mod` and the identity
   `card_leftClass_sub_genus`. Searched: `TauTrack/MassFormula`, `TauTrack/TernarySplit`,
   `TauTrack/S73/OptimalEmbeddings*.lean` (generic orbit–stabiliser counting of optimal
   embeddings), `TauTrack/S73/HurwitzCount.lean` (embedding counts for the Hurwitz order only),
   `TauTrack/GrossZagier/EichlerCount37.lean` (level 37); no embedding-number formula over a
   general `ClassList`. The `ClassList` structure records `card_units` but no bound on `w`.
2. **`dim S₂(Γ₀(p)) = g(X₀(p))` in general.** Proved at `p = 11` only, from
   `TauTrack.finrank_cuspForm_Γ₁₁`. Searched TauCeti for `finrank` together with `genus`: only the
   function-field statement `finrank_span_pow_mul_pow_eq_genus` (plane curves); corpus: weight-two
   dimensions at level `11` only (`finrank_cuspForm_Γ₂_ten` is weight `10`, level `2`). Riemann–Roch
   for modular curves is not available.
3. **Orbit form of the regular map.** `E` and `F` are stated as `μ/2`, `μ/3`; the equality with the
   numbers of `Γ(N)`-orbits on `SL(2, ℤ)·i` and `SL(2, ℤ)·ρ` (orbit–stabiliser with the trivial
   stabilisers `ε₂ = ε₃ = 0`) is not formalised.
4. **Level `7`.** Proved: `PSL(2, 𝔽₇)` is a quotient of `Δ(2, 3, 7)` and `{3, 7}` on `X(7)` has
   `(V, E, F, g) = (24, 84, 56, 3)`. Not formalised: the action of `PSL(2, 𝔽₇)` on `X(7)` as its
   full automorphism group (Hurwitz's bound `84(g − 1) = 168`).
