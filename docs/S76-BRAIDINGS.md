# S76: braidings from quadratic forms (6 Dec 2026)

The owner chose braidings as the next stage on 6 Dec 2026, after the review of that day
(`docs/REVIEW-2026-12-06.md`, the parity hub). This is S73-PLAN §8.5 stage 4, built as its own
roadmap row. The plan's hypothesis (H2) is that braidings are quadratic forms, with the parity
first.

- Code: `tau-track/TauTrack/Braiding/`, fifty-four files, standard axioms only. The Weil operators are our own
  (`WeilOwn.lean`, S77, 7 Dec 2026); the PaperLib copy used until then is deleted (§1c).
- Outlines: PROOF-OUTLINES "S76".
- Key facts: STRUCTURES 1.84 (braidings are quadratic forms), 1.85 (Milgram's signature is the
  central charge), 1.87 (Shimura's multiplier is the central charge of `⟨2N⟩`; every cyclic
  form is a braiding), 1.89 (the modular data of a braiding is the Weil representation), 1.90
  (the theta vector of an even lattice carries that representation), 1.94 (gluing a lattice
  is condensing its braiding), 1.97 (worked gluings: `E₈` from `D₈`, codes as glue), 1.103
  (codes and MacWilliams: the Weil `S`, `T` of `n` semions), 1.105 (the theta vector of `A(0)`
  is the semion weight function; its modular laws are MacWilliams and Gleason), 1.109 (codes
  over `ℤ/m`: complete weight enumerators as the Weil representation of `(ℤ/m)ⁿ`), 1.111
  (odd rank: `Mp₂(ℤ)` presented, its Weil representation, theta vectors of every rank and the
  `24` of `η`) and 1.113 (harmonic theta series: weight `n/2 + k`, the same Weil representation;
  the cube's `P₄`).

## 0. The objects

A *pointed* fusion category has simple objects indexed by a group `A`, with `a ⊗ b = ab`.
TauCeti encodes such a category by its symbols (`CategoryTheory/Monoidal/FSymbols/`):

- **Fusion rules.** `FusionRules.ofMul A`, with `N_{ab}^c = [ab = c]`.
- **F-symbols.** The associator, as one scalar `F^{abc}` for each triple.
  - `FSymbols.ofMul` is the trivial associator, `F = 1`.
  - The pentagon equation, read on these scalars, is the 3-cocycle condition.
- **R-symbols.** The braiding, as one scalar `R^{ab}` for each pair, subject to the two hexagons.

The braided category is the pair (F, R). In this language the Joyal–Street dictionary is a set of
statements about scalars, and Lean can check each one.

## 1. What is proved

| Lean name | Statement | File |
|---|---|---|
| `rSymbolsEquivBichar` | R-symbols over `F = 1` ≃ bicharacters `A × A → Kˣ`; forward hexagon = linear in the 2nd variable, reverse = in the 1st | `Bicharacter` |
| `QuadForm`, `QuadForm.ofBichar` | a quadratic form `q(a⁻¹) = q(a)` with bicharacter polar; `q(a) = β(a, a)`, polar `β(a, b)β(b, a)` | `Quadratic` |
| `QuadForm.map_pow`, `pow_card_eq_one` | `q(aⁿ) = q(a)^{n²}`; `q(a)^{|A|} = 1` when `|A|` is odd | `Quadratic` |
| `QuadForm.ofBichar_halfPolar` | on `|A| = 2m + 1`, `polar^{m+1}` is a bicharacter with diagonal `q` | `Quadratic` |
| `QuadForm.halfPolar_ofBichar` | a symmetric bicharacter on an odd group is `polar^{m+1}` of its diagonal | `Quadratic` |
| `quadForm`, `quadForm_polar_apply` | the self-braiding `a ↦ R^{aa}`; its polar is the double braiding `R^{ab}R^{ba}` | `Classification` |
| `exists_quadForm_eq` | every quadratic form on an odd-order group is a self-braiding over `F = 1` | `Classification` |
| `gaugeEquiv_iff` | odd order: two braidings over `F = 1` are gauge equivalent iff their quadratic forms agree | `Classification` |
| `diagHom`, `diagHom_sq` | a symmetric braiding over `F = 1` has a self-braiding that is a character of order ≤ 2 | `Quadratic` |
| `parity`, `superVec`, `diagHom_parity` | `ℤ/2` with `R^{ab} = (−1)^{ab}`: super vector spaces; symmetric; self-braiding `(−1)^F` | `Parity` |
| `R_ne_of_sq_eq_neg_one` | over `F = 1`, an element of order two never braids with itself by `√−1` | `Parity` |
| `ofCocycle`, `ofAbelianCocycle` | F-symbols from any normalised 3-cocycle; R-symbols from an abelian 3-cocycle `(ω, c)` | `Cocycle` |
| `AbelianCocycle.monodromy_mul_right` | for any associator, the double braiding is a bicharacter | `Cocycle` |
| `AbelianCocycle.sq_self` | `g² = 1` ⇒ `c(g, g)² = ω(g, g, g)`: the twist squared is the associator | `Cocycle` |
| `AbelianCocycle.self_ne_of_coboundary` | a normalised coboundary `ω` forces `c(g, g) ≠ √−1` | `Cocycle` |
| `twoCocycle`, `twoBraiding` | for `ζ⁴ = 1`: `ω = ζ^{2abc}`, `c = ζ^{ab}` on `ℤ/2`, with `R^{gg} = ζ`, `F^{ggg} = ζ²` | `Semion` |
| `semion`, `semion_not_coboundary` | over `ℂ`, `ζ = i`: `F^{ggg} = −1`, `R^{gg} = i`, and its `ω` is not a normalised coboundary | `Semion` |
| `QuadForm.ofQuadraticMap` | a `ℚ/ℤ`-valued quadratic map read through a character `χ` is a `QuadForm` | `Discriminant` |
| `existsUnique_braiding_of_quadraticMap` | odd order: such a form is a self-braiding, unique up to gauge | `Discriminant` |
| `expChar`, `a2QuadForm_gen`, `a2_braiding` | `e(x) = exp(2πix)` on `ℚ/ℤ`; the `A₂` discriminant form has twist `e(1/3)`; its braiding on `ℤ/3` exists and is unique up to gauge | `Discriminant` |

## 1a. Gauss sums and Milgram (`Milgram.lean`, 6 Dec 2026, the same day)

| Lean name | Statement |
|---|---|
| `gaussSum`, `gaussSum_eq_of_gaugeEquiv` | `∑_a R^{aa}` over `F = 1`; it depends only on `q`, so it is a gauge invariant |
| `gaussSum_eq_gaussSum` | self-braiding `e(q)` for a finite quadratic module `M` ⇒ the Gauss sum is TauCeti's `M.gaussSum` |
| `gaussSum_eq_signature` | for the discriminant form of an even nondegenerate lattice `L`: `√|A_L| · e((t₊ − t₋)/8)` (TauCeti's Milgram) |
| `typeA_gaussSign` | the Gauss-sum invariant of the `Aₙ` discriminant form is `n` |
| `a2_gaussSum` | the `A₂` braiding has Gauss sum `i√3 = √3 · e(2/8)`: central charge `2` |
| `AbelianCocycle.gaussSum` | `∑_a c(a, a)` for a braiding given by an abelian cocycle |
| `semion_self` | the semion's self-braiding is `e(q)` for the `A₁` discriminant form (`ℤ/2`, `q(1) = 1/4`) |
| `semion_gaussSum`, `semion_gaussSum_eq` | the semion's Gauss sum is that of `A₁`, and equals `1 + i` |
| `semion_gaussSum_eq_signature` | it is `√2 · e(1/8)`: central charge `1` |
| `one_add_I_eq_sqrt_two_mul_expCircle` | hence `1 + i = √2 · e(1/8)`: a consistency check, since TauCeti's Milgram uses this identity (by `cos(π/4)`) in its rank-one base case |

`expChar` (in `Discriminant.lean`) is now TauCeti's `expCircle` as a hom into `ℂˣ`, so every
statement here is in TauCeti's own normalisation.

The two halves of 1.84 meet here. The semion needs the nontrivial associator, and its form is
the `A₁` discriminant form. So `A₁` (level-one `SU(2)`) is the first lattice whose braiding lives
off `F = 1`. The odd-order `A₂` braiding lives on `F = 1`.

## 1b. Cyclic groups and the rank-one lattice `⟨2N⟩` (`Cyclic`, `RankOne`, `RankOneSiegel`)

The owner chose this step after §1a. It takes the multiplier `(1 + i)√N` of the plus space
(P2 stage 4) as Milgram's sum of `⟨2N⟩`.

| Lean name | Statement |
|---|---|
| `carry`, `val_add_add_carry`, `carry_assoc` | the carry of `b + c` in `ℤ/n`; `(b + c)ᵛᵃˡ + n · carry = b + c`; carries are associative |
| `carryCocycle` | `ω(a, b, c) = ε^{a · carry(b, c)}` is a normalised 3-cocycle on `ℤ/n` when `ε^n = 1` |
| `cyclicBraiding` | `n` even, `ζ^{2n} = 1`: `c(a, b) = ζ^{ab}` is an abelian cocycle over the carry cocycle with `ε = ζ^n` |
| `cyclicBraiding_quadForm` | every quadratic form `q` on `ℤ/n`, `n` even, is the self-braiding of `cyclicBraiding` at `ζ = q(1)` |
| `rankOneModule` | TauCeti's discriminant form of `rankOne (2N)`: `ℤ/2N`, `q(μ) = μ²/4N` |
| `rankOneModule_gaussSum_eq_signature` | its Gauss sum is `√(2N) · e(1/8)` (TauCeti's `gaussSign_discriminantQuadraticModule_rankOne`) |
| `rankOneModule_gaussSum_eq_sum` | it is `∑_{μ mod 2N} e(μ²/4N)` |
| `rankOneModule_gaussSum_eq_sqrt_mul_semion`, `rankOneModule_gaussSum_eq` | it is `√N` times the semion's, `(1 + i)√N` |
| `not_exists_braiding_rankOneModule` | no braiding over `F = 1` has the form of `⟨2N⟩`, for any `N ≥ 1` |
| `rankOneBraiding`, `rankOneBraiding_self` | `cyclicBraiding` at `ζ = e(1/4N)`: self-braiding `e(μ²/4N)`, associator `(−1)^{a · carry(b, c)}` |
| `rankOneBraiding_gaussSum`, `rankOneBraiding_gaussSum_eq_signature` | its Gauss sum is that of `⟨2N⟩`: central charge `1` |
| `gauss4N_one_eq_gaussSum`, `gauss4N_one_eq_signature` | the plus-space sum `gauss4N N 1` is the Gauss sum of `⟨2N⟩`, `√(2N) · e(1/8)` |
| `gauss4N_one_of_milgram`, `rankOneBraiding_gaussSum_eq_gauss4N` | `gauss4N_one` from Milgram; `gauss4N N 1` is the Gauss sum of the braiding |

So the eighth root of unity `e(1/8)` in Shimura's multiplier at `γ = (−1 0; 4N −1)` is the
central charge of the braiding of `⟨2N⟩`. The braiding needs the carry associator for every
`N`, not only for the semion.

**A correction about `gauss4N_one`.** TauCeti evaluates the same sum by Landsberg–Schaar
(`TauCeti.sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul`, `ModularForms/JacobiTheta/
GaussSum.lean`, added upstream 30 Nov 2026, at our pin since the bump of 2 Dec). Our
`gauss4N_one` (5 Dec, P2 stage 4) re-proved it from Shimura's multiplier without citing it. The
docstring of `gauss4N_one` now credits TauCeti. The public copy in `morley-smith-formal` still
has the old docstring until the next promotion.

**Gauge equivalence.** `GaugeEquiv Q Q'` means that `R'^{ab} = u(b, a) R^{ab} u(a, b)⁻¹` for a
bicharacter `u`. The identity functor with tensor structure `u` is then a braided monoidal
equivalence, because a bicharacter is a 2-cocycle and so keeps `F = 1`. For the backward direction
of `gaugeEquiv_iff`, put `γ = β′/β`. Then `γ` is alternating, and `u = γ^{−(m+1)}` gives
`u(b, a)/u(a, b) = γ^{2m+2} = γ`.

## 1c. Modular data and the Weil representation (`Twist`, `Weil`, `RankOneJacobi`)

The owner chose this step after §1b. Until 7 Dec 2026 the Weil operators and their relations were a
copy of PaperLib's `LinearAlgebra/FiniteBilinearModule/WeilOperator.lean` (commit `91adefe`, Apache
2.0). Since S77 they are our own construction, `Braiding/WeilOwn.lean`, with the same API shape
(credited to PaperLib) and our own proofs: `weilT` and `chargeConj` as diagonal and permutation
operators, `weilFourier` as the matrix of the pairing, `S² = C` from TauCeti's character sum
`sum_expCircle`, and `(ST)³ = e(σ/8)·C` by completing the square (`T𝓕T𝓕T = G·𝓕`) and TauCeti's
`gaussSum_eq`. A check that imported both showed the operators agree as linear maps. The copy is
deleted; the names below are `WeilOwn`'s, written `weilT A` where the copy wrote `A.weilT`.

| Lean name | Statement |
|---|---|
| `AbelianCocycle.c_one_left`, `AbelianCocycle.self_mul` | `c(1, b) = 1`; `c(ab, ab) = c(a, a) c(b, b) · c(a, b) c(b, a)` for every associator |
| `AbelianCocycle.monodromy`, `AbelianCocycle.quadForm` | the monodromy `c(a, b) c(b, a)` as a bicharacter; the twist `c(a, a)` as a `QuadForm` with that polar |
| `weilT`, `weilS`, `chargeConj` (PaperLib) | `T = e(Q)`, `S = |A|^{−1/2} Σ e(−b(x, y))`, `C f(x) = f(−x)`; `S² = C`, `(ST)³ = e(σ/8) C` |
| `modularT`, `modularS`, `chargeConjMatrix` | the T-matrix `diag q(a)`, the S-matrix `|A|^{−1/2} polar(a, b)⁻¹`, charge conjugation |
| `toLinAlgEquiv'_modularT`, `toLinAlgEquiv'_modularS` | for `q = e(Q)` the matrices are PaperLib's `weilT`, `weilS` |
| `modularS_mul_self`, `chargeConjMatrix_mul_modularS_mul_self` | `S² = C` and `S⁻¹ = CS`, `Q` nondegenerate |
| `modularS_mul_modularT_pow_three_eq_gaussSign`, `modularS_mul_modularT_pow_three` | `(ST)³ = e(σ/8) C = (Σ_a q(a) / √|A|) · C` |
| `braiding_modular` | a braiding over `F = 1` with twist `e(Q)`: `S² = C`, `(ST)³ = (gaussSum Q / √|A|) · C` |
| `braiding_modularS_mul_modularT_pow_three` | the discriminant form of an even lattice: `(ST)³ = e((t₊ − t₋)/8) · C` |
| `semion_twist`, `semion_modular` | the semion's twist is TauCeti's `zmodStandard 2` (`A₁`); `S² = C`, `(ST)³ = e(1/8) · C` |
| `rankOneBraiding_twist`, `rankOneBraiding_modular` | the `⟨2N⟩` braiding's twist is `zmodStandard (2N)`; `S² = C`, `(ST)³ = e(1/8) · C` |
| `zFourier_eq_modularS`, `CompData.sLaw_iff_modularS` | the plus-space Fourier transform is `√(2N) · S⁻¹`; the theta components of a Jacobi form satisfy `F(−1/τ) = √(2N) C_k(τ) · S⁻¹ F(τ)` |
| `CompData.modularT_mulVec_comp_add_one`, `CompData.modularS_mulVec_comp_neg_inv` | `T F(τ + 1) = F(τ)` and `S F(−1/τ) = √(2N) C_k(τ) F(τ)`: the components transform by `T⁻¹` and `S⁻¹` |

The S-matrix uses the inverse monodromy. This is Kitaev's normalisation, and it matches PaperLib's
kernel `e(−b)`. The anomaly of the modular relation is the Gauss sum of the twists over its
modulus `√|A|`, which §1a identified with `e(c/8)`. So the central charge enters `(ST)³` as it
entered the Gauss sum, and the semion and `⟨2N⟩` show this over nontrivial associators.

The theta components carry `S⁻¹`, with kernel `e(+μν/2N)`. STRUCTURES 1.43 had found this
`S`-matrix from `Γ₀(4N)` and noted that the representation was never built. Its `S` is now the
`S` of the `⟨2N⟩` braiding, and its `T` is the braiding's twist. The components transform by
`T⁻¹` and `S⁻¹` on the generators; since `S` is symmetric and unitary and `T` is diagonal and
unitary, these are the complex conjugates `T̄`, `S̄`: the dual Weil representation.

Not copied: PaperLib's `WeilRep.lean`, the representation `weilRep` of `Mp₂(ℤ)` with its
descent to `SL₂(ℤ)` when `4σ = 0` and its tensor products. It needs PaperLib's metaplectic group
(`NumberTheory/Modular/Metaplectic.lean`, 1037 lines, importing braid-group, half-integral-form and
Fuchsian files). §1i builds `Mp₂(ℤ)` and its Weil representation ourselves instead, from TauCeti's
presentation of `SL(2, ℤ)`.

## 1d. Lattice theta series (`LatticeTheta`)

The owner chose this step after §1c, as the link from the braidings to the theta series of the
corpus. TauCeti's theta laws for a lattice `L` live on `ZLattice.DiscriminantGroup L = L^∨ ⧸ L`.
Their phases are defined through TauCeti's rational model
(`Algebra/Module/ZLattice/RationalModel.lean`): `ratModel` is `L` as an `IntegralLattice` on
`ℚ ⊗ L`, and `ratModelDiscriminantGroupEquiv` identifies `A_L` with its discriminant group. So the
finite quadratic module of `L` is the rational model's `discriminantQuadraticModule`, and the
phases agree by definition.

| Lean name | Statement |
|---|---|
| `latticeModule`, `latticeEquiv` | the finite quadratic module of an even lattice `L` (the rational model's discriminant module) and `A_L ≃+` its carrier |
| `discriminantQuadraticChar_eq`, `discriminantPairingChar_eq` | TauCeti's phases `e(q_L)`, `e(b_L)` are `e` of its quadratic map and pairing (`rfl`) |
| `isNondegenerate_latticeModule`, `natCard_latticeModule` | it is nondegenerate, with `|A_L|` elements |
| `thetaVec`, `thetaVec_zero`, `thetaVec_neg` | the theta vector `Θ_L = (θ_a)_{a ∈ A_L}`; `θ_0 = thetaSeries L`; `θ_{−a} = θ_a` |
| `thetaVec_one_vadd`, `thetaVec_S_smul` | `Θ_L(τ + 1) = T Θ_L(τ)` and `Θ_L(−1/τ) = (−i)^k τ^k · S Θ_L(τ)` for PaperLib's `weilT`, `weilS`, `dim E = 2k` |
| `thetaVec_modularT`, `thetaVec_modularS` | the same laws with the T- and S-matrices of any braiding whose twist is `e(q_L)` |
| `latticeModule_modular` | for such a braiding, `S² = C` and `(ST)³ = i^k · C` |

TauCeti's `S`-law (`ZLattice.IsIntegral.thetaCoset_S_smul`) has the kernel `e(+b_L)` over the
covolume. The covolume is `√|A_L|`, and `θ_{−a} = θ_a` turns the kernel into the `e(−b_L)` of the
Weil `S`. So the theta vector carries `S` and `T` themselves, while the plus-space components of
§1c carry `S⁻¹` and `T⁻¹`. This is the pattern of a theta decomposition: the theta functions
transform by a representation and the coefficients by its dual, so that `Σ_μ h_μ θ_μ` is
invariant. The file covers even rank `2k` only; odd rank, with `Mp₂(ℤ)`, is §1i. `⟨2N⟩` has rank
one, so pairing the two needs half-integral `k` (§6).

The anomaly `i^k = e(2k/8)` comes from TauCeti's analytic Milgram formula
(`ZLattice.IsEven.sum_discriminantQuadraticChar`, from theta reciprocity), not from the finite
route of §1a. So the central charge `2k` mod 8 is read off the theta series.

Every `ZLattice.thetaSeries` of an even lattice in the corpus is the `0`-component of a theta
vector. The files that use `ZLattice.thetaSeries` are `S56/HalfPlaneLifts` (`E₈`, `A₂`),
`S52/Theta37` and `S52/Cusp37` (level 37), `ElevenFive/Theta` (`L11`), `Hub/CodeTheta` (code
lattices, `E₈` from the Hamming code), `Hub/K12Theta` (the Eisenstein lattice of `K₁₂`), and the
even unimodular lattices of `Dedekind/ThetaLFunction`, `S47/LatticeCongruence` and
`Siegel/Examples`. For a unimodular lattice `A_L = 0`, the vector has one component, and the laws
are the usual modularity.

## 1e. Gluing and condensation (`Condensation`, `Gluing`)

The owner chose this step after §1d. An even overlattice `M ⊇ L` corresponds to an isotropic
subgroup `H = M/L` of `A_L`, and its discriminant form is `H^⊥/H` (Nikulin; TauCeti proves both
on the rational side, `IntegralLattice/Overlattice/`). In anyon language, `H` is a set of bosons,
and `H^⊥/H` is the theory after condensing them. The condensation map
`R : ℂ[A] → ℂ[H^⊥/H]` sums over the fibres `x + H` of `H^⊥ → H^⊥/H`. It is `isotropicRes`
(`WeilOwn.lean`, a sum over each fibre; PaperLib's version picked a representative). The
intertwining theorems below are proved by our own argument.

| Lean name | Statement |
|---|---|
| `quadratic_add_of_mem_orthogonalComplement` | `q(x + h) = q(x)` for `x ∈ H^⊥`, `h ∈ H` |
| `sum_expCircle_pairing_of_mem`, `sum_expCircle_pairing_of_not_mem` | `Σ_{h ∈ H} e(−b(h, y))` is `|H|` for `y ∈ H^⊥` and `0` otherwise |
| `sum_fiber_eq_isotropicRes` | the sum over the fibre above `γ` is `R g γ` |
| `isotropicRes_comp_weilT`, `isotropicRes_comp_weilS` | `R T_A = T_B R`; `R S_A = S_B R` for nondegenerate `A`, `B = H^⊥/H` |
| `modularT_mulVec_isotropicRes`, `modularS_mulVec_isotropicRes` | the same for the T- and S-matrices of braidings with twists `e(q_A)`, `e(q_B)` |
| `condensed_modularS_mul_modularT_pow_three` | `(S_B T_B)³ = e(σ_A/8) · C_B`: condensation keeps the anomaly (TauCeti's `gaussSign_orthogonalQuotient`) |
| `glueHom`, `glueSubgroup`, `glueOf` | the class map `M → A_L` and `H = M/L` |
| `isIsotropic_glueSubgroup`, `mem_orthogonalComplement_glueSubgroup` | `H` is isotropic when `M` is even; classes of `M^∨` lie in `H^⊥` |
| `glueQuotMap_bijective` | `M/L ≅ H` |
| `thetaCoset_eq_sum_glueSubgroup`, `thetaSeries_eq_sum_glueSubgroup` | `θ_{x+M} = Σ_{h ∈ H} θ_{[x]+h}` for `x ∈ L^∨`; `Θ_M = Σ_{h ∈ H} θ_h` |
| `isotropicRes_thetaVec_mk` | `θ_{x+M} = (R Θ_L)([x])` for `x ∈ L^∨ ∩ M^∨` |
| `isotropicRes_thetaVec_one_vadd`, `isotropicRes_thetaVec_S_smul` | `R Θ_L(τ + 1) = T_B R Θ_L(τ)` and `R Θ_L(−1/τ) = (−i)^k τ^k · S_B R Θ_L(τ)` |

The proof of `R S_A = S_B R` has three steps:
- Write `(R S_A g)(x) = |A|^{−1/2} Σ_y g(y) Σ_{h ∈ H} e(−b(x + h, y))`.
- The inner sum is `|H| e(−b(x, y))` for `y ∈ H^⊥` and `0` otherwise. The second case is the
  translation trick: the sum is fixed by multiplying with `e(−b(h₀, y)) ≠ 1`.
- What remains is a sum over `H^⊥`. Its fibres give `S_B R g`, and `|A| = |H^⊥/H| · |H|²` matches
  the normalisations.

`T` needs only `q(x + h) = q(x)`.

On the lattice side, the coset `x + M` splits into the cosets `x + m + L`, `m ∈ M/L` (TauCeti's
`hasSum_thetaCoset_add_out`). The map `M/L → A_L` is a bijection onto `H`, so the overlattice's
theta series are the orbit sums of `Θ_L`. The `S`- and `T`-laws of `L` (§1d) then pass through `R`
to the condensed vector.

Not done: transporting TauCeti's rational isometry `A_M ≅ H^⊥/H`
(`discriminantOrthogonalQuotientIsometry`) to `latticeModule hM`, which would identify `R Θ_L`
with `Θ_M` component by component. Worked examples are in §1f.

## 1f. Worked gluings (`WorkedGluing`)

The owner asked for worked gluings after §1e. TauCeti builds both families as rational lattices on
`ℚⁿ`, the sublattice and the overlattice with the same form, and proves the rational side: the
spinor subgroup of `A_{Dₙ}` is isotropic and Lagrangian for `8 ∣ n`
(`isLagrangian_checkerboardSpinorSubgroup`), and the discriminant module of `A(0) = m ℤ^ι` is
`(ℤ/m)^ι` with the Euclidean weight form (`ConstructionA.discriminantQuadraticIsometry`). TauCeti
gets `Θ_{D₁₆⁺} = E₄²` from the uniqueness of rank-16 even unimodular theta series, not by gluing.
Here the theta side is run through `thetaSeries_eq_sum_glueSubgroup`.

| Lean name | Statement |
|---|---|
| `realModelSub` | a sublattice `K` of the carrier of a rational lattice `M`, in the real model space of `M` |
| `discreteTopology_realModelSub`, `isZLattice_realModelSub`, `isEven_realModelSub` | discrete; full when `d • M ⊆ K`, `d ≠ 0`; even when `M` is |
| `glueHom_eq_zero_iff` | the class of `m ∈ M` in `A_L` vanishes iff `m ∈ L` |
| `mem_glueSubgroup_dn`, `spinorGlue_ne_zero` | the glue subgroup of `Dₙ ⊂ Dₙ⁺` is `{0, [s]}`, `s = (½, …, ½)`, and `[s] ≠ 0` (`8 ∣ n`, `n > 0`) |
| `thetaSeries_dnPlus` | `Θ_{Dₙ⁺} = Θ_{Dₙ} + θ_{s + Dₙ}` |
| `E₄_eq_d8`, `E₄_sq_eq_d16` | `E₄ = Θ_{D₈} + θ_{s + D₈}`; `E₄² = Θ_{D₁₆} + θ_{s + D₁₆}` |
| `codeGlue_injective`, `exists_codeGlue_eq` | for an additive code `C ⊆ (ℤ/m)^ι` with `A(C)` even, the glue classes of `A(0) ⊂ A(C)` are the classes of the codewords, one each |
| `thetaSeries_codeLattice` | `Θ_{A(C)} = Σ_{c ∈ C} θ_{c̃ + A(0)}`, `c̃ = (val cᵢ)ᵢ` |
| `E₄_eq_hamming8_glue` | `E₄ = Σ_{c ∈ H₈} θ_{c̃ + 2ℤ⁸}` (`A(H₈)` is `Hub/CodeTheta`'s `e8Hamming`) |

The proofs:
- *The bridge.* Both lattices live in the real model space of the overlattice: the sublattice is
  the image of its carrier under `x ↦ 1 ⊗ x`. It is discrete as a subgroup of the overlattice's
  real model, and full because each `1 ⊗ x` is `d⁻¹ (1 ⊗ dx)`.
- *Spinor glue.* An element of `Dₙ⁺` is `x` with `x ∈ Dₙ` (class `0`) or `x − s ∈ Dₙ` (class
  `[s]`). `[s] ≠ 0` because `s` has coordinate `½`. The sum over a two-element group has two
  terms. The rank-8 and rank-16 cases add TauCeti's `thetaSeries_eq_E₄` and
  `thetaSeries_realModel_checkerboardPlusLattice_sixteen`.
- *Code glue.* Every vector of `A(C)` is `c̃ + m z` with `c ∈ C` (TauCeti's
  `exists_eq_val_add_mul`), so its class is that of `c̃`. Two lifts have the same class iff
  `c̃ − c̃' ∈ m ℤ^ι`, iff `c = c'`. The sum over the glue subgroup becomes a sum over the code
  (`Finset.sum_bij`).

Not done: the identification of these glue subgroups with TauCeti's `checkerboardSpinorSubgroup`
and with `C ⊆ (ℤ/m)^ι` through `ratModelDiscriminantGroupEquiv`; the condensed vector
`R Θ_{Dₙ}` at `B = H^⊥/H = 0`; and `K₁₂ ⊕ K₁₂ ⊂ Λ₂₄`. The coset values
`θ_{c̃ + 2ℤⁿ} = A^{n − wt c} B^{wt c}` are done in §1g.

## 1g. Codes and MacWilliams (`CodeMacWilliams`)

The owner asked for codes and MacWilliams after §1f. At `m = 2` the discriminant module of
`A(0) = √2 ℤⁿ` is `n` semions: `(ℤ/2)^ι` with `q(a) = wt(a)/4` (TauCeti's `coordinatePower` and
`coordinatePower_zmodStandard_two_quadratic`). A binary code is a subgroup, isotropic iff doubly
even, Lagrangian iff also self-dual (TauCeti). Here the Weil operators of `n` semions are computed
on the weight functions `g_{X,Y}(a) = X^{n − wt a} Y^{wt a}`, and the theta side is joined to them.

| Lean name | Statement |
|---|---|
| `sum_weilS_subgroup` | Poisson over any subgroup: `Σ_{h ∈ H} (S g)(h) = |A|^{−1/2} |H| Σ_{y ∈ H^⊥} g(y)` |
| `weilS_wordWeight` | `S g_{X,Y} = 2^{−n/2} g_{X+Y, X−Y}`: per coordinate the Hadamard matrix |
| `weilT_wordWeight` | `T g_{X,Y} = g_{X, iY}`: per coordinate `diag(1, i)` |
| `sum_wordWeight_add_sub` | MacWilliams for every binary code: `Σ_{c ∈ C} g_{X+Y, X−Y}(c) = |C| Σ_{y ∈ C^⊥} g_{X,Y}(y)` |
| `card_mul_card_orthogonalComplement_semions` | `|C| |C^⊥| = 2^n`, MacWilliams at `X = Y = 1` |
| `sum_wordWeight_gleasonS`, `sum_wordWeight_gleasonT` | Gleason: `W_C` invariant under `(X, Y) ↦ ((X+Y)/√2, (X−Y)/√2)` for self-dual `C`, under `Y ↦ iY` for doubly even `C` |
| `gaussSign_semions` | the central charge of `n` semions is `n mod 8` |
| `eight_dvd_card_of_lagrangian` | a doubly even self-dual code has `8 ∣ n` |
| `thetaCoset_codeZero`, `thetaCoset_codeZero_eq_wordWeight` | `θ_{c̃ + A(0)} = Π_i θ_{c_i} = θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}` |
| `thetaSeries_codeLattice_eq_wordWeight` | `Θ_{A(C)} = Σ_{c ∈ C} g_{θ₃(2τ), θ₂(2τ)}(c)`, by the glue route of §1f |

The proofs:
- *Poisson.* Swap the sums. The inner sum `Σ_{h ∈ H} e(−⟨h, y⟩)` is `|H|` on `H^⊥` and `0` off it
  (§1e's character orthogonality). No isotropy is needed. For isotropic `H` the identity is the
  `0`-row of `R S_A = S_B R` (§1e): `R(S g)(0) = Σ_H S g`, and `S_B(R g)(0)` is
  `|B|^{−1/2} Σ_{H^⊥} g` with `|B| = |A|/|H|²`.
- *`S` on weight functions.* The character `e(−⟨a, b⟩) = Π_i (−1)^{a_i b_i}` factors over the
  coordinates, and so does `g_{X,Y}`. The sum over `b ∈ (ℤ/2)^ι` is a product of two-term sums
  (`Fintype.prod_sum`): `X + Y` when `a_i = 0`, `X − Y` when `a_i = 1`.
- *`T`.* `e(q(a)) = e(wt a/4) = i^{wt a}`, absorbed into `Y^{wt a}`.
- *MacWilliams.* Poisson with `g = g_{X,Y}` and the formula for `S`; cancel `2^{−n/2}`.
- *Gleason.* `g_{tX,tY} = tⁿ g_{X,Y}`; at `t = 1/√2` the factor `2^{−n/2} |C|` is `1` because
  `|C|² = 2^n`. For `T`: `i^{wt c} = 1` when `4 ∣ wt c`.
- *Central charge.* TauCeti's `gaussSign_pi` and `gaussSign_zmodStandard_two` (one semion has
  `c = 1`) give `n mod 8`; a metabolic module has invariant `0`
  (`gaussSign_eq_zero_of_isMetabolic`). In the language of §1e: condensing a Lagrangian leaves
  the trivial theory, and condensation keeps the anomaly.
- *Coset values.* The coset `c̃ + A(0)` is the set of integer vectors `x` with `x ≡ c (2)`,
  placed in the real model space (`cosetEquiv`, a bijection by injectivity of `x ↦ 1 ⊗ x`). The
  norm is `Σ x_i²/2` (TauCeti's `integralLattice_norm_intCast`), so the term factors, and
  `Hub/CodeTheta`'s `tsum_code_factor` on the one-word code `{c}` gives `Π_i θ_{c_i}`.

TauCeti proves MacWilliams over finite fields and rings by character sums, both of Gleason's
invariances as polynomial identities, and `8 ∣ n` from them (§5). The recomputations here are
calibration; what is ours is the route: the coding identities are the modular data of the braiding
of `n` semions, and Construction A is its condensation.

**Joined to the theta vector (same day, owner's "Yes, join them").** The module of §1d's theta
vector of `A(0)` is identified with `n` semions, so the two halves above are one statement: the
theta vector of `A(0)` is the weight function, and its modular laws are MacWilliams' and Gleason's
substitutions.

| Lean name | Statement |
|---|---|
| `Isometry.pairing_apply`, `weilS_isometry_apply`, `weilT_isometry_apply` | an isometry preserves the pairing; `(S_B g)(e a) = S_A(g ∘ e)(a)`, the same for `T` |
| `aZero`, `isEven_aZero` | `A(0)` as TauCeti's `zeroLattice 2 ι` in its real model space; even |
| `semionsIsometry` | `semions ι ≅ latticeModule` of `A(0)`, as finite quadratic modules |
| `thetaVec_semionsIsometry` | `Θ_{A(0)}(τ)(c) = θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}` for every `c ∈ (ℤ/2)^ι` |
| `wordWeight_cosetTheta_one_vadd` | the `T`-law in semion form: `g_{A,B}(τ + 1) = g_{A, iB}(τ)` |
| `wordWeight_cosetTheta_S_smul` | the `S`-law in semion form, `n = 2k`: `g_{A,B}(−1/τ) = (−i)^k τ^k 2^{−n/2} g_{A+B, A−B}(τ)` |
| `cosetTheta_S_smul_two` | at `n = 2`: `A(−1/τ)² = (−iτ/2)(A + B)²`, `A(−1/τ)B(−1/τ) = (−iτ/2)(A² − B²)`, `B(−1/τ)² = (−iτ/2)(A − B)²` |
| `sum_wordWeight_cosetTheta_S_smul`, `sum_wordWeight_cosetTheta_one_vadd` | condensed along a self-dual (resp. doubly even) code, the `S`-law (resp. `T`-law) closes by Gleason |
| `thetaSeries_codeLattice_S_smul`, `thetaSeries_codeLattice_one_vadd` | `Θ_{A(C)}(−1/τ) = (−i)^k τ^k Θ_{A(C)}(τ)` for Type II `C`, `Θ_{A(C)}(τ + 1) = Θ_{A(C)}(τ)` for doubly even `C`, from the coding side |
| `mem_orthogonalComplement_hamming8`, `thetaSeries_hamming8_S_smul` | witness: `H₈ = H₈^⊥`, and `Θ_{E₈}(−1/τ) = τ⁴ Θ_{E₈}(τ)` by this route |

The proofs:
- *The isometry.* TauCeti's `ConstructionA.discriminantQuadraticIsometry 2 ι` (reduction mod 2 of
  the integer coordinates of `A(0)^∨ = ℤ^ι`), inverted, then
  `(ratModelRealModelIsometry).discriminantQuadraticIsometry` (the rational model of the real
  model of `A(0)` is isometric to `A(0)`). The target is `latticeModule` of the real model by
  definition.
- *Its classes.* Through `ratModelDiscriminantGroupEquiv_realModelDiscriminantGroupEquiv`, the
  class of `c` is `[1 ⊗ c̃]` (`discriminantEquiv_symm_intCast`, `realModelDiscriminantGroupEquiv_mk`,
  `coe_realModelDualEquiv`), so the theta vector at `c` is the coset value of §1g.
- *Naturality.* `B.pairing (e x)(e y) = A.pairing x y` from the polar form and
  `e(x + y) = e x + e y`; reindex the Weil sum by `e`.
- *The laws.* Evaluate §1d's `thetaVec_one_vadd` and `thetaVec_S_smul` (with
  `finrank = n = 2k`) at `e c`, move the operator to `semions ι` by naturality, and apply
  `weilT_wordWeight`, `weilS_wordWeight`. For `n = 2` read off the entries `c = 0, (0,1), (1,1)`.
- *Condensed.* Sum over `C`; homogeneity turns `2^{−n/2} g_{A+B,A−B}` into
  `g_{(A+B)/√2, (A−B)/√2}`, and Gleason's `S`-invariance (`|C|² = 2^n`) returns `Σ_C g_{A,B}`.
  `Θ_{A(C)} = Σ_C g_{A,B}` (§1g) turns this into the law for `Θ_{A(C)}`.

Odd `n` (half-integral weight, `Mp₂(ℤ)`) is §1i: `wordWeight_cosetTheta_S_smul_cpow` is the
`S`-law above in every length. Codes over `ℤ/m` for even `m` are §1h.

## 1h. Codes over `ℤ/m` (`CodeCyclic`)

Owner's choice after §1g ("Codes over ℤ/m", 6 Dec 2026). For even `m`, TauCeti's
`zmodStandard m` is `ℤ/m` with `q(x) = x²/2m` and `b(x, y) = xy/m`. Its coordinate power
`cyclicPower m ι` is the discriminant module of `A(0) = √m ℤ^ι`, and `n` semions are the case
`m = 2`, by `rfl`. Everything in §1g goes through with the complete weight function in place of the
Hamming one: the letter function `X : ℤ/m → ℂ` replaces the pair `(A, B)`, and the Fourier
transform on `ℤ/m` replaces the Hadamard matrix.

| Lean name | Statement |
|---|---|
| `cyclicPower`, `cyclicPower_two` | `(ℤ/m)^ι` with `q(a) = Σ a_i²/2m`; at `m = 2` it is `semions ι` |
| `completeWeight`, `wordWeight_eq_completeWeight` | `cwe_X(a) = Π_i X(a_i)`; the binary weight function is the case `X = (A, B)` |
| `zmodFourier`, `weilS_completeWeight` | `S cwe_X = m^{−n/2} cwe_{X̂}`, `X̂(s) = Σ_t e(−st/m) X(t)` |
| `weilT_completeWeight` | `T cwe_X = cwe_{e(q)X}`, `e(q(t)) = e(t²/2m)` |
| `sum_completeWeight_fourier` | MacWilliams for complete weight enumerators: `Σ_{c ∈ C} cwe_{X̂}(c) = \|C\| Σ_{y ∈ C^⊥} cwe_X(y)`, any code |
| `card_mul_card_orthogonalComplement_cyclic` | `\|C\| \|C^⊥\| = mⁿ` (TauCeti) |
| `sum_completeWeight_gleasonS`, `sum_completeWeight_gleasonT` | Gleason over `ℤ/m`: invariance under `X ↦ m^{−1/2} X̂` for self-dual `C`, under `X ↦ e(q)X` when `q = 0` on `C` |
| `gaussSign_cyclicPower`, `eight_dvd_card_of_lagrangian_cyclic` | the central charge of `(ℤ/m)^ι` is `n` for every even `m`; a Type II code over `ℤ/m` has `8 ∣ n` |
| `cyclicTheta`, `cyclicTheta_two` | `θ_{m,a}(τ) = Σ_{p ≡ a (m)} e^{πiτp²/m}`; at `m = 2`, `θ₃(2τ)` and `θ₂(2τ)` |
| `thetaCoset_codeZero_zmod`, `thetaSeries_codeLattice_eq_completeWeight` | `θ_{c̃ + A(0)} = Π_i θ_{m,c_i}`; `Θ_{A_m(C)} = Σ_{c ∈ C} Π_i θ_{m,c_i}` |
| `cyclicIsometry`, `thetaVec_cyclicIsometry` | `(ℤ/m)^ι ≅ latticeModule` of `A(0)`; the theta vector is `cwe` at `θ_{m,•}(τ)` on every class |
| `completeWeight_cyclicTheta_one_vadd` | the `T`-law letter by letter: `θ_{m,a}(τ + 1) = e(a²/2m) θ_{m,a}(τ)` inside `cwe` |
| `completeWeight_cyclicTheta_S_smul` | the `S`-law, `n = 2k`: `cwe_{θ(−1/τ)} = (−i)^k τ^k m^{−n/2} cwe_{θ̂(τ)}` |
| `cyclicTheta_S_smul_mul` | at `n = 2`: `θ_a(−1/τ) θ_b(−1/τ) = (−iτ/m) θ̂_a(τ) θ̂_b(τ)` |
| `thetaSeries_codeLattice_S_smul_cyclic`, `thetaSeries_codeLattice_one_vadd_cyclic` | for `C` self-dual with `A_m(C)` even, `n = 2k`: `Θ(−1/τ) = (−i)^k τ^k Θ(τ)`; `Θ(τ + 1) = Θ(τ)` when `A_m(C)` is even |
| `klemm`, `klemm_le_euclideanDual`, `mem_orthogonalComplement_klemm` | witness: Klemm's `K_ι ⊂ (ℤ/4)^ι` (one parity, sum `0`) is self-dual for `4 ∣ n` |
| `isUnimodular_klemm`, `isEven_klemm`, `thetaSeries_klemm_S_smul` | `A₄(K_ι)` is unimodular, even for `8 ∣ n`, and `Θ(−1/τ) = τ^{n/2} Θ(τ)` |

The proofs:
- *Fourier letter by letter.* The pairing character of `(ℤ/m)^ι` is a product over the
  coordinates, and `Σ_b Π_i = Π_i Σ_t` (`Fintype.prod_sum`), as for semions.
- *MacWilliams, Gleason.* §1g's Poisson over a subgroup, unchanged. Gleason's `S`-invariance uses
  homogeneity and `|C|² = mⁿ`, from TauCeti's `|H| |H^⊥| = |A|` for nondegenerate modules (for
  semions §1g read this off MacWilliams at `X = Y = 1`).
- *Central charge.* TauCeti's reduction isometry carries the Gauss sign of `(ℤ/m)^ι` to that of
  the discriminant module of `A(0)`, and TauCeti's Milgram gives `t₊ − t₋ = n` for the positive
  definite rank-`n` lattice. For `m = 2`, §1g used the product formula instead.
- *Theta side.* §1g's proofs with `m` for `2`: the coset `c̃ + A(0)` is the integer vectors
  `≡ c` mod `m`, of norm `Σ x_i²/m`, and `Hub.tsum_code_factor` splits the sum. For the `T`-law,
  TauCeti's `isEven_integralLattice_iff_isIsotropic` gives `q = 0` on `C` from evenness, so no
  separate "doubly even" hypothesis is needed.
- *Klemm.* `x ⬝ y = x_j Σ y + y_j (Σ x − n x_j) + Σ (x_i − x_j)(y_i − y_j)`, and a product of two
  elements of `{0, 2}` vanishes mod `4`. Self-dual: test vectors `2(e_i + e_j)` and `(1, …, 1)`.
  Even: on a word of even parity `val² ≡ 2 val` mod `8` and `Σ val ≡ 0` mod `4`; on a word of odd
  parity `val² ≡ 1` mod `8` and `8 ∣ n` (each pointwise fact a `decide` over `ℤ/4`).

Not done: odd `m` (TauCeti's quadratic map on `ℤ/m` needs `m` even; for odd `m` the refinement
is `q(x) = 2⁻¹x²/m`, and the lattice is no longer `√m ℤ^ι`, for example `A₂` at `m = 3`);
`A₄(K_n) = D_n⁺` (classical; it would join §1f); the symmetrised (Lee) enumerators and the Gray
map; Gleason's theorem for Type II codes over `ℤ/4` (the invariant ring of the group generated
by `S`, `T` on `ℂ[ℤ/4]`).

## 1i. Odd rank and `Mp₂(ℤ)` (`Metaplectic`, `MetaplecticExamples`)

Owner's choice after §1h (6 Dec 2026): odd rank, to help the Navier–Stokes probe of S73, whose
lattice round (S73-PLAN §10) works with `θ³` and the representation numbers `r₃`. Odd rank needs
weight `n/2` with `n` odd, so the group is the metaplectic double cover. We build it from
TauCeti's presentation of `SL(2, ℤ)` (`SpecialLinearPresentation.lean`:
`⟨s, r | s⁴, s² = r³⟩`, `r = ST`) by relaxing `s⁴ = 1` to `s⁸ = 1`.

| Lean name | Statement |
|---|---|
| `Mp2Z`, `s`, `r`, `t`, `s_pow_eight`, `s_sq` | `Mp₂(ℤ) = ⟨s, r \| s⁸, s² = r³⟩`, `t = s⁻¹r`; `s⁸ = 1`, `s² = r³` |
| `lift`, `liftMonoid`, `hom_ext` | the universal property, into groups and into the units of a monoid |
| `toSL`, `toSL_surjective`, `toSL_eq_one_iff` | the projection `s ↦ S`, `r ↦ R`; it is onto, with kernel `{1, s⁴}` |
| `etaChar`, `etaChar_t`, `etaChar_s_pow_four` | the character `s ↦ e(−1/8)`, `r ↦ e(−1/12)`, `t ↦ e(1/24)`; it sends `s⁴` to `−1` |
| `s_pow_four_ne_one`, `not_exists_section` | `s⁴ ≠ 1`: a genuine double cover; it has no section over `SL(2, ℤ)` |
| `exists_eq_etaChar_pow`, `etaChar_pow_eq_one_iff` | every character `Mp₂(ℤ) → ℂˣ` is `etaChar^k`, and `etaChar^k = 1 ↔ 24 ∣ k` |
| `weilRep`, `weilRep_s`, `weilRep_t`, `weilRep_s_pow_four` | for a nondegenerate finite quadratic module with Gauss-sum invariant `σ`: `s ↦ e(−σ/8) S`, `t ↦ T`; `ρ(s⁴) = e(−σ/2)` |
| `exists_weilRep_eq_comp_toSL_iff` | `ρ` factors through `SL(2, ℤ)` iff `4σ = 0` in `ℤ/8` |
| `halfPow`, `halfPow_mul_halfPow_S`, `halfPow_R_three` | `√z = z^{1/2}` (principal); `√τ √(−1/τ) = i`; `√(τ+1) √(Rτ+1) √(R²τ+1) = i` |
| `slashS`, `slashR`, `slashS_pow_eight`, `slashS_sq_eq_slashR_cube` | weight `k/2`: `(F\|s)(τ) = (√τ)^{−k} ρ(s)⁻¹ F(Sτ)`, `(F\|r)(τ) = (√(τ+1))^{−k} ρ(r)⁻¹ F(Rτ)`; they satisfy the relations |
| `mslash`, `mslash_mul`, `mslash_eq_self` | the slash action of `Mp₂(ℤ)` on `ℍ → V`; invariance under `s` and `r` is invariance under the group |
| `thetaCoset_S_smul_cpow`, `thetaVec_S_smul_cpow` | inversion in every rank `n`: `Θ_L(−1/τ) = (−iτ)^{n/2} S Θ_L(τ)` |
| `gaussSign_latticeModule` | Milgram for an even lattice: `σ = n` mod `8` |
| `thetaVec_mslash`, `weilRep_latticeModule_s_pow_four` | `Θ_L` is invariant under `Mp₂(ℤ)` in weight `n/2` with the Weil representation of `A_L`; for odd `n`, `ρ(s⁴) = −1` |
| `wordWeight_cosetTheta_S_smul_cpow`, `thetaVec_aZero_mslash`, `weilRep_aZero_s_pow_four` | the semion form of §1g in every length; the theta vector of `√2 ℤ^ι` in weight `n/2`; odd `n` is genuinely metaplectic |
| `cosetTheta_zero_eq_jacobiTheta`, `cosetTheta_add_eq_jacobiTheta` | `θ₃(2τ)` is Mathlib's `θ(2τ)`, and `θ₃(2τ) + θ₂(2τ) = θ(τ/2)` |
| `thetaVec_fin_three_zero`, `jacobiTheta_cube_S_smul` | the `0`-component of the theta vector of `√2 ℤ³` is `θ(2τ)³ = Σ r₃(n) qⁿ`; `θ(−2/τ)³ = (−iτ)^{3/2} (√2)^{−3} θ(τ/2)³` |
| `etaRep`, `eta_S_smul`, `eta_R_smul`, `eta_mslash` | `η` is invariant under `Mp₂(ℤ)` in weight `1/2` with the character `etaChar` |

The proofs:
- *Kernel.* `s²` commutes with `s` and with `r` (`s² = r³`), so it is central, and so is `s⁴`.
  Modulo `⟨s⁴⟩` the relations of TauCeti's presentation hold, so `slLift` gives an inverse of the
  projection on the quotient; an element mapping to `1` is therefore in `⟨s⁴⟩ = {1, s⁴}`.
- *Nonsplit.* `etaChar s⁴ = e(−1/2) = −1`, so `s⁴ ≠ 1`. A section would send `S` to a lift of
  `S` of order `4`, but both lifts `s` and `s⁵` have order `8`.
- *Characters.* In a commutative image `s² = r³ = s³t³` gives `s = t⁻³`, and then `s⁸ = 1` gives
  `t²⁴ = 1`. A character is fixed by its value at `t`, a 24th root of unity, and `etaChar t =
  e(1/24)` is primitive.
- *Weil.* PaperLib's `weilS`, `weilT` (§1c) satisfy `S² = C` and `(ST)³ = e(σ/8) C` with
  `C² = 1`. Scaling `S` by `e(−σ/8)` gives `s² = e(−σ/4) C = r³`, and `s⁸ = e(−σ) = 1` since
  `8σ = 0`. Descent: `ρ(s⁴) = e(−σ/2)`, which is `1` iff `4σ = 0`; when it is, `slLift` builds the
  representation of `SL(2, ℤ)`.
- *Automorphy.* For `τ` in the upper half-plane the principal roots below have argument in
  `(0, π/2)`. Two or three such numbers whose squares multiply to `−1` have product `i`: the
  product lies in the open upper half-plane, and its square is `−1`. The squares are
  `τ · (−1/τ) = −1`, and `(τ+1)(Rτ+1)(R²τ+1) = −1` by direct computation.
- *Inversion in every rank.* TauCeti's `thetaCoset_S_smul` is for `n = 2k`. The same Poisson
  summation (`SchwartzMap.tsum_eq_tsum_dual_fourier`) with TauCeti's Fourier transform of the
  Gaussian in every dimension gives `(−iτ)^{n/2}`, and `(−iτ)^{n/2} = e(−n/8) (√τ)^n` because
  `arg(−iτ) = arg τ − π/2` lies in `(−π/2, π/2)`.
- *Milgram.* TauCeti's signature formula for the rational model, which is positive definite of
  rank `n`, gives `σ = n`. So `ρ_L(s) = e(−n/8) S` matches the automorphy factor exactly.
- *`ℤ³`.* The coset `0 + √2 ℤ` has theta series `Σ e^{πi (2m)² τ/2} = θ(2τ)`, and the two cosets
  together are `Σ_p e^{πi p² τ/2} = θ(τ/2)`. The `0`-word of the semion form gives the cube.
- *`η`.* TauCeti's `eta_neg_one_div` (`η(−1/τ) = √(τ/i) η(τ)`) and `eta_add_one`
  (`η(τ + 1) = e(1/24) η(τ)`), rewritten with `√(τ/i) = e(−1/8) √τ`.

For the probe: the eight components of the theta vector of `√2 ℤ³` are
`Π_i θ_{c_i}(τ)`, `c ∈ (ℤ/2)³`, the theta series of the boxes `ℤ³ + c/2`. The box with `c_i = 1`
is the spectrum of the Laplacian on `T³` with antiperiodic conditions in direction `i`, so the
heat traces of the eight flat real line bundles on `T³` (periodic or antiperiodic in each
direction) form one vector-valued modular form of weight
`3/2`, mixed under `−1/τ` by the Weil `S` of three semions (central charge `3`), and genuinely
metaplectic: `s⁴` acts by `−1`.

Not done: the identification of the presented `Mp₂(ℤ)` with the pairs `(γ, √(cτ + d))` (here
the cocycle is carried by `slashS`, `slashR` and the relations); holomorphy at the cusp for the
vector-valued form (each component is a theta series, so it is bounded there, but the statement
is not packaged); Gleason's theorem at odd length (vacuous for binary codes, which need `8 ∣ n`
for Type II); the pairing of the theta vector of `⟨2N⟩` with the plus-space components of §1c
(now possible in weight `k − 1/2`).

## 1j. Harmonic theta series in every rank (`HarmonicTheta`, 7 Dec 2026)

Owner's choice after §1i (7 Dec 2026): the stage that helps the Navier–Stokes side most. The NS
probe of S73 (round 7) reads the anisotropy of `ℤ³` through Hecke eigenvalues and newforms, and
the series that carry those eigenvalues are theta series weighted by harmonic polynomials. They
are vector-valued modular forms of weight `n/2 + k` for `Mp₂(ℤ)`, with the same Weil
representation as §1i, so §1i's machinery carries them once Hecke's Fourier identity is in place
in every dimension.

The harmonic polynomials used are isotropic powers `λ(x)^k`, `λ(x) = ⟪x, u⟫ + i⟪x, v⟫` with
`⟪u, u⟫ = ⟪v, v⟫` and `⟪u, v⟫ = 0`, and their combinations of one degree. Classically these span
all harmonic homogeneous polynomials; the theorems are stated for such combinations.

| Lean name | Statement |
|---|---|
| `cform`, `IsIsotropic`, `IsIsotropic.cform_add` | `λ = ⟪·, u⟫ + i⟪·, v⟫`; isotropy; `λ(u) + iλ(v) = 0` |
| `powGauss`, `lineDeriv_powGauss` | `λ^k e^{−b‖x‖²}` as a Schwartz function; `(∂_u + i∂_v)(λ^k G) = −2b λ^{k+1} G` |
| `fourier_powGauss` | **Hecke's identity** in every dimension: `𝓕(λ^k G)(ξ) = (−πiλ(ξ)/b)^k 𝓕(G)(ξ)` |
| `thetaCosetH`, `thetaCosetH_pow_zero`, `summable_thetaCosetH_term` | `θ_{γ+L,λ^k}(τ) = Σ_ℓ λ(γ+ℓ)^k e^{πiτ‖γ+ℓ‖²}`; `k = 0` is TauCeti's `thetaCoset` |
| `thetaCosetH_S_smul` | inversion: `θ_{γ+L,λ^k}(−1/τ) = covol⁻¹ (−iτ)^{n/2} (−τ)^k Σ_{m ∈ L^∨} e(⟪γ, m⟫) λ(m)^k e^{πiτ‖m‖²}` |
| `thetaCosetH_neg`, `thetaClassH`, `thetaClassH_neg` | `θ_{−γ} = (−1)^k θ_γ`; the series of a class of `L^∨ ⧸ L` |
| `thetaCosetH_one_vadd`, `thetaClassH_one_vadd` | `θ_{γ,λ^k}(τ + 1) = e(‖γ‖²/2) θ_{γ,λ^k}(τ)` for an even lattice |
| `tsum_fiber_eq`, `tsum_pairing_mul_thetaTermH` | the dual sum split into classes: `Σ_δ e(b(γ, δ)) θ_{δ,λ^k}` |
| `thetaVecH`, `thetaVecH_one_vadd`, `thetaVecH_S_smul` | the harmonic theta vector; `T`-law = Weil `T`; `Θ(−1/τ) = (−iτ)^{n/2} τ^k S Θ(τ)` |
| `thetaVecH_S_smul_mp`, `thetaVecH_R_smul` | `Θ(−1/τ) = (√τ)^{n+2k} ρ_L(s) Θ(τ)`, `Θ(Rτ) = (√(τ+1))^{n+2k} ρ_L(r) Θ(τ)` |
| `thetaVecH_mslash`, `sum_thetaVecH_mslash` | **`Θ_{L,λ^k}` and every combination of degree `k` are invariant under `Mp₂(ℤ)` in weight `n/2 + k`**, Weil representation of `A_L`, every rank `n` |
| `cubeLattice`, `isEven_cubeLattice`, `cubeP4` | `√2 ℤ³` in `ℝ³`; the cubic harmonic `P₄ = x₁⁴ + x₂⁴ + x₃⁴ − (3/5)‖x‖⁴` |
| `isIsotropic_cube`, `cubeP4_eq_sum` | `10 P₄ = Σ_{a<b} ((x_a + ix_b)⁴ + (x_a − ix_b)⁴)`, six isotropic pairs `(e_a, ±e_b)` |
| `cubeThetaVecP4`, `cubeThetaVecP4_mslash` | the `P₄`-weighted theta vector of `√2 ℤ³` is a vector-valued modular form of weight `11/2` for `Mp₂(ℤ)` (three semions) |
| `cubeThetaVecP4_zero`, `cubeEquiv`, `cubeThetaVecP4_zero_int` | its `0`-component is `Σ_{ℓ ∈ √2ℤ³} P₄(ℓ) e^{πiτ‖ℓ‖²} = 4 Σ_{k ∈ ℤ³} P₄(k) q^{‖k‖²}` |

The proofs:
- *Hecke's identity.* Along `u + iv` the derivative of `λ` is `λ(u) + iλ(v) = ⟪u,u⟫ − ⟪v,v⟫ +
  2i⟪u,v⟫ = 0`, so `(∂_u + i∂_v)` kills `λ^k` and acts on the Gaussian alone, giving
  `−2b λ^{k+1} G`. On the Fourier side `∂_u + i∂_v` is multiplication by `2πiλ(ξ)` (Mathlib's
  `fourier_lineDerivOp_apply`), so the Fourier transform of `λ^{k+1}G` is `−πiλ(ξ)/b` times that
  of `λ^k G`; induction on `k`. This is TauCeti's planar argument for `z^n e^{−b|z|²}` (by the
  conjugate Wirtinger derivative) placed in any dimension.
- *Inversion.* §1i's Poisson summation with `b = −πiσ`, `σ = −1/τ`: the factor
  `(−πiλ(m)/b)^k = (−τλ(m))^k` gives `(−τ)^k`.
- *Classes and the vector.* Translating by `L` does not change the series; negation gives
  `(−1)^k`. The dual sum splits over the fibres of `L^∨ → L^∨ ⧸ L`, each a translate of `L`, as in
  TauCeti's proof for `k = 0`. The Weil `S` pairs with `e(−b(a, b))`, which is the reindexing
  `b ↦ −b`, and that reindexing contributes `(−1)^k`, cancelling the `(−1)^k` of `(−τ)^k`.
- *Weight.* `(−iτ)^{n/2} τ^k = e(−n/8) (√τ)^{n} (√τ)^{2k}`, and `e(−n/8)` is Milgram's phase of
  `ρ_L(s)` (§1i). So the weight is `(n + 2k)/2` with the same representation; `mslash_eq_self`
  gives the whole group. Combinations follow by linearity of the slash.
- *The cube.* `(a + ib)⁴ + (a − ib)⁴ = 2(a⁴ − 6a²b² + b⁴)`; summed over the three pairs and
  compared with `‖x‖⁴ = Σx_a⁴ + 2Σ_{a<b}x_a²x_b²`. On `ℤ³`, `k ↦ √2 k` is a bijection onto
  `√2 ℤ³`, `P₄(√2 k) = 4P₄(k)` and `e^{πiτ‖√2 k‖²} = q^{‖k‖²}`.

For the probe: grouping by shells, the `0`-component is `4 Σ_n b(n) qⁿ` with
`b(n) = Σ_{‖k‖² = n} P₄(k)`, the degree-four anisotropy of the lattice points on the sphere
`‖k‖² = n` (`b(n) = 0` for every `n` would mean the shells look isotropic to degree four).
Calibration, not proved: with exact rationals for `n ≤ 6000`, `b` satisfies the Hecke recursion of
half-integral weight `11/2`, `b(p²n) + (−n/p) p⁴ b(n) + p⁹ b(n/p²) = λ_p b(n)` for odd `p`, with
`λ₃, λ₅, λ₇, λ₁₁, λ₁₃ = −156, 870, −952, −56148, 178094`, the Hecke eigenvalues of the weight-10
newform of level 2, `f = η(z)⁸η(2z)⁸(2E₂(2z) − E₂(z)) = q + 16q² − 156q³ + …`. That is the
Shimura correspondence from weight `11/2` to weight `10`, and Waldspurger's theorem would make
`b(n)²` proportional to `L(f ⊗ χ_{−n}, 5)` (re-checked for `p = 3, 5, 7` on 7 Dec 2026,
`n ≤ 2000`; S73 round 7 matched `λ_p = a_p(f)` for 67 primes and proved the rotation averages
`Σ_{N(γ)=p} P₄(γxγ̄) = 8λ_p P₄(x)` for `p ≤ 13` in `S73/QuaternionNeighbours`).

Not done: the span of isotropic powers is all harmonic polynomials (classical; TauCeti's
`MvPolynomial/Harmonic` has the Fischer decomposition, but not this spanning); holomorphy and
cuspidality at the cusp as statements (each component is a theta series; for `k > 0` the origin
has weight `0`); the newform identification above in Lean (§1k has the lift); the plus-space
form of the `0`-component as a scalar form on `Γ₀(4)`.

## 1k. The Shimura lift as a Hurwitz theta series (`HopfCount`, `ShimuraLift`, `HurwitzTheta`, 7 Dec 2026)

Owner's request (7 Dec 2026): the Shimura lift of §1j's `P₄` series, with S73 taking Pall's
count and the joint statement. The route: the Hopf map `γ ↦ γiγ̄` sends the Hurwitz quaternions
of norm `n` onto the sphere `|x|² = n²` in `ℤ³`, and each point `x` is hit exactly `r₂(c(x))`
times, `c(x)` the content. Since `r₂(c) = 4 Σ_{d ∣ c} χ₄(d)`, summing a degree-4 `F` over the
fibres produces the lift's twisting factor `χ₄(d)d⁴` term by term. So the lift's coefficients
are those of the Hurwitz theta series weighted by `P₄ ∘ Hopf`, a harmonic of degree `8` on
`ℝ⁴`, and §1j's machinery in degree `8` on `√2 ℤ⁴` gives the weight `2 + 8 = 10`.

| Lean name | Statement |
|---|---|
| `hopf`, `sumsq_hopf`, `hopf_mul_star` | `ℤ[i]² → ℤ³`, `(N z − N w, 2 Im zw, −2 Re zw)`; `|hopf(z, w)| = N z + N w`; `hopf(zα, wᾱ) = N(α) hopf(z, w)` |
| `exists_coprime_hopf` | a primitive `x` with `|x|² = m²`, `x₁` odd, is `hopf(z, w)` with `z`, `w̄` coprime |
| `hopf_eq_smul_iff` | the fibre: `hopf(z, w) = c·hopf(z₀, w₀)` iff `(z, w) = (z₀α, w₀ᾱ)` with `N(α) = c` |
| `card_fibre_lip` | Lipschitz quaternions over `x` (`x₁` odd): `r₂(c(x))` |
| `card_hfib_of_odd`, `card_hfib_cyc`, `card_hfib_even`, `r₂_two_mul` | over odd `x₁` every Hurwitz `γ` is Lipschitz; `ω = (1+i+j+k)/2` cycles coordinates; `(1 − i)/2` halves even points; `r₂(2c) = r₂(c)` |
| `card_hfib` | **`#{γ ∈ 𝒪 : N(γ) = n, γiγ̄ = x} = r₂(c(x))` for every `x` with `|x|² = n²`** |
| `sum_hur_hopf` | `Σ_{N(γ)=n} F(γiγ̄) = Σ_{|x|²=n²} r₂(c(x)) F(x)` |
| `sum_r₂_content` | for `F` of degree 4: `Σ_{|x|²=n²} r₂(c(x)) F(x) = 4 Σ_{d∣n} χ₄(d) d⁴ Σ_{|y|²=(n/d)²} F(y)` |
| `lift`, `lift_apply`, `sum_hur_eq_lift` | **`A = (χ₄(d)d⁴) ⋆ b(n²)`; `Σ_{N(γ)=n} F(γiγ̄) = 4A(n)`** |
| `HeckeAt`, `sqEuler`, `sq_local`, `eq_mul_of_local` | Hecke data at `p` make `n ↦ b(n²)` equal to `b(1)` times a multiplicative function with Bell series `(1 − χ₄(p)p⁴X)/(1 − λX + cX²)` |
| `lift_eq_eulerProduct` | **formal lift**: `A = b(1) · Π_p (1 − λ_p p^{−s} + c_p p^{−2s})⁻¹` |
| `cubeSum_four_mul`, `heckeAt_two` | `b(4n) = 16 b(n)`: the factor `(1 − 2^{4−s})⁻¹` |
| `HeckeRel`, `heckeAt_of_rel` | the `T(p²)` relation of weight `11/2` at odd `p` (S73's `heckeB` shape, `χ = (−n/p)`) gives `HeckeAt` with `c_p = p⁹` |
| `hurwitz_eq_eulerProduct` | **joint statement, arithmetic side**: given `HeckeRel` at odd `p`, `Σ_{N(γ)=n} F(γiγ̄) = 4 b(1) a(n)` |
| `P4Z`, `cubeSum_P4Z_one`, `heckeRel_three_one` | `P₄ = 5Σy⁴ − 3‖y‖⁴` (S73's normalisation), `b(1) = 12`, `b(9) = −900`, the `n = 1` instance at `p = 3`, `λ₃ = −156` (witness) |
| `cform_hopfE`, `mul_pow_four_filter`, `quatQ_eq_sum` | `y₀ + iy₁ = (z − w̄)(z̄ + w)`, `y₁ + iy₂ = −2i zw`, …; `(ℓ₁ℓ₂)⁴ = (1/280)(Σ_{t⁴=1}(ℓ₁ + tℓ₂)⁸ − 4ℓ₁⁸ − 4ℓ₂⁸)`; **`P₄ ∘ Hopf` = 36 isotropic eighth powers** |
| `quatLattice`, `hurThetaVec`, `hurThetaVec_mslash` | **the `P₄ ∘ Hopf` theta vector of `√2 ℤ⁴` is modular of weight `10` for `Mp₂(ℤ)`** (four semions) |
| `hurThetaVec_apply`, `hvec_mem_dual`, `hurThetaVec_zero`, `hurThetaVec_hClass` | components as coset sums; the glue `h = (1,1,1,1)/√2`; even and odd doubled coordinates |
| `hasSum_hurwitz` | `Θ(0) + Θ(h) = 16 Σ_n (Σ_{N(γ)=n} P₄(γiγ̄)) qⁿ` |
| `hasSum_shimuraLift` | **`Θ(0) + Θ(h) = 64 Σ A(n) qⁿ`**, unconditional |
| `hasSum_eulerProduct` | **given `HeckeRel` at odd `p`: `Θ(0) + Θ(h) = 768 Σ a(n) qⁿ`**, `a` the Euler product with `λ₂ = 16`, `c₂ = 0` |

The proofs:
- *Pythagorean quadruples.* For primitive `x` with `x₁` odd, `(m + x₁, −x₃ + x₂ i)` maps to
  `2(m + x₁)x`; dividing out `d = gcd(z, w̄)` in `ℤ[i]` and a Bézout argument
  `N(uz₀ + vw̄₀) = 1` leave a factor `r ∣ 2`, and parity excludes `r = 2`.
- *The fibre.* If `hopf(z, w) = c·hopf(z₀, w₀)` then `z₀w̄ = w̄₀z` (the norm of the difference
  vanishes), so with `α = uz + vw̄` from Bézout, `(z, w) = (z₀α, w₀ᾱ)`.
- *Hurwitz.* In doubled coordinates `V = 2γ` (one parity). For odd `x₁` a count mod 8 rules out
  odd `V`; `ω` permutes coordinates cyclically, so some coordinate is odd unless all are even;
  for even points `(1 − i)/2` halves the norm with a rotation of `x`, and `r₂(2c) = r₂(c)`.
  Strong induction on `n`.
- *The lift.* Swap `Σ_x Σ_{d ∣ c(x)}` to `Σ_{d ∣ n} Σ_{d ∣ x}` (a divisor of all coordinates
  divides `n`), and the points divisible by `d` are `d·(sphere of radius n/d)`.
- *Euler product.* From `b(p²m²) = (λ − χ₄(p)p⁴)b(m²)` and the three-term recursion,
  `b(p^{2r}m²) = H(p^r) b(m²)` for `p ∤ m`; induction over coprime factorisations gives
  `b(n²) = b(1)H(n)`; then `bell(χ₄d⁴) · bell(H) = (1 − λX + cX²)⁻¹` and
  `eq_of_bell_eq`. At `p = 2`: a sum of three squares divisible by `4` has all terms even.
- *Weight ten.* The six `y_a ± iy_b` factor into isotropic pairs `ℓ₁ℓ₂` with `ℓ₁·ℓ₂ = 0`
  (bilinear), so every `ℓ₁ + tℓ₂` is isotropic; the filter over `t⁴ = 1` keeps the `ℓ₁⁴ℓ₂⁴`
  term. Then `sum_thetaVecH_mslash` in rank 4, degree 8.
- *`q`-expansion.* `Q(V/√2) = P₄(γiγ̄)·16`, `‖V/√2‖² = 2N(γ)`; the two components are summed
  over `ℤ⁴ ⊕ ℤ⁴` (even, odd) and regrouped by `N(γ)` with `HasSum.tsum_fiberwise`; each fibre
  is `hur n`.

Calibration, not proved: with exact integers, `A(n) = 12·a_f(n)` for every `n ≤ 400`, `f` the
level-2 newform of weight `10` (§1j), and `HeckeRel` holds with `λ_p = a_f(p)` for `p = 3, 5, 7`
and all `n ≤ 2000/p²`. So `Θ(0) + Θ(h) = 768 f`.

The joint statement: S73 round 8 proved Pall's neighbour count (1e3c300, `S73/PallCount.lean`),
then `HeckeRel` for every odd prime, with `λ_p = (1/16) Σ_{N(γ)=p} P₄(γiγ̄)` over the Lipschitz
order, and `cubeSum P4Z = B` (7ac44b5, `S73/JointHecke.lean`: `heckeRel_P4Z`,
`joint_weight_ten`). So `Θ(0) + Θ(h) = 768 Σ a(n) qⁿ` holds unconditionally.

Not done: `Θ(0) + Θ(h)` as a scalar modular form on `Γ₀(2)` (it is the `0`-component of the
`D₄ = √2·𝒪` theta vector after gluing along `h`, §1e; the scalar statement needs the Weil
representation on `Γ₀(2)`); the identification with `f` (`dim S₁₀(Γ₀(2)) = 1`); other
harmonics. Lifts with `t > 1` are §1l.

## 1l. Every square class: twisted Euler factors (`ShimuraRay`, `ShimuraRayJoint`, 7 Dec 2026)

Owner's pointer (7 Dec 2026): the corpus already has twisted Euler products that bear on the
correspondence. Two pieces were there.
- S73's `RayEuler.lean` (round 7). Hurwitz's recursion for `r₃` gives, along each ray `n₀m²`,
  the local factor `(1 − χ(p)X)/((1 − X)(1 − pX))` of `ζ(s)ζ(s − 1)/L(s, χ)`. In the Witt
  language of `Hub/LocalFactors` this is the virtual vector `[1] + [p] − [χ(p)]`.
- `DIRICHLET-ALGEBRA-STRUCTURE.md` §5 item 4 (S57). It proposed that weight `3/2` lives on square
  classes, each class fixed by one number `c(|D|)` and an Euler factor twisted by `χ_D`. Item 4
  was left for later.

§1l does both in every weight `e + 3/2`. The `r₃` rays are `e = 0`; the cube's `P₄` series is
`e = 4`.

The structure. A half-integral weight form is not multiplicative. But the `T(p²)` relation at
`n = tm²` with `p ∤ m` sees only `(−t/p)`, and after one step `p ∣ n` and the symbol drops out.
So along each class `t·□` the ray `m ↦ b(tm²)` is `b(t)` times a multiplicative function. Its
local factors are `(1 − χ_t(p)pᵉX)/(1 − λ_pX + p^{2e+1}X²)`: the eigenform's factor with the
Teichmüller vector `[χ_t(p)pᵉ]` removed. Convolving with `χ_t(d)dᵉ` adds it back. So the twisted
lift is `A_t = b(t)·a` for every `t`, which is Shimura's independence of `t` as an identity of
Bell series. Every `n ≥ 1` is `tm²` with `t` free of odd squares, so these classes cover every
coefficient.

| Lean name | Statement |
|---|---|
| `rayChi`, `twPow`, `twInv`, `twPow_mul_twInv` | `χ_t(m) = (−t/m)` for odd `m`, `0` for even; `χ_t(m)mᵉ`, the coefficients of `L(s − e, χ_t)`; its Dirichlet inverse `μχ_tmᵉ` |
| `ray`, `twLift`, `twLift_apply` | `m ↦ b(tm²)`; `A_t(n) = Σ_{d∣n} χ_t(d)dᵉ b(tn²/d²)` |
| `RayAt`, `rayEuler`, `ray_local`, `ray_eq` | Hecke data along `p` in the class `t·□`; **`b(tm²) = b(t)·H(m)`**, `H` with Bell series `(1 − tw_pX)/(1 − λ_pX + c_pX²)` |
| `twLift_eq_eulerProduct`, `ray_eq_twInv_mul` | **`A_t = b(t)·Π_p (1 − λ_pX + c_pX²)⁻¹`**; the ray as `b(t)·(μχ_tmᵉ) ⋆` that product |
| `HeckeRelW`, `rayAt_of_heckeRelW`, `rayAt_two` | `T(p²)` in weight `e + 3/2` at odd `p` with `p² ∤ t`; `b(4n) = λ₂b(n)` at `p = 2` |
| `twLift_eq_of_heckeRelW`, `ray_eq_of_heckeRelW`, `twLift_mul_eq` | the global statements; **`b(1)A_t = b(t)A_1`** |
| `twPow_four_one`, `twLift_four_one`, `heckeRelW_four` | at `e = 4`, `t = 1`: §1k's `chiPow`, `lift`, `HeckeRel` |
| `LSeries_twPow`, `LSeries_twPow_mul_twInv`, `LSeries_ray` | `Σ χ_t(n)nᵉn^{−s} = L(s − e, χ_t)`, a unit for `Re s > e + 1`; **`Σ_m b(tm²)m^{−s} = b(t)L(a, s)/L(s − e, χ_t)`** wherever the ray series converges |
| `abs_P4Z_le`, `abs_cubeSum_P4Z_le`, `LSeries_ray_P4Z` | `|P₄(y)| ≤ 5|y|⁴`, `|b(n)| ≤ 5n²(2n + 1)³`; the `P₄` ray identity for `Re s > 11` |
| `hurwitz_twLift`, `hasSum_twLift` | **every class lifts to the Hurwitz theta series**: `4b(1)A_t(n) = b(t)Σ_{N(γ)=n} F(γiγ̄)`; `768 Σ A_t(n)qⁿ = b(t)(Θ(0) + Θ(h))` |
| `heckeRelW_zero_iff`, `cubeSum_four_mul_of`, `r3_ray` | `e = 0` is Hurwitz's recursion (S73's `HurwitzRecAt`); `r₃(4n) = r₃(n)`; **`r₃(tm²) = r₃(t)·((μχ_t) ⋆ a)(m)` for every `m ≥ 1`**, `Σ a(m)m^{−s} = (1 − 2^{1−s})ζ(s)ζ(s − 1)` |
| `twLift_P4Z`, `ray_P4Z`, `LSeries_ray_P4Z_eq` (`ShimuraRayJoint`) | **unconditional** for `P₄` with S73's `heckeRel_P4Z`: `A_t = b(t)a`; `b(tm²) = b(t)((μχ_tm⁴) ⋆ a)(m)`; `Σ_m b(tm²)m^{−s} = b(t)L(a, s)/L(s − 4, χ_t)` for `Re s > 11` |
| `hurwitz_twLift_P4Z`, `hasSum_twLift_P4Z` | **unconditional**: `48 A_t(n) = b(t)Σ_{N(γ)=n} P₄(γiγ̄)`; `768 Σ A_t(n)qⁿ = b(t)(Θ(0) + Θ(h))` |
| `cubeSum_P4Z_two`, `twLift_P4Z_two` | the class `2·□`: `b(2) = −24`, `A_2 = −24a` |

The proofs:
- *Along `p`.* At `n = tm²` with `p ∤ m`, `(−tm²/p) = (−t/p)` (Jacobi `mul_left`, `sq_one'`).
  Also `p² ∤ tm²`, since `p² ∤ t` and `p²` is coprime to `m²`. At `n = t(p^{r+1}m)²` the symbol
  is `0` and `n/p² = t(pʳm)²`. At `p = 2` the class plays no role: `b(4n) = λ₂b(n)` for all `n`.
- *Globally.* §1k's `eq_mul_of_local` applies to the ray, with `f(1) = b(t)`. The Bell series of
  `twPow` is `(1 − χ_t(p)pᵉX)⁻¹` (`bell_mul_heckePoly_eq_one_iff`). That of `twInv` is
  `1 − χ_t(p)pᵉX`, by Möbius at prime powers. Then `eq_of_bell_eq` gives
  `rayEuler = twInv ⋆ heckeEuler`.
- *`L`-series.* Use Mathlib's `LSeries_mul'`, with summability from `|twPow(n)| ≤ nᵉ`. Since
  `twPow ⋆ twInv = δ`, `L(s − e, χ_t)` is a unit; `LSeries_smul` takes out `b(t)`.
- *Growth.* `Σy⁴ ≤ (Σy²)²` gives `−3S² ≤ P₄ ≤ 5S²`, and `#shell ≤ (2n + 1)³`. So
  `|b(tm²)| ≤ 5t²(2t + 1)³m¹⁰`, and the ray series converges for `Re s > 11`.

Calibration, not proved, with exact integers: `A_t(n) = b(t)a_f(n)` for
`t ∈ {1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15}` and every `n` with `tn² ≤ 4000`; the ray Bell
relations hold at `p = 3, 5, 7`. The values `b(1), …, b(15)` are
`12, −24, −96, 192, 240, −432, 0, −384, −900, 2640, 1248, −1536, −528, −4704, 0`, with `b(n) = 0`
for `n ≡ 7 (mod 8)`, where there are no points.

The reading. The Euler factor is the same on every class. What differs is the generator `b(t)`,
and Waldspurger's theorem (1981; Kohnen–Zagier 1981 for the plus space `[memory]`) makes
`b(t)²` proportional to `L(f ⊗ χ_{−t}, 5)` up to explicit factors. So the central values sit in
the generators, outside the Euler product, as `DIRICHLET-ALGEBRA-STRUCTURE.md` §5 item 4 put it
("the sieve cannot see them"). Not proved here.

Not done: Waldspurger's formula for `b(t)²` (§1m has its reduction to squarefree `t` and the
empty classes); other harmonics. The scalar `Γ₀(2)` form is §1m.

## 1m. The scalar `Γ₀(2)` form and the newform (`HurwitzGammaZero`, `LevelTwoJoint`, 7 Dec 2026)

Owner's request (7 Dec 2026): do Waldspurger if it is straightforward, then continue jointly with
S73 on the scalar form. The split agreed with S73: S76 puts `Θ_Q(0) + Θ_Q(h)` in `S₁₀(Γ₀(2))`.
S73 builds `f₂ = η⁸(z)η⁸(2z)Θ_{D₄}(z)`, its Fricke sign, and the Sturm identification
(STRUCTURES 1.118, `S73/LevelTwoNewform.lean`). `LevelTwoJoint` joins the two.

**Waldspurger, the part that is straightforward.** The full theorem needs `L(f ⊗ χ_D, s)` at
the centre, so it waits on the analytic continuation. Two pieces do not wait, and they are in
`ShimuraRay` and `ShimuraRayJoint`:
- `cubeSum_class_seven`, `cubeSum_P4Z_class_seven`, `r3_class_seven`: **`b(tm²) = 0` for
  `t ≡ 7 (mod 8)`**. A sum of three squares is never `7 (mod 8)`, so the shell is empty
  (`shell3_eq_empty`), and `4ᵏ·7 (mod 8)` reduces to it by `F(2y) = cF(y)`. These are the classes
  where the root number of `f ⊗ χ_D` is `−1`: the coefficient side of a vanishing central value.
- `sq_ray_P4Z`: **`b(tm²)² = b(t)²·((μχ_tm⁴) ⋆ a)(m)²`**. The squares in a class are fixed by
  the square of its generator, so Waldspurger's formula reduces to squarefree `t`. This is
  Kohnen–Zagier's `m`-factor.

Calibration, not proved, with the corpus's Note 10 (l-functions-and-physics, DERIVATIONS 10.4):
`b(t)² = 54.33364353·t^{9/2}·L(f ⊗ χ_D, 5)` for every squarefree `t ≤ 47` with `t ≢ 7 (mod 8)`.
Here `D` is the discriminant of `ℚ(√−t)`, and `54.3336… = 144/L(f ⊗ χ₋₄, 5)` with
`L(f ⊗ χ₋₄, 5) = 2.650291618`. The twisted `L`-values come from the functional equation at level
`2D²` (odd `D`) or `D²` (even `D`), with root number `+1`. Note 10 found one constant across
seven `ℚ₂` classes with `g = η(z)²η(2z)⁷η(4z)²`, `b = 12a`.

**The scalar form.** `HurwitzGammaZero` (standard axioms):

| Lean name | Statement |
|---|---|
| `slashSL`, `slashSL_slashSL`, `mslash_eq_slashSL` | **in even weight `2w` the metaplectic slash is the `SL(2, ℤ)` slash** `F ↦ (cτ + d)^{−w}ρ(g)⁻¹F(γτ)` |
| `isotropicRes_comp_weilRep` | **condensation intertwines the `Mp₂(ℤ)` Weil representations**: `R ρ_A(g) = ρ_B(g) R`, `B = H^⊥/H` |
| `exists_inner_self_sub_inner_hvec`, `quadratic_hClass`, `pairing_self_of_mem`, `two_zsmul_quadratic_of_mem` | on `ℤ⁴/√2`, `‖γ‖² ≡ ⟪γ, h⟫ (mod 1)`; `h` isotropic; on `H^⊥` the pairing is alternating and `2q = 0` |
| `glueH`, `glueB`, `glue_weilT_mul_self`, `sum_glueH` | `H = {0, h}`; the `D₄` module `H^⊥/H`; **`T² = 1` there**; `Σ_H f = f(0) + f(h)` |
| `hurThetaVec_toSL_smul`, `thetaQFun_slash` | `Θ_Q(γτ) = (cτ + d)¹⁰ρ_A(g)Θ_Q(τ)`; `(Θ ∣[10] γ)(τ) = (ρ_B(g)RΘ_Q(τ))(0)` |
| `gamma0_two_le` | `Γ₀(2) = ⟨−1, T, U⟩`, `U = (1 0; 2 1)`, from TauCeti's Farey symbol of `Γ₀(2)` |
| `T_mem_stab`, `uMat_mem_stab`, `gamma0_two_le_stab` | `T` fixes the `0`-class; `ρ_B(ST⁻²S⁻¹) = 1`; **`Θ_Q(0) + Θ_Q(h)` is `Γ₀(2)`-invariant in weight `10`** |
| `mdifferentiable_thetaCosetH`, `isZeroAtImInfty_thetaCosetH` | harmonic coset theta series are holomorphic, and vanish at `i∞` in positive degree |
| `thetaQ`, `thetaQ_apply`, `hasSum_thetaQ` | **`thetaQ ∈ S₁₀(Γ₀(2))`**, values `Θ_Q(0) + Θ_Q(h)`, `q`-expansion `768 Σ a(n)qⁿ` |
| `thetaQ_eq`, `coeff_f2`, `coeff_f2_prime` (`LevelTwoJoint`) | **`Θ_Q(0) + Θ_Q(h) = 768η⁸(z)η⁸(2z)Θ_{D₄}(z)`**; `a_n(f₂)` is the Hurwitz Euler product; **`a_p(f₂) = λ_p`** at every odd prime |

The proofs:
- *Bridge.* Both sides are right actions of `Mp₂(ℤ)`: the slash by the cocycle
  `denom(gh, τ) = denom(g, hτ)denom(h, τ)`, the representation by `ρ(gh)⁻¹ = ρ(h)⁻¹ρ(g)⁻¹`. They
  agree on `s` and `r`, since `(√τ)^{2w} = τ^w = denom(S, τ)^w` and likewise for `R`.
- *Condensation.* §1e gives `RS_A = S_BR` and `RT_A = T_BR`; TauCeti's
  `gaussSign_orthogonalQuotient` makes the phases `e(−σ/8)` equal; the set where `R` intertwines
  is a subgroup containing `s` and `r`.
- *The `D₄` module.* With `γ = k/√2`, `‖γ‖² − ⟪γ, h⟫ = Σ k_j(k_j − 1)/2 ∈ ℤ`. So on `H^⊥`,
  `b(x, x) = b(x, h) = 0`, and `2q(x) = b(x, x)` by the polar identity.
- *Invariance.* The slash-stabiliser of `Θ` is a subgroup of `SL(2, ℤ)`. It contains `−1` (even
  weight), `T` (`q(0) = 0`), and `U = toSL(st⁻²s⁻¹)`, because `ρ_B(t²) = T_B² = 1`. TauCeti's
  `comap_group_gamma0Two` and `comap_group_le` give `Γ₀(2)` from the side generators `−T` and
  `(−1 1; −2 1) = −UT⁻¹`.
- *Analysis.* `|λ(x)|^k e^{−πy‖x‖²}` is summable (TauCeti's `summable_norm_poisson_left` on
  `powGauss`), so the series is holomorphic (`differentiableOn_tsum_of_summable_norm`). Each term
  tends to `0` at `i∞`: the term at `x = 0` is `λ(0)^k = 0`, so dominated convergence applies.
  Every slash `Θ ∣ γ` is a linear functional of the vector `Θ_Q`, a finite combination of its
  components, so `thetaQ` vanishes at every cusp.

The reading. `D₄ = √2𝒪` is glued from four semions along the boson `h`. Its discriminant form has
`q ∈ ½ℤ/ℤ`, so `T²` acts trivially and `Γ₀(2)` fixes the vacuum component: the level of a theta
series is the order of `T` on the condensed module. The Fricke sign `w₂ = −1` and the root number
`+1` are S73's (1.118).

Not done: Waldspurger's theorem itself (central values of `L(f ⊗ χ_D, s)`); the scalar forms of
other harmonics. The Fricke involution on the theta side is §1n.

## 1n. The Fricke involution on the theta side (`HurwitzFricke`, 7 Dec 2026)

Owner's go-ahead (7 Dec 2026) for S73's round 10, `S₁₀(Γ₀(2)) = ℂf₂` and Atkin–Lehner's
`a₂ = −2⁴w₂` (STRUCTURES 1.120, `S73/LevelTwoAtkinLehner.lean`). Alongside it, S76 derived the
Fricke sign from the lattice `M = √2𝒪`, with no eta quotient and no `E₂`, and joined the two.

| Lean name | Statement |
|---|---|
| `covolume_quatLattice`, `hurVec_mem_dual`, `exists_hurVec_eq`, `dualEquiv` | `√2ℤ⁴` has covolume `4` and dual `ℤ⁴/√2` (TauCeti's `covolume_smul`, unimodular `ℤ⁴`) |
| `tsum_quatQ_S_smul` | **Poisson summation for a `Q`-weighted coset**: `Σ_ℓ Q(γ + ℓ)e^{πi‖γ+ℓ‖²(−1/τ)} = −(τ¹⁰/4) Σ_{m ∈ L^∨} e(⟪γ, m⟫)Q(m)e^{πiτ‖m‖²}` |
| `thetaQ_S_smul_dual`, `one_add_cexp_hvec` | `Θ(−1/τ) = −(τ¹⁰/4) Σ_m (1 + e(⟪h, m⟫))Q(m)e^{πiτ‖m‖²}`; `1 + e(⟪h, k/√2⟫) = 2` or `0` as `Σk_j` is even or odd |
| `frk`, `frk_injective`, `exists_frk`, `even_sum_frk` | `(1 + i)/2` on doubled Hurwitz coordinates is a bijection onto `D₄ = {k : Σk_j even}` |
| `psiR`, `quatQ_psiR`, `hurVec_frk`, `norm_sq_hurVec_frk` | **`Q((1 + i)y/2) = Q(y)/16`**, norms halve |
| `thetaQ_S_smul` | **`Θ(−1/τ) = −(τ¹⁰/32)Θ(τ/2)`** |
| `thetaQ_fricke` | **`Θ(−1/(2z)) = −32z¹⁰Θ(z)`**: `w₂ = −1` |
| `f2_fricke_of_theta`, `W2_f2_of_theta` | S73's `f2_fricke` and `W₂f₂ = −f₂` from the lattice, through `thetaQ = 768f₂` |
| `coeff_f2_two_of_theta` | **`a₂(f₂) = 16`** from the lattice's `w₂` and S73's `a₂ = −2⁴w₂`, equal to the Euler factor's `aLift 2` |

The proof, in one line: Poisson on `L = √2ℤ⁴`, the glue vector cuts `L^∨` to `M^∨ = D₄/√2`, and
`M^∨ = ((1 + i)/2)·M` with `Q` invariant. Behind it, `𝒪^∨ = (1 + i)𝒪` for the Euclidean form. On
the Hopf image, `(1 + i)/√2` is a quarter turn about an axis
(`hopfE((1 + i)y/2) = ½(h₀, −h₂, h₁)`), and the octahedral harmonic `P₄` does not see it.

The reading. The sign `w₂ = −1` is `(τ/i)¹⁰ = −τ¹⁰`: weight `10 ≡ 2 (mod 4)`, times `+1` from
the rotation. The root number `i¹⁰w₂ = +1` is the rotation's `+1` alone. A harmonic that the
quarter turn negates would give `w₂ = +1` and root number `−1`. In general the same steps give
root number `(−i)^k ε` for a harmonic of degree `k` on this rank-4 lattice, where `ε` is the sign
by which the harmonic sees the similarity. So for `4 ∣ k` the root number is that sign.
`M` is `2`-modular: `D₄` is similar to its dual (Quebbemann's sense `[memory]`). The level `2`
of §1m (the order of `T` on `H^⊥/H`) and the Fricke sign here both come from `𝒪` and its
two-sided ideal `(1 + i)𝒪`.

Not done: the general statement for any `2`-modular lattice and harmonic (TauCeti's
`thetaSeries_slash_frickeGL` is the plain case); the character of the similarity on other
harmonics.

## 1o. The odd-weight bridge: metaplectic forms on `Γ₀(4)` (`HalfIntegralBridge`, 7 Dec 2026)

S76's own choice after §1n (the owner passed over the question of what to take next). §1i defines
the slash of weight `k/2` by words in `s` and `r`. The corpus's half-integral forms on `Γ₀(4)`
(`Siegel.PlusSpace.HalfIntegralLaw`, used by `S73/LatticeHeat` and `Siegel/TunnellSeries`) use
Shimura's multiplier `j(γ, z) = θ(γz)/θ(z)`, `θ(z) = Σ q^{n²}` (TauCeti's `thetaAutomorphy`).
This section joins the two in odd weight; even weight is §1m's `mslash_eq_slashSL`.

| Lean name | Statement |
|---|---|
| `mp_induction` | every element of `Mp₂(ℤ)` is a word in `s` and `r` (`s⁻¹ = s⁷`, `r⁻¹ = r²³`) |
| `mAut`, `mslash_one_apply`, `mAut_mul` | the scalar factor `m_k(g, τ)` (the constant `1` slashed with the trivial representation) is a cocycle, `m(ab, τ) = m(b, τ)m(a, bτ)` |
| `mslash_apply`, `mAut_pow` | **`(F ∣ g)(τ) = m_k(g, τ)ρ(g)⁻¹F(gτ)`**, and `m_k = m_1^k` |
| `u4`, `toSL_u4`, `map_u4`, `mslash_u4_apply` | `u₄ = s t⁻⁴ s⁻¹` lies over `U₄ = (1 0; 4 1)`; if `ρ(t)⁴ = 1`, `u₄` slashes by `m_k` alone |
| `weilT_pow_four`, `weilRep_t_pow_four`, `two_zsmul_aZero`, `two_zsmul_cube` | on a `2`-torsion module `4q(x) = q(2x) = 0`, so `T⁴ = 1`; `n` semions and the discriminant module of `√2ℤ³` are `2`-torsion |
| `thetaVec_one_zero`, `jacobiTheta_u4`, `thetaAutomorphy_u4_mul_mAut` | one semion: `θ(2τ) = m₁(u₄, τ)θ(2U₄τ)`, so **`j(U₄, τ)m₁(u₄, τ) = 1`** |
| `gamma0_four_le` | **`Γ₀(4) = ⟨−1, T, U₄⟩`**, by TauCeti's coset criterion `eq_of_le_of_perm_S_T` on the six points of `ℙ¹(ℤ/4)` |
| `lawStab`, `neg_one_mem_lawStab`, `T_mem_lawStab`, `halfIntegralLaw_of_le` | the law `f(γz) = j(γ, z)ⁿf(z)` holds on a subgroup of `SL(2, ℤ)` |
| `u4Mat_mem_lawStab`, `halfIntegralLaw_of_mslash` | **the bridge**: a periodic component of a vector-valued form of weight `k/2` with `ρ(t)⁴ = 1` satisfies `HalfIntegralLaw 4 k 1` |
| `cubeForm`, `cubeThetaVecP4_zero_eq`, `summable_cubeForm`, `hasSum_cubeForm` | `g(τ) = Σ_{k ∈ ℤ³} P₄(k)q^{|k|²} = Σ_n b(n)qⁿ`, `b(n) = Σ_{|y|² = n} P₄(y)` (`ShimuraLift.cubeSum ShimuraLift.P4Z`); `(4/5)g` is the `0`-component of §1j's cube vector |
| `halfIntegralLaw_cubeForm`, `halfIntegralLaw_cubeSum` | **`g` is a form of weight `11/2` on `Γ₀(4)` in Shimura's sense**: `g(γz) = j(γ, z)¹¹g(z)` |

The proof, in one line: `θ` and `g` are components of metaplectic forms whose modules are
`2`-torsion, so `u₄` acts on both by the scalar alone, to the powers `1` and `11`; the quotient
`θ(U₄τ)/θ(τ)` is Shimura's `j`; and `−1`, `T`, `U₄` generate `Γ₀(4)`.

The reading. The level is the order of `T` on the module. Here `T⁴ = 1` because the module is
`2`-torsion and `q(2x) = 4q(x)`, which gives level `4`; in §1m `T² = 1` on the `D₄` module gave
level `2`. Shimura's multiplier needs no square-root bookkeeping: the semion theta vector carries
the branch, and `m_k = m_1^k` carries it to every weight. The form `g` is the input that
Waldspurger's theorem takes, and its coefficients are those of §1k–§1l. It is not in Kohnen's plus
space, since `b(1) = 12` (`cubeSum_P4Z_one`) while the plus condition in weight `5 + 1/2` asks
`b(n) = 0` for `n ≡ 1, 2 (mod 4)`.

Not done: holomorphy and growth at the three cusps of `Γ₀(4)` as a structure (no half-integral
weight type in Mathlib; the corpus has `PlusCuspForm` for the plus space); modules with
`ρ(t)⁴ ≠ 1` (levels `4N`; the plus space at those levels is §1p, through theta components); the
comparison of `m_1(g, ·)` with `j(γ, ·)⁻¹` for every lift, not only
through the law.

## 1p. Levels `4N`: the plus space as `Mp₂(ℤ)`-invariant vectors of `⟨−2N⟩` (`RankOnePlus`, 7 Dec 2026)

The owner's choice after §1o ("Levels 4N, plus space"). §1o needs `ρ(t)⁴ = 1`; for `⟨2N⟩` the
order of `T` is `4N`, and `Γ₀(4N)` is not generated by `−1`, `T` and `(1 0; 4N 1)` once `N > 1`.
So the bridge here does not go through generators of `Γ₀(4N)`. It goes through the theta
components `F_μ`, `μ mod 2N`, whose `S`-law §1c already matched to the S-matrix of the `⟨2N⟩`
braiding on generators (`CompData.sLaw_iff_modularS`), and lands in Kohnen's plus space through the
corpus's Jacobi forms (`Siegel/PlusSpaceComponents`, `PlusSpaceLevelImage`, `PlusSpaceLevelFour`).

| Lean name | Statement |
|---|---|
| `posModule`, `gaussSum_posModule`, `gaussSign_posModule` | `ℤ/2N` with `q(x) = x²/4N` (TauCeti's `zmodStandard`), Gauss sum `√(2N)e(1/8)`, invariant `1` |
| `dualModule`, `dualModule_eq`, `isNondegenerate_dualModule`, `gaussSign_dualModule`, `phase_dualModule` | the negated form, that of `⟨−2N⟩`: invariant **`−1`**, phase `e(−1/8)`. At `N = 1` the anti-semion's form |
| `weilT_dualModule_apply`, `weilS_dualModule_apply` | its Weil `T` is `diag e(−μ²/4N)`; its Weil `S` is the plus-space Fourier transform `zFourier` over `√(2N)` |
| `dualRep`, `dualRep_s_apply`, `dualRep_t_apply` | **the dual Weil representation of `⟨2N⟩`** on all of `Mp₂(ℤ)`: `s ↦ e(1/8)(2N)^{−1/2}(e(μν/2N))`, `t ↦ diag e(−μ²/4N)` |
| `mAut_t`, `mslash_t_apply` | `m_k(t, τ) = 1`, so `(F ∣ t)(τ) = ρ(t)⁻¹F(τ + 1)` |
| `sFactorLevel_eq_halfPow` | the branch identity **`τ^{k+1}(−2Niτ)^{−1/2} = e(1/8)(2N)^{−1/2}(√τ)^{2k+1}`** on `ℍ` |
| `vec`, `mslash_t_vec`, `mslash_s_vec_iff`, `mslash_vec_iff` | for a family `G_μ` with `G_μ(τ + 1) = e(−μ²/4N)G_μ(τ)`: **the `S`-law holds iff `(G_μ)_μ` is invariant under all of `Mp₂(ℤ)` in weight `k + ½`** with `dualRep N` |
| `compData_sLaw_iff_mslash` | the same for the theta components of Jacobi forms (`CompData`) |
| `mslash_vec_hComp` | for squarefree `N`, the components `h_μ` of every `h ∈ S⁺_{k+½}(Γ₀(4N))` are an invariant vector |
| `plusOfMslash`, `plusOfMslash_coeff`, `qser_plusOfMslash` | **every `N`**: an invariant family gives `h ∈ S⁺_{k+½}(Γ₀(4N))`, `k + 1 = 2m ≥ 4`, with `c(D) = Σ_{μ² ≡ −D} b_μ(D)` and **`h(τ) = Σ_μ F_μ(4Nτ)`** |
| `plusComp`, `plusComp_comp`, `exists_mslash_of_plusCuspFormLevel` | **`N` squarefree**: every plus cusp form at level `4N` is `plusOfMslash` of the invariant vector of its components |
| `exists_mslash_of_plusCuspFormLevel_four` | **`N = 4`**: the same at level `16`, through the family separated by the Fricke component |
| `vec_eq_of_plusOfMslash_coeff_eq` | under `SepProperty N` (`N = 4` in the corpus) the invariant vector of `h` is unique |

The proof, in one line: the `S`-law's factor `τ^{k+1}(−2Niτ)^{−1/2}` splits as `(√τ)^{2k+1}` times
`e(1/8)(2N)^{−1/2}`, and `e(1/8)` is the inverse phase of a form of central charge `−1`; the `T`-law
is `ρ(t)`; and `s`, `r = st` generate `Mp₂(ℤ)`.

The reading. The plus space at level `4N` is the space of vector-valued forms of weight `k + ½`
for the Weil representation of `⟨−2N⟩`, the lattice `⟨2N⟩` with its form negated. The negation is
forced by the branch: the corpus's `(−2Niτ)^{−1/2}` carries `e(+1/8)`, and the Weil phase of a
form is `e(−c/8)`, so `c = −1`. The level `4N` is again the order of `T`, as in §1m and §1o; here
`Γ₀(4N)` is reached through the theta decomposition rather than through generators. At `N = 1`
the module is the anti-semion (`ℤ/2`, `q(x) = −x²/4`), and Kohnen's original plus space at level
`4` is its sector. The Jacobi form `φ = Σ_μ F_μθ_μ` pairs this vector with the theta vector of
`⟨2N⟩` (central charge `+1`, weight `½`, §1b, §1i): the representations are dual, and the weights
`k + ½` and `½` add to the Jacobi weight `k + 1`. The diagonal of `ℤ/2N × ℤ/2N` is a Lagrangian for
`q ⊕ (−q)`, so this pairing should be §1e's condensation of `⟨2N⟩ ⊕ ⟨−2N⟩` onto the hyperbolic
plane.

Not done: the separation property at squarefree
composite `N`, where the classical map `J_{k,N} → S⁺(Γ₀(4N))` is not injective without
Atkin–Lehner conditions; `N = 8, 9, 12` (open in the corpus); the anti-semion as a braiding over
its associator (§6 item 3). The pairing `φ = Σ_μ F_μθ_μ` as an `Mp₂(ℤ)`-invariant pairing is §1q.

## 1q. The Jacobi pairing as a condensation (`RankOneCondense`, 7 Dec 2026)

The owner's choice after §1p ("Pairing as condensation"). §1p left the Jacobi form
`φ = Σ_μ F_μθ_μ` as a pairing of two vectors with dual representations, and expected it to be §1e's
condensation of `⟨2N⟩ ⊕ ⟨−2N⟩` along the diagonal. It is, and the argument works for every
nondegenerate finite quadratic module `A`.

| Lean name | Statement |
|---|---|
| `negMod`, `negMod_eq`, `isNondegenerate_negMod` | `A(−1)`, the negated form, with the carrier of `A` reducibly (TauCeti's `neg` is not reducible) |
| `tensor`, `weilT_tensor`, `weilS_tensor`, `phase_prod`, `weilSMp_tensor` | on `u ⊗ v` the Weil `T`, the Weil `S` and the phase of `A ⊕ B` factor |
| `weilRep_tensor` | **`ρ_{A⊕B}(g)(u ⊗ v) = ρ_A(g)u ⊗ ρ_B(g)v`** for every `g ∈ Mp₂(ℤ)` |
| `diag`, `diagEquiv`, `isIsotropic_diag` | the diagonal `Δ = {(a, a)}` of `A ⊕ A(−1)` is isotropic: `q(a) − q(a) = 0` |
| `mem_diag_of_mem_orthogonalComplement` | **`Δ^⊥ = Δ`** for `A` nondegenerate: `b(a, c) − b(a', c) = 0` for all `c` forces `a = a'` |
| `subsingleton_orthogonalQuotient_diag`, `weilRep_apply_of_subsingleton` | so `Δ^⊥/Δ` is trivial, and so is its Weil representation (Gauss sum `1`, phase `1`) |
| `isotropicRes_diag_tensor` | condensing `u ⊗ v` along `Δ` gives `Σ_a u(a)v(a)` |
| `diagPair_weilRep` | **`Σ_a (ρ_A(g)u)(a)(ρ_{A(−1)}(g)v)(a) = Σ_a u(a)v(a)`**: `ρ_{A(−1)}` is the contragredient of `ρ_A` |
| `weilS_negMod_apply`, `weilS_weilS_negMod` | `S_{A(−1)} = S_A C` and `S_A S_{A(−1)} = 1` |
| `rep_apply_eq_of_mslash`, `mslash_eq_self_of_s_t` | an invariant `F` moves by `ρ(g)F(τ) = m(g, τ)F(gτ)`; invariance under `s` and `t` is invariance under `Mp₂(ℤ)` |
| `mslash_pair` | **a form of weight `a/2` for `ρ_A` paired with one of weight `b/2` for `ρ_{A(−1)}` is a scalar form of weight `(a + b)/2`** |
| `posRep`, `phase_posModule`, `weilT_posModule_apply`, `posRep_t_apply` | the Weil representation of `⟨2N⟩`: phase `e(1/8)`, `t ↦ diag e(μ²/4N)` |
| `thetaIndex_add_one`, `thetaVec_T` | `θ_μ(τ + 1, z) = e(μ²/4N)θ_μ(τ, z)`: the theta vector is `t`-covariant |
| `thetaVec_S` | **`θ(−1/τ, z/τ) = √τ e(Nz²/τ) ρ(s)θ(τ, z)`** |
| `mslash_thetaVec_zero` | the theta-null vector is a form of weight `½` for `ρ` |
| `pair_posRep_dualRep`, `jacobiFun_eq_pair` | `diagPair_weilRep` for `⟨2N⟩ ⊕ ⟨−2N⟩`; `φ` is the diagonal pairing of `θ` with `F` |
| `jacobiFun_S_of_mslash` | **the Jacobi `S`-law `φ(−1/τ, z/τ) = τ^{k+1}e(Nz²/τ)φ(τ, z)` from the condensation** |
| `jacobiFormOfMslash`, `jacobiFormOfMslash_eq` | the Jacobi form built this way; it is the corpus's `CompData.toJacobiForm` (`rfl`) |
| `mslash_jacobiFun_zero` | **`φ(τ, 0)` is a modular form of weight `k + 1`**: invariant under every `g ∈ Mp₂(ℤ)` |

The proof, in one line: `A ⊕ A(−1)` is metabolic with the diagonal as Lagrangian, so it condenses
onto the trivial module; condensation intertwines the Weil representations (§1e, 1.94), the
representation of `A ⊕ A(−1)` on `u ⊗ v` is the tensor product, and the condensed `u ⊗ v` is the
pairing. For the Jacobi form, the corpus's `sum_thetaIndex_S` (the `S`-law of the theta vector as a
Fourier sum) inverts by `S_{⟨2N⟩}S_{⟨−2N⟩} = 1` to `θ(−1/τ, z/τ) = √τ e(Nz²/τ)ρ(s)θ`; the
components move by `(√τ)^{2k+1}ρ*(s)`; the pairing absorbs `ρ(s)` and `ρ*(s)`, and
`(√τ)^{2k+2} = τ^{k+1}`.

The reading. The two sides carry central charges `+1` and `−1`, phases `e(±1/8)` and weights `½`
and `k + ½`; the pairing adds them to `0`, `1` and `k + 1`. On the lattice side the diagonal glues
`⟨2N⟩ ⊕ ⟨−2N⟩` to an even unimodular lattice of signature `(1, 1)`, the hyperbolic plane `U`, whose
discriminant form is the trivial module reached here. At `N = 1` the two modules are the semion and
the anti-semion: their product is the double semion, the diagonal is its boson `ss̄`
(`θ = i · (−i) = 1`), and condensing it leaves the trivial theory. So a Jacobi form of index `1` is
that condensation applied to a theta vector and a plus-space vector (S49's parity: the two halves
meet in the trivial sector). `mslash_pair` holds for every `A`: any vector-valued form for `ρ_A`
pairs with any form for `ρ_{A(−1)}`.

Not done: the gluing `⟨2N⟩ ⊕ ⟨−2N⟩ ⊂ U` on the lattice side (§6 item 4, transport of
`A_M ≅ H^⊥/H`); the hermitian form of the duality (`ρ_{A(−1)} = conj ρ_A`, which with unitarity
gives `diagPair_weilRep` again); lattice index `L` in place of `⟨2N⟩`, where the theta vector of §1d
carries `S` and `T` at `z = 0` but the `z`-dependence is not in Lean (done in §1r).

## 1r. Jacobi forms of lattice index (`LatticeJacobi`, 7 Dec 2026)

The owner's choice after §1q ("lattice index first"). §1q left one item: replace `⟨2N⟩` by a lattice
`L` of any rank, with the elliptic variable `z` in `E ⊗ ℂ`, encoded as `E × E` (`z = z₁ + iz₂`),
where §1d had the theta vector only at `z = 0`. The quadratic form extends complex-bilinearly:
`⟨x, z⟩ = ⟪x, z₁⟫ + i⟪x, z₂⟫` and `q(z) = ⟨z, z⟩/2`. Commit `99e2b7f`.

| Lean name | Statement |
|---|---|
| `cinner`, `csmul`, `cq`, `eq_tau_mul_sub`, `cq_tau_mul_sub` | the complexified pairing, scalars and form; every `z` is `τw − a` with `a, w ∈ E` when `Im τ ≠ 0` |
| `jterm`, `jtheta`, `jtheta_zero`, `summable_jterm` | `θ_{v+L}(τ, z) = Σ_{ℓ∈L} e(‖v + ℓ‖²τ/2 + ⟨v + ℓ, z⟩)`; at `z = 0` TauCeti's `thetaCoset` |
| `modGauss`, `fourier_modGauss` | the modulated Gaussian `exp(−b‖y‖² + 2πi⟪w, y⟫)` is a Schwartz function, with Mathlib's Fourier transform |
| `jtheta_S_smul` | **`θ_{v+L}(−1/τ, z/τ) = (covol L)⁻¹(−iτ)^{n/2} e(q(z)/τ) Σ_{m∈L^∨} e(−⟪v, m⟫) e(‖m‖²τ/2 + ⟨m, z⟩)`** (Poisson) |
| `jthetaClass`, `tsum_jterm_fiber`, `tsum_pairingChar_mul_jterm` | coset classes `γ ∈ L^∨/L`, and the dual sum split into cosets |
| `jtheta_elliptic`, `jthetaClass_elliptic` | **`θ_{γ+L}(τ, z + τℓ + n) = e(−‖ℓ‖²τ/2 − ⟨ℓ, z⟩)θ_{γ+L}(τ, z)`** for `ℓ, n ∈ L`, `L` integral |
| `jthetaVec`, `jthetaVec_zero`, `jthetaVec_one_vadd` | the vector `(θ_{γ+L}(τ, z))_γ` for even `L`; at `z = 0` §1d's `thetaVec`; `T` acts by `weilT` |
| `jthetaVec_S_smul_cpow`, `jthetaVec_S_smul_mp` | **`Θ(−1/τ, z/τ) = (−iτ)^{n/2} e(q(z)/τ) S Θ(τ, z)`**, and with `√τ` and `weilSMp` |
| `jthetaVec_s`, `jthetaVec_t` | the same as the metaplectic Weil representation `ρ_L(s)`, `ρ_L(t)` (TauCeti's `weilRep`) |
| `jacobiPair`, `jacobiPair_elliptic`, `jacobiPair_T`, `jacobiPair_S` | **`φ = Σ_γ θ_{γ+L}F_γ` with `F` invariant in weight `b/2` for `ρ_{L(−1)}` has the Jacobi laws of weight `(n + b)/2` and index `L`** (§1q's `diagPair_weilRep`) |
| `mslash_jacobiPair_zero` | `φ(τ, 0)` is a scalar form of weight `(n + b)/2` for `Mp₂(ℤ)` |
| `jtheta_csmul_real` | **on the line `z = wv` the theta function is the corpus's `Siegel.jacobiThetaL L τ w v`** (`ThetaCoupled.lean`) |
| `summable_cexp_lineExpMap`, `differentiableAt_jacobiThetaL` | `ϑ_L(τ; w, v)` converges and is holomorphic in `(τ, w)` on `ℍ × ℂ` (Mathlib's `hasFDerivAt_tsum_of_isPreconnected`) |
| `lineIndex`, `lineIndex_spec`, `lineCoef` | for even `L` and `α ∈ L`: `‖u‖² = 2n`, `⟪u, α⟫ = r` exactly (polarisation); `c(n, r) = #{u : ‖u‖² = 2n, ⟪u, α⟫ = r}` |
| `hasSum_jacobiThetaL_line`, `sq_le_of_lineCoef_ne_zero` | **`ϑ_L(τ; w, α) = Σ c(n, r)qⁿζʳ` with `c(n, r) = 0` unless `r² ≤ 4nm`**, `‖α‖² = 2m` (Cauchy–Schwarz) |
| `jtheta_S_smul_of_isUnimodular`, `jtheta_T_of_isEven` | for even unimodular `L` the vector is a scalar: `θ_L(−1/τ, z/τ) = (−iτ)^{n/2}e(q(z)/τ)θ_L(τ, z)` |
| `e8`, `isEven_e8`, `isUnimodular_e8`, `e8Theta_zero` | TauCeti's real model of `E₈`; **`θ_{E₈}(τ, 0) = E₄(τ)`** |
| `e8Theta_S`, `e8Theta_T`, `e8Theta_elliptic` | **`θ_{E₈}(τ, z)` has weight 4 and lattice index `E₈`**: `θ(−1/τ, z/τ) = τ⁴e(q(z)/τ)θ(τ, z)` |
| `exists_root_e8` | `E₈` has a root (`‖α‖² = 2`) |
| `e8Line`, `e8Line_S`, `e8Line_T`, `e8Line_elliptic`, `e8Line_modular` | the line `θ_{E₈}(τ, wα)` has the full `SL₂(ℤ)` Jacobi law of weight 4 and index `‖α‖²/2` (corpus `modular_of_S_T`) |
| `e8LineJacobi` | **the line is a corpus `Siegel.JacobiForm 4 m`**: all five fields |
| `lineCoef_e8_root` | for a root, `#{u ∈ E₈ : ‖u‖² = 2n, ⟪u, α⟫ = r}` depends only on `4n − r²` (corpus `jc_indexOneC`) |

The proof of the `S`-law, in one line: write `z = τw − a`; the summand at `−1/τ` is the translate
by `a` of `exp(πiσ‖y‖² + 2πi⟪w, y⟫)`, a Schwartz function with Fourier transform
`(−iτ)^{n/2} exp(−πiτ‖w − m‖²)`; TauCeti's Poisson formula over `L` and `L^∨` gives the dual sum,
and the leftover phase is `e(q(z)/τ)` (`cq_tau_mul_sub`). The vector law then needs only the coset
splitting of TauCeti's `z = 0` proof, with the elliptic term carried along. The root line's
expansion groups the terms by `(‖u‖²/2, ⟪u, α⟫)` (Mathlib's `HasSum.tsum_fiberwise`); each fibre
lies in a norm shell, which is finite (TauCeti's `finite_shell`).

The reading. The elliptic variable lives in the complexified space `E ⊗ ℂ`, and `θ_L(τ, ·)` is a
theta function on the abelian variety `(E ⊗ ℂ)/(L + τL)`, polarised by the form of `L`: the
elliptic law is the factor of automorphy of that line bundle, and the index is the
polarisation. The `S`-law is Fourier duality between `L` and `L^∨`, so the discriminant module
`L^∨/L` decides everything: when it is trivial (`E₈`), the vector of §1d collapses to one function,
and `θ_{E₈}(τ, z)` is a Jacobi form by itself. Restriction to a line `ℂα` pulls the index back
from the form of `L` to the number `‖α‖²/2`; for a root this is index `1`, weight `4`, the classical
`E_{4,1}`. Under that restriction, the elliptic law for `ℓ = lα` is the translation `u ↦ u + lα`
of the lattice, `(n, r) ↦ (n + rl + l², r + 2l)` on coefficients, and its orbits are the classes
of `4n − r²` (the corpus's index-one theory). The pairing `jacobiPair` is §1q's condensation with
`L` in place of `⟨2N⟩`: a vector-valued form for `ρ_{L(−1)}` paired with the theta vector of `L`.

Classical links our route reached (no novelty claimed): the `S`-law of the lattice theta function
with an elliptic variable (Eichler and Zagier 1985, §5 for rank one; Borcherds 1998, Theorem 4.1
`[memory]`; Gritsenko 2018, Jacobi forms of lattice index `[memory]`); `θ_{E₈}(τ, z)` as the
weight-4 Jacobi form of index `E₈` (the standard example in Gritsenko's and Sakai's work on
`W(E₈)`-invariant Jacobi forms `[memory]`); the root line as `E_{4,1}` (Eichler and Zagier 1985,
§2 and §7 `[memory]`; not identified in Lean).

Not done:
- holomorphy of `θ_L(τ, z)` in all of `z ∈ E ⊗ ℂ` (proved on every complex line, through
  `jacobiThetaL`);
- a structure for Jacobi forms of lattice index (the corpus's `JacobiForm k m` is scalar index);
  §1r states the laws, not a type;
- the identification `e8LineJacobi = E_{4,1}` for a root (done in §1s);
- the equality of the 240 root lines (done in §1s, from `dim J_{4,1} = 1`);
- non-unimodular examples of `jacobiPair` (`D₈`, `A₂`) with explicit vector-valued `F`;
- the lattice gluing `⟨2N⟩ ⊕ ⟨−2N⟩ ⊂ U` (§1q, still open).

## 1s. `J_{4,1}` is the `E₈` root line (`JacobiFourOne`, `JacobiMul`, 7 Dec 2026)

The owner's choice after §1r ("your pick, the E_4,1 identification"). §1r made the root line
`φ_α(τ, w) = θ_{E₈}(τ, wα)` a corpus `JacobiForm 4 1`; here every Jacobi form of weight 4 and index
1 is a multiple of it. Commit `570af34`. `JacobiMul` (the product with a modular form) was written
by a subagent from a brief and checked here.

| Lean name | Statement |
|---|---|
| `lineCoef_e8_zero_zero`, `hasSum_e8Line` | the constant coefficient of `φ_α` is `1`; its `(n, r)` expansion as a function on `ℂ × ℂ` |
| `jacobiFourOne_coef` | **every `φ ∈ J_{4,1}` with coefficients `c` has `c(n, r) = c(0, 0)·#{u ∈ E₈ : ‖u‖² = 2n, ⟪u, α⟫ = r}`** |
| `jacobiFourOne_eq`, `exists_eq_smul_e8Line` | **`φ = c(0, 0)·φ_α`: `J_{4,1} = ℂ·E_{4,1}`, with `E_{4,1} = θ_{E₈}(τ, zα)`** |
| `e8Line_root_eq`, `lineCoef_root_eq` | **the 240 root lines are one function; the counts do not depend on the root** |
| `card_roots_e8`, `fjCoeff_two_thetaE8` | **the first Fourier–Jacobi coefficient of `Θ⁽²⁾_{E₈}` is `240·E_{4,1}`** (corpus `fjCoeff_thetaModularForm`) |
| `fjCoeff_zero_thetaE8` | the zeroth is `E₄`: `Θ⁽²⁾_{E₈} = E₄(τ) + 240E_{4,1}(τ, z)e^{2πiτ′} + ⋯` |
| `jacobiOne_eq_zero_of_odd` | `J_{k,1} = 0` for odd `k` |
| `JacobiMul.modularForm_ofComplex_modular` | `g((pτ + q)/(rτ + s)) = (rτ + s)ʲg(τ)` on `ℂ`, every `(p q; r s) ∈ SL₂(ℤ)` |
| `JacobiMul.mulForm`, `hasSum_mulForm`, `mulCoef` | **`g·φ` is a corpus `JacobiForm (j + k) m`** for `g ∈ M_j`, `m > 0`, coefficients `Σ_{i ≤ n} a(i)c(n − i, r)` (Cauchy product) |
| `JacobiMul.exists_modularForm_coeff_zero_eq_one` | `E₄ᵃE₆ᵇ` has constant term 1 in every even weight `w ≥ 0`, `w ≠ 2` (S55's `mono`) |
| `jacobiOneCoeffs`, `indexOneC_mem_jacobiOneCoeffs` | the full space of index-one coefficient functions, next to the corpus's cusp space |
| `sub_smul_mem_jacobiCuspCoeffs`, `splitEquiv` | `d − d(0)e` is cusp when `e(0) = 1`: `J_{k,1} ≅ ℂ × J^cusp_{k,1}` |
| `finrank_jacobiOneCoeffs` | **`dim J_{k,1} = dim M_k + dim S_{k+2}`** for even `k ≥ 4`, `k ≠ 6` |

The proof, in one line: `φ − c(0, 0)φ_α` has coefficients `d(4n − r²)` with `d(N) = 0` for
`N < 0` (the support `r² ≤ 4n`) and `d(0) = c(0, 0) − c(0, 0)·1 = 0`, so it is a Jacobi cusp
form; the corpus's Taylor argument (`jacobi_one_eq_zero_of_low`: `χ₀ = φ(·, 0)` in `S₄`,
`χ₂ = ∂²_zφ(·, 0)` in `S₆`, and `χ₀ = χ₂ = 0` forces `d = 0`) kills it because `S₄ = S₆ = 0`. The
same splitting in weight `k` uses `E₄ᵃE₆ᵇ·E_{4,1}` as the element with `c(0, 0) = 1`, and the
corpus's `finrank_jacobiCuspCoeffs` (`dim J^cusp_{k,1} = dim S_k + dim S_{k+2}`) gives the rest.

The reading. Two counting facts about `E₈` come out of one dimension count. The numbers
`#{u ∈ E₈ : ‖u‖² = 2n, ⟪u, α⟫ = r}` depend only on `4n − r²` (§1r, the elliptic law) and not on the
root `α` (here, `dim J_{4,1} = 1`). Classically the second is the transitivity of the Weyl group on
the roots; here no group acts, and the modular form does the work. Summed over the 240 roots, the
same line is the first Fourier–Jacobi coefficient of the genus-two theta series, so the corpus's
S46 cone (`Θ⁽²⁾ → Θ⁽¹⁾ = E₄` under Siegel's `Φ`) now has its next term:
`Θ⁽²⁾_{E₈} = E₄ + 240·E_{4,1}e^{2πiτ′} + ⋯`. Witt's theorem `Θ⁽²⁾_{E₈} = E⁽²⁾₄` would make
`240·E_{4,1}` the first Fourier–Jacobi coefficient of the Siegel Eisenstein series of S65, whose
coefficient at `(n, r/2; r/2, 1)` is `−60480·H(3, 4n − r²)` (Maass; Eichler and Zagier
1985, §6 `[memory]`). The script
`scripts/numerics/e8_root_line_cohen.py` checks, exactly, that `c(n, r) = −252·H(3, 4n − r²)` for
`n ≤ 4` (27 coefficients; `H(3, N) = L(−2, χ_D)·Σ_{d∣f} μ(d)χ_D(d)d²σ₅(f/d)`, `−N = Df²`), that the
counts agree for two different roots, and that `240·c(n, r)` is that Siegel coefficient. This is
calibration, not proof. The fibre is then: `E₈` → `θ_{E₈}(τ, z)` → `E_{4,1}` → `Θ⁽²⁾_{E₈}` →
`H(3, N)` → `L(−2, χ_D)`, the weight-4 analogue of the Hub's `H(n₀f²) = L(0, χ)·((μχ) ⋆ σ₁)(f)`.

Classical links our route reached (no novelty claimed): `dim J_{4,1} = 1` and `E_{4,1}` as the
`E₈` root line (Eichler and Zagier 1985, Theorem 3.5, §2 and §7 `[memory]`); `J_{k,1} = 0` for odd
`k` (ibid., §2 `[memory]`); `dim J_{k,1} = dim M_k + dim S_{k+2}` (ibid., Theorem 3.5; the
decomposition `J_{k,1} = M_{k−4}E_{4,1} ⊕ M_{k−6}E_{6,1}` is Theorem 3.5 there `[memory]`);
`e_{4,1}(n, r) = H(3, 4n − r²)/ζ(−5)` (ibid., Theorem 2.1, with Cohen 1975 `[memory]`); the
Fourier–Jacobi expansion of `Θ⁽²⁾_{E₈} = E⁽²⁾₄` (Witt 1941; Eichler and Zagier 1985, §6 `[memory]`).

Not done:
- weight `6` in `finrank_jacobiOneCoeffs` (done in §1t: `E_{6,1}` from the heat operator);
- `J_{2,1} = 0` (the constant term of `φ(·, 0) ∈ M₂` is not reached by the corpus's
  `cuspFormOfQSeries`);
- `c(n, r) = −252·H(3, 4n − r²)` in Lean (calibrated only; needs Cohen's `H_{7/2}` as a modular
  form, or Witt's theorem with S65's coefficient formula);
- Witt's theorem `Θ⁽²⁾_{E₈} = E⁽²⁾₄` and the higher Fourier–Jacobi coefficients (`V_m E_{4,1}`);
- the items left in §1r (holomorphy in all of `E ⊗ ℂ`, a lattice-index type, `D₈`, `A₂`, gluing).

## 1t. The heat operator and `E_{6,1}` (`HeatOperator`, 7 Dec 2026)

The owner's request after §1s ("E₆,₁ via heat operator"). Commit `1cfca66`. The heat operator
`L = 8πi∂_τ − ∂_z²` multiplies `c(n, r)` by `−4π²(4n − r²)` and breaks the `S`-law by one term;
`E₂` has the matching defect, and the corrected operator raises the weight by two.

| Lean name | Statement |
|---|---|
| `hasDerivAt_tsum_exp_local` | termwise derivative of `Σ aᵢe^{wᵢt}` at `t₀` from `Σ‖aᵢ‖e^{Re(wᵢt₀) + R‖wᵢ‖} < ∞` for one `R > 0` |
| `hasDerivAt_affine` | **the derivative of an index-one expansion along every line `t ↦ (t, at + b)`**, termwise, when `d(N) = 0` for `N < 0` |
| `hasDerivAt_jT`, `hasDerivAt_along` | `∂_τf = Σ c(n, r)·2πin·e(nτ + rz)`; `d/dt f(t, wt) = ∂_τf + w∂_zf` |
| `S_law_dtau`, `S_law_dzz` | the `τ`-derivative (along `z = wτ`) and the second `z`-derivative of the `S`-law |
| `heat_S_law` | **`(Lf)(−1/τ, z/τ) = τ^{k+2}e(z²/τ)·(Lf + 4πi(2k − 1)/τ·f)`** for every weight `k ∈ ℤ` |
| `E2c_S`, `hasSum_E2c` | `E₂(−1/τ) = τ²E₂(τ) − 6iτ/π` and `E₂ = Σ cE2(i)qⁱ`, on `ℂ` |
| `heatCoef`, `jmul`, `mulCoef_jc`, `hasSum_heat`, `hasSum_E2_mul` | `L` and `E₂·` on discriminant functions: `d(N) ↦ −4π²N·d(N)` and `d(N) ↦ Σᵢ cE2(i)d(N − 4i)` |
| `modHeatCoef_mem` | **`L_k = L + (2π²(2k − 1)/3)E₂` maps `J_{k,1}` to `J_{k+2,1}`** |
| `eSixOne`, `eSixOne_mem`, `eSixOne_zero`, `eSixOne_apply` | **`E_{6,1} = (3/(14π²))·L₄E_{4,1}`**: constant term 1, `e₆(N) = −(6/7)N·e₄(N) + Σᵢ cE2(i)e₄(N − 4i)` |
| `jacobiSixOne_eq` | **`J_{6,1} = ℂ·E_{6,1}`** |
| `finrank_jacobiOneCoeffs_even` | **`dim J_{k,1} = dim M_k + dim S_{k+2}` for every even `k ≥ 4`** |

The proof. Joint holomorphy in `(τ, z)` is never used. At `z = wt` the `S`-law reads
`f(−1/t, w) = tᵏe(w²t)f(t, wt)`, and both sides are functions of `t` alone. They are differentiated
termwise along lines (`hasDerivAt_affine`: on the disc `|t − t₀| < Im t₀/2`, dominated by two
shifted copies of the corpus's `summable_norm_jc`, one for each sign of `r`). Putting `w = z/τ`
gives `∂_τf` at `(−1/τ, z/τ)`; two `z`-derivatives of the `S`-law (the corpus's `chi2_S` did this at
`z = 0`; here at every `z`) give `∂²_zf` there. In `8πi∂_τ − ∂²_z` the `z²`-terms cancel because
`(8πi)(2πi) = (4πi)²`, and the anomaly `4πi(2k − 1)τ^{k+1}e(z²/τ)f` is what is left. Mathlib's
`E2_slash_action` at `S` gives `E₂` the defect `−6iτ/π`, and `β·6/π = 4π(2k − 1)` fixes
`β = 2π²(2k − 1)/3`. On coefficients, `(8πi)(2πin) − (2πir)² = −4π²(4n − r²)`, and `E₂·` is
`JacobiMul`'s Cauchy product rewritten on discriminants. For `k = 4`, `β = 14π²/3` is the constant
term of `L₄E_{4,1}`; dividing by it gives `E_{6,1}`, and §1s's splitting with `e = e₆` gives
`dim J_{6,1} = 1 + dim S₆ + dim S₈ = 1`.

The reading (not in Lean). With `D = (2πi)⁻¹∂_τ` and `D_z = (2πi)⁻¹∂_z`,
`L_k = −16π²·(D − D_z²/4 − ((k − ½)/12)E₂)`. The operator `D − D_z²/4` kills the index-one theta
functions `θ_μ = Σ_{r ≡ μ (2)} q^{r²/4}ζʳ` (S22's `jacobiTheta₂_heat` is this heat equation in
rank one), and `D − ((k − ½)/12)E₂` is the Serre derivative in weight `k − ½` (Mathlib's
`serreDerivative`, the corpus's `SerreDerivative/`). So, through the theta decomposition
`φ = h₀θ₀ + h₁θ₁` (§1q's pairing), `L_k` is `−16π²` times the Serre derivative of the
half-integral-weight components, and the anomaly `4πi(2k − 1)/τ` is the `E₂`-defect in weight
`k − ½`. The coefficients show it: `−4π²N = −16π²·(N/4)`, and `N/4` is the exponent of `q` in
`h_μ = Σ d(N)q^{N/4}`.

The script `scripts/numerics/e6_heat_operator_cohen.py` recounts `e₄` on `E₈`, forms `e₆` by
`eSixOne_apply`, and checks exactly that `e₆(N) = −132·H(5, N)` for `N ≤ 16` (Cohen's numbers,
`ζ(−9) = −1/132`): `e₆ = 1, −88, −330, −4224, −7524, −30600, −46552, −130944, −169290` at
`N = 0, 3, 4, 7, 8, 11, 12, 15, 16`. This is calibration, not proof. The fibre continues:
`E₈` → `E_{4,1}` → (Serre derivative of the weight-`7/2` components) → `E_{6,1}` → `H(5, N)` →
`L(−4, χ_D)`. The two generators of `J_{ev,1}` over `M_*` now both come from `E₈`.

Classical links our route reached (no novelty claimed): the heat operator
`L_m = 8πim∂_τ − ∂²_z`, its anomaly and its `E₂`-modification `J_{k,m} → J_{k+2,m}` (Eichler and
Zagier 1985, §3 `[memory]`; index 1 here); `J_{6,1} = ℂE_{6,1}` and
`dim J_{k,1} = dim M_k + dim S_{k+2}` for all even `k` (ibid., Theorem 3.5 `[memory]`);
`e_{6,1}(n, r) = H(5, 4n − r²)/ζ(−9)` (ibid., Theorem 2.1; Cohen 1975 `[memory]`; calibration
only); the Serre derivative (Serre 1973 `[memory]`; Mathlib) in the reading.

Not done:
- index `m > 1`: done in §1u (`HeatIndex`, every `m ∈ ℂ` and every coefficient function);
- the Serre-derivative reading in Lean: done in §1u, for cusp forms of every index `N`;
- `L_k` on the corpus's `JacobiForm`: done in §1u for cusp forms of even weight
  (`exists_heat_jacobiForm`); open for forms that are not cusp forms;
- `e_{4,1}`, `e_{6,1}` as Cohen numbers in Lean, and `J_{2,1} = 0`;
- `E_{6,1}` as the Jacobi Eisenstein series `Σ_{Γ_∞^J\Γ^J} 1|_{6,1}γ`.

## 1u. The heat operator in every index, and the Serre-derivative reading (`HeatIndex`, `SerreHeat`, 7 Dec 2026)

The owner's request after §1t ("investigate the Serre-derivative reading and continue pushing for
the more general identities"). Commit `57aac4d`. `HeatIndex.lean` redoes §1t for every index
`m ∈ ℂ` and every coefficient function `c(n, r)`; `HeatOperator.lean` now derives §1t's index-one
statements from it. `SerreHeat.lean` proves §1t's reading: on the theta components, the modified
heat operator is `−16π²N` times the Serre derivative in weight `k − ½`.

| Lean name (`HeatIndex`) | Statement |
|---|---|
| `hasDerivAt_line` | **termwise derivative along every complex line `t ↦ (pt + p₀, at + b)`**, for any `c(n, r)` with `c = 0` at `n < 0`, wherever `Im(pt₀ + p₀) > 0` |
| `hasDerivAt_tau`, `hasDerivAt_z`, `hasDerivAt_along`, `hasSum_dTau`, `hasSum_dZ` | `∂_τf`, `∂_zf` and `d/dt f(t, wt)` as series with coefficients `2πin·c`, `2πir·c` |
| `heat_S_law` | **`(L_mf)(−1/τ, z/τ) = τ^{k+2}e(mz²/τ)(L_mf + 4πim(2k − 1)/τ·f)`** for `L_m = 8πim∂_τ − ∂²_z`, every `k ∈ ℤ`, `m ∈ ℂ` |
| `heatOp`, `modHeatOp`, `heatC`, `modHeat`, `heatBeta` | `L_m` and `L_{k,m} = L_m + βE₂`, `β = 2π²m(2k − 1)/3`, on functions and on coefficients: `c(n, r) ↦ −4π²(4mn − r²)c(n, r) + βΣᵢ cE2(i)c(n − i, r)` |
| `hasSum_heat`, `hasSum_E2_mul`, `hasSum_modHeat` | the expansions of `L_mf`, `E₂f` and `L_{k,m}f` |
| `modHeatOp_S` | **`L_{k,m}f` has the `S`-law of weight `k + 2`** |
| `sLawCoeffs`, `modHeat_mem` | the submodule of `S`-law expansions of weight `k` and index `m`, and **`L_{k,m}` maps it to weight `k + 2`** |

| Lean name (`SerreHeat`) | Statement |
|---|---|
| `serreC`, `serreC_comp_ofComplex` | `ϑ_wh = (2πi)⁻¹h′ − (w/12)E₂h` on `ℂ`; on `ℍ` it is Mathlib's `serreDerivative` |
| `serreC_S` | **equivariance in every weight `w ∈ ℂ`, for every matrix multiplier**: if `h_μ(−1/τ) = j(τ)Σ_ν M_{μν}h_ν(τ)` and `j′ = (w/τ)j`, then `ϑ_wh_μ(−1/τ) = τ²j(τ)Σ_ν M_{μν}ϑ_wh_ν(τ)` |
| `hasDerivAt_sFactorLevel`, `sFactorLevel_add_two` | the weight factor `j(σ) = σᵏ(−2Niσ)^{−1/2}` of the components has `j′ = ((k − ½)/σ)j`, and `σ²j_k = j_{k+2}` |
| `hasDerivAt_qser`, `hasSum_qmul` | termwise derivative of `Σ b(n)e(nx)`; Cauchy product with `Σ aᵢe(iLx)` |
| `serreB`, `hasSum_serreB`, `serreFam`, `comp_serreFam` | **the family `ϑ_wF_μ` as a `CompData`**, coefficients `b′_μ(D) = (D/4N)b_μ(D) − (w/12)Σᵢ cE2(i)b_μ(D − 4Ni)` |
| `sLaw_serreFam`, `heatJacobiForm` | **the `S`-law of weight `k` passes to weight `k + 2` under `ϑ_{k−½}`**; the result is a corpus `JacobiForm (k + 2) N` |
| `modHeat_jc`, `modHeatOp_jacobiFun`, `modHeatOp_eq_sum` | **`L_{k,N}(Σ_μ F_μθ_μ) = −16π²N·Σ_μ(ϑ_{k−½}F_μ)θ_μ`**, on coefficients and on functions |
| `exists_heat_jacobiForm` | **for every Jacobi cusp form `φ` of even weight `k` and index `N`, `L_{k,N}φ = −16π²N·ψ` with `ψ` a Jacobi cusp form of weight `k + 2`** |

The proof. In `HeatIndex` the domination of `hasDerivAt_line` uses only the absolute convergence of
the expansion itself (from the `HasSum` hypothesis, by `summable_norm_iff` in finite dimension), at
`τ₁ = i(y − R‖p‖)` and `z = i(Im(at₀ + b) ∓ R‖a‖)`, with `y = Im(pt₀ + p₀)` and
`R = y/(2(‖p‖ + 1))`. Nothing uses the corpus's `jc`, the elliptic law, or integrality of `m`; the
constant is fixed by `β·6/π = 4πm(2k − 1)`. In `SerreHeat`, differentiating the multiplier law at
`τ` gives `h′_μ(−1/τ) = τ²((w/τ)jΣMh + jΣMh′)`. In `ϑ_wh_μ(−1/τ)` the derivative of `j`
contributes `(2πi)⁻¹wτ·jΣMh` and the `E₂`-defect `−6iτ/π` contributes `(w/12)(6iτ/π)·jΣMh`;
these cancel because `1/(2πi) + i/(2π) = 0`. The weight factor: `Re(−2Niσ) = 2N Im σ > 0`, so
`u^{1/2}` (`u = −2Niσ`) has derivative `u^{1/2}/(2σ)`. A component
`F_μ = Σ_D b_μ(D)e(Dτ/4N)` is differentiated termwise, and `E₂F_μ` is a Cauchy product
reindexed by `(D, i) ↦ (i, D − 4Ni)`, with finite fibres since `b_μ = 0` at `D ≤ 0`. The new family
keeps the support `D ≡ −μ² (4N)` and the symmetry `b_{−μ} = b_μ`, and its absolute summability
comes back from the convergent series. With `j = sFactorLevel N k`, the corpus's phase matrix
`e(2μν/4N)` and `σ²j_k = j_{k+2}`, `serreC_S` is the `S`-law of weight `k + 2`. The reading is a
coefficient identity: with `D = 4Nn − r²`, `−16π²N·(D/4N) = −4π²D`,
`16π²N(k − ½)/12 = 2π²N(2k − 1)/3 = β`, and the two `E₂`-sums agree after extending both to
`i ≤ n + D` (as §1t's `mulCoef_jc`). Uniqueness of the expansion gives the function identity, and
`exists_heat_jacobiForm` runs it through the corpus's `CompData.ofJacobi`.

What the reading says. The anomaly of the heat operator is the `E₂`-defect of the theta
components. In `D = (2πi)⁻¹∂_τ`, `D_z = (2πi)⁻¹∂_z`,
`L_{k,N} = −16π²N(D − D_z²/4N − ((k − ½)/12)E₂)`, and `D − D_z²/4N` kills every `θ_μ` (the heat
equation of theta). Lean never differentiates `θ_μ`: on `qⁿζʳ` the operator `D − D_z²/4N` is
multiplication by `(4Nn − r²)/4N = D/4N`, the exponent of `q` in `h_μ`. So the heat equation of
theta is the statement that `qⁿζʳ` and `q^{D/4N}` carry the same `D`-eigenvalue. `serreC_S` is the
Serre derivative of any vector-valued form with a multiplier, so it applies to the
Weil-representation components of §1p and §1q. The fibre of §1t,
`E₈ → E_{4,1} → ϑ_{7/2} → E_{6,1}`, now has a Lean step for its middle arrow in every index, for
cusp forms.

Classical links our route reached (no novelty claimed): the heat operator `L_m`, its anomaly and
`L_m + βE₂ : J_{k,m} → J_{k+2,m}` in every index (Eichler and Zagier 1985, §3 `[memory]`); the
theta decomposition, with components vector-valued modular forms of weight `k − ½` for the dual
Weil representation (ibid., §5 `[memory]`); the Serre derivative and its equivariance (Serre 1973
`[memory]`; Mathlib has integer weight with scalar slash by all of `SL₂(ℤ)`); the identification of
the heat operator with the Serre derivative of the vector-valued components (standard in the
vector-valued literature `[memory]`).

Not done:
- `L_{k,N}` on corpus `JacobiForm`s that are not cusp forms (`CompData` has `b_μ(D) = 0` at
  `D ≤ 0`; `E_{4,1}` goes through §1t's index-one route);
- the elliptic law in `sLawCoeffs` (its coefficient form `c(n + lr + ml², r + 2ml) = c(n, r)` is
  preserved by `heatC` and by `mulCoef`, but is not stated);
- `L_{10,1}φ_{10,1}` as a multiple of `φ_{12,1}`: done in §1v (`(2π²/3)φ_{12,1}`); Rankin–Cohen
  brackets of Jacobi forms through `serreC_S`.

## 1v. `L_{10,1}φ_{10,1} = (2π²/3)φ_{12,1}`, and `χ₁₀` to `χ₁₂` (`HeatTenTwelve`, 7 Dec 2026)

The owner's pick after §1u ("Good pick let's join it up!"). Commit `9513f29`. §1u's theorem applied
to the corpus's `φ_{10,1}` (`phiTenForm`, the seed of `χ₁₀`), with the corpus's
`J^cusp_{12,1} = ℂφ_{12,1}` (`jacobi_twelve_one_eq`) fixing the image.

| Lean name | Statement |
|---|---|
| `exists_heat_phiTen` | `L_{10,1}φ_{10,1} = −16π²ψ` for a corpus `JacobiForm 12 1` `ψ` (`SerreHeat.exists_heat_jacobiForm`) |
| `modHeatCoef_phiTen`, `modHeatOp_phiTen` | **`L_{10,1}φ_{10,1} = (2π²/3)·φ_{12,1}`**, on discriminant functions and as functions |
| `phiTwelveC0_eq` | **`c₁₂(D) = −6D·c₁₀(D) + 19·Σᵢ cE2(i)·c₁₀(D − 4i)`**: no `π` left |
| `b_eq_smul_of_jc` | component families with proportional Jacobi coefficients have proportional `b_μ(D)` |
| `compTen`, `compTwelve`, `jc_serreFam_compTen` | the theta components of `φ_{10,1}`, `φ_{12,1}` (`CompData.ofJacobi`) |
| `serreC_compTen` | **`ϑ_{19/2}h^{(10)}_μ = −(1/24)·h^{(12)}_μ`**: the Serre derivative in weight `19/2` takes the components of `φ_{10,1}` to those of `φ_{12,1}` |
| `coeff₂_chiTwelveLift_heat` | **`χ₁₂` is the Maass lift of the seed `−6D·c₁₀(D) + 19Σᵢ cE2(i)c₁₀(D − 4i)`**, built from the seed of `χ₁₀` |

The proof. `SerreHeat.exists_heat_jacobiForm` at `N = 1`, `k = 10` gives `ψ` with
`L_{10,1}φ_{10,1} = −16π²ψ`; its coefficients are `−(16π²)⁻¹·modHeatCoef 10 c₁₀` (§1u with
`HeatOperator.modHeat_jc`). `jacobi_twelve_one_eq` says every cusp form of weight 12 and index 1
is `c₀(3)·φ_{12,1}`, so only the coefficient at `qζ` (`D = 3`) is needed:
`−4π²·3·c₁₀(3) + (38π²/3)·cE2(0)c₁₀(3) = 2π²/3`, the terms `c₁₀(3 − 4i)`, `i ≥ 1`, being zero.
Off `D ≡ 0, 3 (mod 4)` both sides vanish. Dividing by `2π²/3` gives the rational form. On the
components, `SerreHeat.modHeat_jc` gives `−16π²·(ϑ_{19/2}`-family`).jc = (2π²/3)·φ_{12,1}`'s `jc`,
so the coefficients `b_μ(D)` are proportional with ratio `−1/24`, and so are the `q`-series.

Hand check (calibration, Eichler–Zagier's tables `[memory]`): with `c₁₀(3, 4, 7, 8) = 1, −2, −16,
36`, the formula gives `c₁₂(4) = 48 − 38 = 10`, `c₁₂(7) = 672 + 19(−16 − 24) = −88`,
`c₁₂(8) = −1728 + 19(36 + 48) = −132`, matching `φ_{12,1} = (ζ + 10 + ζ⁻¹)q +
(10ζ² − 88ζ − 132 − 88ζ⁻¹ + 10ζ⁻²)q² + ⋯`; `c₁₂(4) = 10` is the corpus's `phiTwelveC0_four`.

What it joins. `χ₁₀ = Maass lift of c₁₀` (`coeff₂_chiTen`) and `χ₁₂ = Maass lift of c₁₂`
(`coeff₂_chiTwelveLift`) were two separate constructions (S66). Now
`c₁₂ = (3/(2π²))·L_{10,1}c₁₀`, so `χ₁₂`'s Fourier coefficients are
`A(n, r, m) = Σ_{d | (n, r, m)} d¹¹·c₁₂((4nm − r²)/d²)` with `c₁₂` written through `c₁₀` and the
divisor sums `σ(i)` of `E₂`. In the plus-space variable the identity reads
`g₁₂ = −24·((1/4)q d/dq − (19/24)E₂(4τ))g₁₀`, the Serre derivative in weight `19/2` on `Γ₀(4)`
(not in Lean). The two cusp generators of `J_{ev,1}` over `M_*` are joined by one differential
operator, as the two Eisenstein generators were in §1t.

Classical links (no novelty claimed): `J^cusp_{10,1} = ℂφ_{10,1}`, `J^cusp_{12,1} = ℂφ_{12,1}`,
and the cusp generators of `J_{ev,1}` (Eichler and Zagier 1985, §3 and §9 `[memory]`); the heat
operator (ibid., §3); the Maass lift (Maass 1979; ibid., §6 `[memory]`); `χ₁₀`, `χ₁₂` (Igusa
1962 `[memory]`).

Not done here; all three are done in §1w: the plus-space form `g₁₂ = −24ϑ⁺g₁₀` on `Γ₀(4)`; a
Siegel-side operator (`Δ = 4∂_τ∂_{τ'} − ∂_z²`, with the `E₂` term on the seed side);
`L_{12,1}φ_{12,1} = (10π²/3)E₄φ_{10,1}`, the next rung.

## 1w. The ladder in three pictures: Jacobi, plus space, Siegel (`HeatFourteen`, `HeatPlus`, `SiegelHeat`, 7 Dec 2026)

The owner left the order to me after §1v ("we probably want all of these and the Siegel-side
operator too"). I took the next rung first, then the two pictures, because each picture's
statement is general and the rung feeds both. Commits `ce44d4c` (weight 14, plus space),
`98538ba` (Siegel), `6a58b21` (calibration script).

**The next rung (`HeatFourteen`).** `J^cusp_{14,1} = ℂφ_{14,1}`, `φ_{14,1} = E₄φ_{10,1}` (corpus
`PhiFourteen`, `jacobi_line_eq`: `dim S₁₄ = 0`, `dim S₁₆ = 1`). At `D = 3`:
`−4π²·3 + (2π²·23/3) = 10π²/3`.

| Lean name | Statement |
|---|---|
| `modHeatCoef_phiTwelve`, `modHeatOp_phiTwelve` | **`L_{12,1}φ_{12,1} = (10π²/3)·E₄φ_{10,1}`** |
| `phiC14_eq` | `c₁₄(D) = −(6/5)D·c₁₂(D) + (23/5)·Σᵢ cE2(i)c₁₂(D − 4i)` |
| `serreC_compTwelve` | `ϑ_{23/2}h^{(12)}_μ = −(5/24)·h^{(14)}_μ` |
| `b_ofJacobi_disc`, `b_compFourteen`, `comp_compFourteen` | `h^{(14)}_μ = E₄·h^{(10)}_μ` (Cauchy product `SerreHeat.hasSum_qmul`) |
| `modHeatOp_congr_smul`, `serreC_congr_smul` | `L`, `ϑ` see only the upper half plane, and are linear |
| `modHeatOp_modHeatOp_phiTen` | **`L_{12,1}L_{10,1}φ_{10,1} = (20π⁴/9)·E₄φ_{10,1}`** |
| `serreC_serreC_compTen` | **`ϑ_{23/2}ϑ_{19/2}h_μ = (5/576)·E₄·h_μ`** for the theta components of `φ_{10,1}` |
| `coeff₂_chiFourteen_heat` | `χ₁₄` is the Maass lift of the heat image of `χ₁₂`'s seed |

**The plus space (`HeatPlus`).** For any component family of index `N`, with
`g(τ) = Σ_μ F_μ(4Nτ)` (`plusSum`; the corpus's plus form by `RankOnePlus.qser_plusOfMslash`) and
`ϑ⁺_w g = (4N)⁻¹(2πi)⁻¹g′ − (w/12)E₂(4Nτ)g` (`serrePlus`):

| Lean name | Statement |
|---|---|
| `plusSum_serreFam` | **`Σ_μ (ϑ_wF_μ)(4Nτ) = ϑ⁺_w g`**, every `N` |
| `qser_eq_plusSum` | index 1: the plus form is `Σ_D c₀(D)q^D` for discriminant coefficients `c₀` |
| `serrePlus_ten`, `serrePlus_twelve` | `ϑ⁺_{19/2}g₁₀ = −(1/24)g₁₂`, `ϑ⁺_{23/2}g₁₂ = −(5/24)g₁₄` |
| `qser_phiC14` | `g₁₄ = E₄(4τ)·g₁₀` |
| `serrePlus_serrePlus_ten` | **`ϑ⁺_{23/2}ϑ⁺_{19/2}g₁₀ = (5/576)·E₄(4τ)·g₁₀`** |

**The Siegel side (`SiegelHeat`).** `Δ = 4∂_τ∂_{τ'} − ∂_z²` multiplies `e(nτ + rz + mτ')` by
`−4π²(4nm − r²)`; on the Fourier–Jacobi coefficient of index `m` it is `8πim∂_τ − ∂_z²`.

| Lean name | Statement |
|---|---|
| `maassA_heatCoef`, `maassG_heatCoef` | **`𝒱_{k+2}(−4π²D·c) = −4π²(4nm − r²)·𝒱_k(c)`** on coefficients, every `k`, every seed |
| `dom_summable`, `hasDerivAt_line` | termwise derivative along any complex line in `ℍ₂`, for series with `A(n, r, m) = 0` unless `n, m ≥ 0` |
| `hasSum_detOp` | `Δ` acts termwise (`detOp`: iterated complex derivatives) |
| `hasSum_detOp_siegel` | **`ΔF = Σ −4π²(4nm − r²)A(n, r, m)e(nτ + rz + mτ')`** for every Siegel modular form of degree two |
| `hasSum_detOp_maass` | **`Δ ∘ 𝒱_k = 𝒱_{k+2} ∘ (heat part)`** as functions on `ℍ₂` |
| `coeff₂_chiTwelve_det` | `A₁₂(n, r, m) = −6(4nm − r²)A₁₀(n, r, m) + 19·𝒱₁₂(E₂φ_{10,1})(n, r, m)` |
| `chiTwelve_eq_detOp` | **`χ₁₂ = (3/(2π²))·Δχ₁₀ + 19·𝒱₁₂(E₂φ_{10,1})`**, the last series convergent |
| `coeff₂_chiFourteen_det`, `chiFourteen_eq_detOp` | **`χ₁₄ = (3/(10π²))·Δχ₁₂ + (23/5)·𝒱₁₄(E₂φ_{12,1})`** |

Termwise differentiation: at a point `q` of `ℍ₂` and a direction `v`,
`‖A(t)e(t, q)‖·e^{R|2π⟨t, v⟩|}` is bounded by the terms of the series at two points shifted by `−iR|v_j|` (the sign on `z`
chosen by the sign of `r`), which stay in `ℍ₂` for small `R` because `ℍ₂` is open; then the
corpus lemma `HeatIndex.hasDerivAt_tsum_exp_local` applies along the line. The mixed derivative
`∂_τ∂_{τ'}` is two such steps, the first holding on a neighbourhood (eventual equality).

There is no Siegel modular form of weight 2 in degree two, so `Δ` cannot be corrected
holomorphically on the Siegel side; the `E₂` term lives on the seed, as the coefficientwise Maass
lift `𝒱₁₂(E₂φ_{10,1})` of the quasi-Jacobi form `E₂φ_{10,1}` (its first Fourier–Jacobi coefficient
is `E₂φ_{10,1}`). Check at `(1, 1, 1)`: `−6·3·1 + 19·1 = 1 = A₁₂(1, 1, 1)`.

**The join: one second-order equation, and the semion (reading, calibrated).** Two rungs give the
theta components of `φ_{10,1}` a second-order modular linear differential equation,
`ϑ_{23/2}ϑ_{19/2}h = (5/576)E₄h`. Since `ϑ_{1/2}η = 0`, `u = h/η¹⁹` solves
`ϑ₂ϑ₀u = (5/576)E₄u`, whose indicial equation `x² − x/6 − 5/576 = 0` has roots `−1/24`, `5/24`:
central charge 1 and conformal weights `0, 1/4`, the data of `SU(2)₁`. The corpus's
`phiTen = −η¹⁸ϑ²` (`PhiTenOne`) gives `h_1 = η¹⁸θ_{1,0}`, `h_0 = −η¹⁸θ_{1,1}` with
`θ_{1,μ} = Σ_{r ≡ μ (2)} q^{r²/4}`, the theta constants of `⟨2⟩` (the semion of §1a, `cosetTheta`
of the Hub). So the two rungs of the heat ladder are the Mathur–Mukhi–Sen equation of the semion's
characters, and its monodromy is the Weil representation of `⟨2⟩`.
`scripts/numerics/heat_ladder_semion_check.py` checks exactly, for `D ≤ 80`: both rungs against
`φ_{10,1}`, `φ_{12,1}` built from Eichler–Zagier's `E_{4,1}`, `E_{6,1}` (Cohen's numbers
`[memory]`); `h_1 = η¹⁸θ_{1,0}`, `h_0 = −η¹⁸θ_{1,1}`; and the equation for `θ_{1,0}`, `θ_{1,1}`
to `q²²`. The identification `h = ±η¹⁸θ` and the equation for `θ` are in Lean in §1x.

Classical links (no novelty claimed): the cusp generators of `J_{ev,1}` and `φ_{10,1} = η¹⁸ϑ₁²`
(Eichler and Zagier 1985, §3, §9, Theorem 3.6); Kohnen's plus space (Kohnen 1980 `[memory]`); the
Maass lift and its Fourier–Jacobi form (Maass 1979; Eichler–Zagier §6 `[memory]`); the operator
`det(∂)` on Siegel forms (classical, `[memory]`); modular linear differential equations
(Kaneko–Zagier, Kaneko–Koike; Mathur, Mukhi and Sen 1988 `[memory]`).

Not done:
- `h^{(10)}_μ = ±η¹⁸θ_{1,1−μ}` and the semion equation `ϑ_{5/2}ϑ_{1/2}θ = (5/576)E₄θ`: done in
  §1x (`SemionTheta`);
- a geometric reading of `𝒱_k(E₂φ)` (quasi-modular Siegel forms of degree two);
- weight 16, where `J^cusp_{16,1}` is two-dimensional (`E₆φ_{10,1}`, `E₄φ_{12,1}`): done in §1y
  (`HeatSixteen`), as a `2 × 2` system;
- `L` against the Kohnen–Hecke operators on seeds.

## 1x. The semion in Lean: `h = ±η¹⁸θ_{1,·}` and the Mathur–Mukhi–Sen equation (`SemionTheta`, 7 Dec 2026)

The owner asked for the semion link of §1w in Lean. Commit `50ae42b`.

**The theta components.** The corpus expands `φ_{10,1} = −η¹⁸ϑ²` over `(j, a, b) ∈ ℕ × ℤ × ℤ`
(`PhiTenForm.hasSum_phiTen_triple`): the term `(j, a, b)` sits at
`(n, r) = (j + 1 + a(a+1)/2 + b(b+1)/2, a + b + 1)` with coefficient `−p_j e^{πi(a+b+1)}`, where
`p_j` are the coefficients of `∏(1 − qⁿ)¹⁸`. Fix `r`: the fibre over `(n, r)` is the line
`b = r − 1 − a` (`lineEquiv`), on which `4n − r² = 4j + 3 + (2a + 1 − r)²` (corpus
`disc_phiIdx`) and the coefficient is `−e^{πir}p_j`. Summing the line the other way (first over
`j` and `a`, as the product of `η¹⁸`'s `q`-series and a theta series) gives

  `Σ_n c(n, r)·e((4n − r²)τ/4) = −e^{πir}·η¹⁸·Σ_a e^{πi(2a + 1 − r)²τ/2}`.

The left side is the theta component `h_r` (`CompData.hasSum_comp`, index 1), and the last sum is
the Hub's coset theta `cosetTheta (r + 1)`, by the injective reindexing `a ↦ 2a + 1 − r`.

| Lean name | Statement |
|---|---|
| `lineEquiv`, `phiCoef_eq_line` | the fibre of `(j, a, b) ↦ (n, r)` is the line `a + b + 1 = r` |
| `cosetTheta_eq_lineTheta`, `summable_lineTerm` | `θ_{1,r+1} = Σ_a e^{πi(2a+1−r)²τ/2}` |
| `hasSum_phiCoef_line`, `hasSum_compTen`, `compTen_eq_line` | `h_μ = −e^{πiμ}η¹⁸θ_{1,μ+1}` |
| `compTen_one` | **`h₁ = η¹⁸θ_{1,0}`** |
| `compTen_zero` | **`h₀ = −η¹⁸θ_{1,1}`** |

**`η¹⁸` is Serre-flat.** Mathlib's `logDeriv_eta_eq_E2` gives `η′ = (πi/12)E₂η`
(`hasDerivAt_eta`), so `ϑ_{k/2}ηᵏ = 0` and `ϑ_{w+k/2}(ηᵏf) = ηᵏϑ_w f` for every `k`
(`serreC_eta_pow_mul`). The ladder's `ϑ_{23/2}ϑ_{19/2}h = (5/576)E₄h` (§1w) then divides by
`±η¹⁸`:

| Lean name | Statement |
|---|---|
| `hasDerivAt_eta` | `η′ = (πi/12)E₂η` on `ℍ` |
| `serreC_eta_pow_mul` | **`ϑ_{w+k/2}(ηᵏf) = ηᵏϑ_w f`**, every `k ∈ ℕ`, `w ∈ ℂ` |
| `differentiableAt_serreC`, `differentiableAt_cosetTheta` | Serre derivatives of holomorphic functions are holomorphic; `θ_{1,μ} = ±h/η¹⁸` is holomorphic |
| `serreC_serreC_cosetTheta` | **`ϑ_{5/2}ϑ_{1/2}θ_{1,μ} = (5/576)E₄θ_{1,μ}`**, both `μ` |
| `semionChar`, `serreC_serreC_semionChar` | **`χ_μ = θ_{1,μ}/η` solve `ϑ₂ϑ₀χ = (5/576)E₄χ`**, i.e. `(D² − (1/6)E₂D − (5/576)E₄)χ = 0`, `D = q d/dq` |
| `indicial_semion` | `x² − x/6 − 5/576 = 0 ⟺ x ∈ {−1/24, 5/24}` |

So the two rungs of the heat ladder on `φ_{10,1}` are, as theorems, the Mathur–Mukhi–Sen equation
of `χ₀ = q^{−1/24}(1 + ⋯)` and `χ₁ = 2q^{5/24}(1 + ⋯)`: `c = 1`, `h ∈ {0, 1/4}`, the characters
of `SU(2)₁`. The `S`-law of the coset thetas is in the corpus in semion form
(`Metaplectic.wordWeight_cosetTheta_S_smul_cpow`, length 1), so the two solutions transform by
the Weil representation of `⟨2⟩`.

Proof route. No coefficient is compared one at a time: the regrouping is one application of
`HasSum.sigma` along the fibres of `(j, a) ↦ n`, after `HasSum.mul` of `η¹⁸`'s Taylor series and
the line theta (absolute convergence by `summable_mul_of_summable_norm`). Holomorphy of
`θ_{1,μ}` comes from the component it divides (`CompData.differentiableAt_comp`).

Classical links (no novelty claimed): `φ_{10,1} = η¹⁸ϑ₁²` and its theta decomposition
(Eichler–Zagier 1985, Theorem 3.6 `[memory]`); `η′/η = (πi/12)E₂` (classical; Mathlib's
`logDeriv_eta_eq_E2`), whose case `k = 24` of the Serre-flat factor is Mathlib's
`serreDerivative_discriminant`; the `SU(2)₁` characters and their second-order equation (Mathur,
Mukhi and Sen 1988; Kaneko–Zagier `[memory]`). The link of ours that reached the classical
equation is the heat ladder of §1v–§1w (`L_{10,1}`, `L_{12,1}` and `h^{(14)} = E₄h^{(10)}`): it
produced the MMS equation without taking it as an input.

Not done (both now done):
- the monodromy statement in Lean: done in §1z (`SemionMonodromy`). No growth condition was
  needed: every solution holomorphic on `ℍ` is `αχ₀ + βχ₁`;
- weight 16 as a `2 × 2` system: done in §1y (`HeatSixteen`).

## 1y. Weight 16: the heat operator as a `2 × 2` system (`HeatSixteen`, 7 Dec 2026)

The owner asked for weight 16 and then the monodromy. Commit `5b5e270`.

Weight 16 is the first weight where index-one cusp forms need both generators. The corpus already
has the free-module statement: every `ψ ∈ J^cusp_{k,1}` is `gφ_{12,1} + g′φ_{10,1}` with unique
`g ∈ M_{k−12}`, `g′ ∈ M_{k−10}` (`Siegel.jacobiPair_bijective`, Eichler–Zagier Theorem 3.5 and
§9). So `J^cusp_{16,1} = ℂE₆φ_{10,1} ⊕ ℂE₄φ_{12,1}`. This section computes the heat operator on
that module and writes the decomposition with explicit coefficients.

**Leibniz and Ramanujan.** For holomorphic `f` of weight `w` and `φ` of weight `k`,

  `L_{k+w,m}(fφ) = f·L_{k,m}φ − 16π²m·(ϑ_w f)·φ`,

because `E₂` enters `L` and `ϑ` with matching coefficients. Mathlib's Ramanujan identities give
`ϑ₄E₄ = −E₆/3` and `ϑ₆E₆ = −E₄²/2` on `ℂ`.

| Lean name | Statement |
|---|---|
| `modHeatOp_mul` | **`L_{k+w,m}(fφ) = f·L_{k,m}φ − 16π²m(ϑ_w f)φ`**, any weight, index, holomorphic `f` |
| `JacobiForm.diff_slices`, `modHeatOp_add` | the slices of a Jacobi form are holomorphic; `L` is additive |
| `serreC_e4C`, `serreC_e6C` | `ϑ₄E₄ = −E₆/3`, `ϑ₆E₆ = −E₄²/2` (Mathlib's `serreDerivative_E₄`, `_E₆`) |

**The `2 × 2` system.** With §1v's `L_{10,1}φ_{10,1} = (2π²/3)φ_{12,1}` and §1w's
`L_{12,1}φ_{12,1} = (10π²/3)E₄φ_{10,1}`, the operator on the column `(F, G)` of
`Fφ_{10,1} + Gφ_{12,1}` is

  `L(F, G) = (−16π²ϑF + (10π²/3)E₄G, (2π²/3)F − 16π²ϑG) = −16π²(ϑ + C)(F, G)`,
  `C = [[0, −(5/24)E₄], [−1/24, 0]]`.

`C` is the companion matrix of the semion equation `ϑ_{5/2}ϑ_{1/2}θ = (5/576)E₄θ` (§1x): the
product of its off-diagonal entries is `5E₄/576`. So the heat operator on the free module is a
connection on a rank-two bundle, and the semion equation is the equation for its flat sections.

| Lean name | Statement |
|---|---|
| `modHeatOp_pair` | **`L(Fφ_{10,1} + Gφ_{12,1})`** as above, every weight `w` |
| `modHeatOp_phiFourteen` | `L_{14,1}φ_{14,1} = (16π²/3)E₆φ_{10,1} + (2π²/3)E₄φ_{12,1}` |
| `modHeatOp_E6_phiTen`, `modHeatOp_E4_phiTwelve` | **`L_{16,1}`** on `(E₆φ_{10,1}, E₄φ_{12,1})`: columns `(8π², 2π²/3)`, `(10π²/3, 16π²/3)` in `(E₄²φ_{10,1}, E₆φ_{12,1})` |
| `det_heatSixteen` | the determinant is `364π⁴/9 ≠ 0` |

**The plane, with coefficients.** For `k = 16, 18, 20` the corpus's Taylor bound
(`jacobi_one_eq_zero_of_low`) shows that an index-one cusp form with `d(3) = d(4) = 0` vanishes.
With `c₁₀(4) = −2` (read off the rung `c₁₂ = −6Dc₁₀ + 19E₂c₁₀` at `D = 4`) and `c₁₂(4) = 10`:

| Lean name | Statement |
|---|---|
| `jacobi_plane_eq_zero` | `d(3) = d(4) = 0 ⇒ d = 0` in `J^cusp_{k,1}` when `dim S_k = dim S_{k+2} = 1` |
| `phiC0_four`, `sixteen_values` | `c₁₀(4) = −2`; `E₆φ_{10,1}` has `(d(3), d(4)) = (1, −2)`, `E₄φ_{12,1}` has `(1, 10)` |
| `jacobiCusp_sixteen` | **`ψ = ((10d(3) − d(4))/12)E₆φ_{10,1} + ((2d(3) + d(4))/12)E₄φ_{12,1}`** |

Proof route. The Leibniz rule is one `HasDerivAt.mul` in `τ`, with the `z`-derivatives untouched.
Everything else is linear algebra over the corpus's rungs. The coefficient `c₁₀(4) = −2` comes from
the rung, not from a separate expansion.

Classical links (no novelty claimed): the free module of index-one Jacobi forms over `M_*`
(Eichler and Zagier 1985, Theorem 3.5 and §9; in the corpus as `jacobiPair_bijective`); the
modified heat operator and its Leibniz rule (Eichler–Zagier §3 `[memory]`); Ramanujan's identities
for `E₄`, `E₆` (Ramanujan 1916; Mathlib). The link of ours that reached the semion equation from
this side is the companion matrix `C`: the heat ladder of §1v–§1w and the free module of the corpus
together give the connection whose flat sections satisfy Mathur–Mukhi–Sen.

Not done:
- `L_{16,1}` as an isomorphism `J^cusp_{16,1} → J^cusp_{18,1}` (needs `J^cusp_{18,1}` spanned by
  `E₄²φ_{10,1}`, `E₆φ_{12,1}`, the plane lemma at `k = 18` plus two coefficient values);
- weights where `dim S_k ≥ 2` (from `k = 24`), where the plane lemma needs more coefficients.

## 1z. The monodromy of the semion equation (`SemionMonodromy`, 7 Dec 2026)

Commit `1a0bdf3`. Here "monodromy" means the action of `SL₂(ℤ)` (the orbifold fundamental group of
the modular curve) on the solution space of `ϑ₂ϑ₀y = (5/576)E₄y` on `ℍ`. Since `ℍ` is simply
connected, the solutions are single-valued; the monodromy shows up only through `τ ↦ τ + 1` and
`τ ↦ −1/τ`.

**The equation as an ODE and Abel's identity.** With `ϑ₀y = y′/2πi`, the equation reads
`y″ = (2πi/6)E₂y′ + (2πi)²(5/576)E₄y`. The Wronskian `W(y₁, y₂) = y₁y₂′ − y₂y₁′` of two solutions
satisfies `W′ = (2πi/6)E₂W`. Since `(η⁴)′ = 4·(πi/12)E₂η⁴` is the same equation, `W/η⁴` has zero
derivative on the convex set `ℍ` and is constant.

| Lean name | Statement |
|---|---|
| `SolvesSemion`, `wr` | holomorphic on `ℍ` and solves the equation there; `W(f, g) = fg′ − gf′` |
| `deriv_deriv_of_solves` | `y″ = (2πi/6)E₂y′ + (2πi)²(5/576)E₄y` |
| `hasDerivAt_wr` | `W′ = (2πi/6)E₂W` |
| `wr_eq_mul_eta_pow` | **Abel: `W(y₁, y₂) = w·η⁴`** for a constant `w` |

**The Wronskian of the characters.** On `ℍ`, `χ₀ = h¹⁰₁/η¹⁹` and `χ₁ = −h¹⁰₀/η¹⁹` (§1x). The
derivative `h′ = 2πi(ϑ_{19/2}h + (19/24)E₂h)` with `ϑ_{19/2}h¹⁰ = −(1/24)h¹²` (§1v) cancels the
`E₂` terms:

  `W(χ₀, χ₁) = (2πi/24)·N/η³⁸`,   `N = h¹⁰₁h¹²₀ − h¹⁰₀h¹²₁`.

Abel makes `N/η⁴²` constant. `N(4x)` is a Cauchy product of `q`-series in `x` (`hasSum_qmul`),
and its coefficient at `D = 7` is `c₁₀(3)c₁₂(4) − c₁₀(4)c₁₂(3) = 1·10 − (−2)·1 = 12`. The
coefficient of `η(4x)⁴² = e(7x)∏(1 − e(4nx))⁴²` at `D = 7` is `1`. So

  `N = 12η⁴²`,   `W(χ₀, χ₁) = πi·η⁴`,   that is `χ₀Dχ₁ − χ₁Dχ₀ = η⁴/2` (`D = q d/dq`),

and, dividing by `η²`, `θ_{1,0}Dθ_{1,1} − θ_{1,1}Dθ_{1,0} = η⁶/2`.

| Lean name | Statement |
|---|---|
| `wr_congr`, `wr_mul_left` | `W` sees only `ℍ`; `W(gf₁, gf₂) = g²W(f₁, f₂)` |
| `deriv_compTen` | `h′ = 2πi(−(1/24)h¹² + (19/24)E₂h)` |
| `wr_semionChar` | **`W(χ₀, χ₁) = (2πi/24)N/η³⁸`** |
| `hasSum_qser_nat`, `hasSum_nW`, `nCoef_seven` | `N(4x) = Σ c_N(D)e(Dx)` with `c_N(7) = 12` |
| `eta_pow_42`, `hasSum_eta42` | `η(4x)⁴² = Σ_j p_j e((4j + 7)x)`, `p₀ = 1` |
| `nW_eq` | **`h¹⁰₁h¹²₀ − h¹⁰₀h¹²₁ = 12η⁴²`** |
| `wr_semionChar_eq_pi` | **`W(χ₀, χ₁) = πi·η⁴`** |

**The solution space.** If `W(χ₀, y) = aη⁴` and `W(χ₁, y) = bη⁴`, the identity
`χ₁W(χ₀, y) − χ₀W(χ₁, y) = y·W(χ₀, χ₁)` gives `y = (aχ₁ − bχ₀)/πi`. Conversely, combinations of
solutions solve (the Serre derivative is linear on holomorphic functions).

| Lean name | Statement |
|---|---|
| `semion_solutions`, `solves_add_smul` | solutions are combinations, combinations are solutions |
| `solvesSemion_iff` | **the holomorphic solutions on `ℍ` are exactly `αχ₀ + βχ₁`** |
| `semionChar_independent` | `αχ₀ + βχ₁ = 0` on `ℍ` forces `α = β = 0` |

No growth condition at the cusp is needed: holomorphy on `ℍ` and Abel's identity suffice.

**`T` and `S`.** The coset thetas satisfy `θ_{1,0}(τ + 1) = θ_{1,0}(τ)` and
`θ_{1,1}(τ + 1) = iθ_{1,1}(τ)` termwise, and `η(τ + 1) = e(1/24)η(τ)` (TauCeti's `eta_add_one`).
The `S`-law is the length-one case of the corpus's code `S`-law with TauCeti's
`η(−1/τ) = √(−iτ)η(τ)`; the square roots cancel.

| Lean name | Statement |
|---|---|
| `cosetTheta_zero_add_one`, `cosetTheta_one_add_one` | `T` on the coset thetas: `1`, `i` |
| `semionChar_zero_add_one`, `semionChar_one_add_one` | **`χ₀(τ + 1) = e(−1/24)χ₀(τ)`, `χ₁(τ + 1) = e(5/24)χ₁(τ)`** |
| `coe_S_smul`, `cosetTheta_neg_one_div` | `θ_{1,μ}(−1/τ) = √(−iτ)(θ_{1,0} ± θ_{1,1})/√2` |
| `semionChar_neg_one_div` | **`χ₀(−1/τ) = (χ₀ + χ₁)/√2`, `χ₁(−1/τ) = (χ₀ − χ₁)/√2`** |
| `tEigen_ne`, `eq_smul_semionChar_zero`, `eq_smul_semionChar_one` | a solution with `T`-eigenvalue `e(−1/24)` is `αχ₀`; with `e(5/24)` it is `βχ₁` |

So the monodromy representation on the solution space is

  `ρ(T) = diag(e(−1/24), e(5/24))`,   `ρ(S) = (1/√2)[[1, 1], [1, −1]]`,

the modular data of the semion (`c = 1`, `h ∈ {0, 1/4}`), the same `S` and `T` as §1c's
braiding of `ℤ/2` with `q(x) = x²/4`, up to the factor `e(−c/24)`. The vacuum character is the
solution fixed (up to scale) by its `T`-eigenvalue.

Proof route. Abel's identity uses `IsOpen.exists_is_const_of_deriv_eq_zero` on the convex upper
half plane. The non-vanishing of `W` and its exact value come from one coefficient (`D = 7`) of a
Cauchy product, through `coef_eq_of_hasSum_one`: no asymptotics at the cusp. `η⁴²` is expanded as
the corpus expands `η¹⁸` (`PhiTenForm.eta_pow_eq`), with exponent 42. The calibration script
checks `N = 12η⁴²` to `q^{20}` in exact arithmetic.

Classical links (no novelty claimed): Abel's identity for the Wronskian (Abel 1827, Liouville
`[memory]`); Wronskians of modular linear differential equations as powers of `η` and the
classification of second-order MLDEs (Mathur, Mukhi and Sen 1988; Kaneko and Zagier; Kaneko and
Koike `[memory]`); the `SU(2)₁` characters and their modular `S`, `T` (Kac and Peterson 1984;
Verlinde 1988 `[memory]`). The links of ours that reached them are the heat ladder (§1v–§1w),
which supplies the equation, and the rung coefficients `c₁₀(4) = −2`, `c₁₂(4) = 10`, which
supply the Wronskian constant.

Not done:
- the relations `S² = 1`, `(ST)³ = 1` as matrix identities, and `ρ` as a representation of
  `SL₂(ℤ)` on the solution space for every `γ` (here only `S` and `T`);
- the general statement for second-order MLDEs `ϑ₂ϑ₀y = λE₄y`, of which the semion is
  `λ = 5/576`: done in §1aa (Abel, the eigenvalue law, `E₈`) and §1ab (the duality, `E₇`).

## 1aa. The Mathur–Mukhi–Sen family, and `E₈` at `c = 8` (`MMSFamily`, 7 Dec 2026)

Commits `cb6ed57`, `abd183a`. §1z treated one equation. Here `ϑ₂ϑ₀y = λE₄y` is treated for every
`λ ∈ ℂ`. `SolvesMMS λ y` says that `y` is holomorphic on `ℍ` and solves the equation there; the
semion is `λ = 5/576`, by definition (`solvesSemion_iff_solvesMMS`).

**The family as an ODE.** The proofs of §1z go through with `λ` in place of `5/576`:
`y″ = (2πi/6)E₂y′ + (2πi)²λE₄y`, and Abel's identity `W(y₁, y₂) = w·η⁴` does not depend on `λ`.
Write `λ = c(c + 4)/576`. The exponents `q^x` allowed at `i∞` solve `x² − x/6 − λ = 0`, with roots
`x₀ = −c/24` and `x₁ = (c + 4)/24`. Their sum `1/6` is the exponent of `η⁴`, which is why `W` has
no zeros on `ℍ`: Mathur, Mukhi and Sen's "Wronskian index" `ℓ = 0`.

**`T`-eigenfunctions.** If `y(τ + 1) = εy(τ)` on `ℍ`, then `y′(τ + 1) = εy′(τ)`. For two such
functions `W(τ + 1) = ε₁ε₂W(τ)`, and `η⁴(τ + 1) = e(1/6)η⁴(τ)`. So two solutions that are
`T`-eigenfunctions have `ε₁ε₂ = e(1/6)` unless `W ≡ 0`. And `W ≡ 0` forces proportionality: on a
ball where `y₁ ≠ 0`, `(y₂/y₁)′ = W/y₁² = 0`, and the identity theorem carries `y₂ = cy₁` to `ℍ`.

| Lean name | Statement |
|---|---|
| `SolvesMMS`, `solvesSemion_iff_solvesMMS` | the equation for every `λ`; the semion is `λ = 5/576` |
| `deriv_deriv_of_solvesMMS`, `hasDerivAt_wr` | `y″ = (2πi/6)E₂y′ + (2πi)²λE₄y`, `W′ = (2πi/6)E₂W` |
| `wr_eq_mul_eta_pow` | **Abel for every `λ`: `W(y₁, y₂) = w·η⁴`** |
| `indicial_eq`, `indicial_sum` | `x² − x/6 − c(c + 4)/576 = (x + c/24)(x − (c + 4)/24)`; the roots add to `1/6` |
| `deriv_add_one`, `wr_add_one`, `eta_pow_four_add_one` | `W(τ + 1) = ε₁ε₂W(τ)`; `η⁴(τ + 1) = e(1/6)η⁴(τ)` |
| `wr_eq_zero_of_eigen` | **`ε₁ε₂ ≠ e(1/6)` forces `W ≡ 0`** |
| `eq_smul_of_wr_eq_zero`, `eq_smul_of_eigen` | `W ≡ 0` and `y₁ ≢ 0` give `y₂ = cy₁` on `ℍ`; so an eigenline with `ε² ≠ e(1/6)` is a line |

**`E₈`.** Put `χ = E₄/η⁸ = q^{−1/3}(1 + 248q + 4124q² + …)`, which is `θ_{E₈}/η⁸` because
`θ_{E₈}(τ, 0) = E₄` (§1s). The factor `η⁸` is Serre-flat of weight 4 (§1x), so Ramanujan's
`ϑ₄E₄ = −E₆/3` gives `η⁸ϑ₀χ = −E₆/3`, and `ϑ₆E₆ = −E₄²/2` then gives `ϑ₂ϑ₀χ = (1/6)E₄χ`: the
member `c = 8`. Under `T`, `E₄` is periodic and `η⁸ ↦ e(1/3)η⁸`. Under `S`, `E₄(−1/τ) = τ⁴E₄(τ)`
(TauCeti's `comp_ofComplex_S_transform`) and `η⁸(−1/τ) = (−iτ)⁴η⁸(τ) = τ⁴η⁸(τ)`. So:

  `χ(τ + 1) = e(−1/3)χ(τ)`,   `χ(−1/τ) = χ(τ)`,   `χ³ = E₄³/η²⁴ = E₄³/Δ = j`.

Since `e(−1/3)² = e(−2/3) ≠ e(1/6)`, the `e(−1/3)`-eigenline of solutions is `ℂχ`. A solution that
is a `T`-eigenfunction and not a multiple of `χ` has eigenvalue `e(1/6)/e(−1/3) = e(1/2) = −1`,
the exponent `x₁ = 12/24 = 1/2`.

| Lean name | Statement |
|---|---|
| `e8Char`, `e8Char_eq_theta` | `χ = E₄/η⁸ = θ_{E₈}(·, 0)/η⁸` |
| `serreC_zero_e8Char`, `solvesMMS_e8Char` | `η⁸ϑ₀χ = −E₆/3`; **`ϑ₂ϑ₀χ = (1/6)E₄χ`** |
| `e4C_add_one`, `e4C_neg_one_div` | `E₄(τ + 1) = E₄(τ)`, `E₄(−1/τ) = τ⁴E₄(τ)` on `ℍ` |
| `e8Char_add_one`, `e8Char_neg_one_div` | **`χ(τ + 1) = e(−1/3)χ(τ)`, `χ(−1/τ) = χ(τ)`** |
| `e8Char_cube` | `χ³ = E₄³/η²⁴` |
| `exists_e4C_ne_zero`, `eigen_e8_ne`, `eq_smul_e8Char` | **a solution with `y(τ + 1) = e(−1/3)y(τ)` is a multiple of `χ`** |
| `eigen_eq_neg_one` | **any other eigen-solution has eigenvalue `−1`** |

**The other solution at `c = 8`** (calibration and reading; the Lean statement about it is in
§1ab). The Frobenius solution at `x₁ = 1/2` is

  `y₁ = q^{1/2}(1 + (228/11)q + (34938/187)q² + (5163352/4301)q³ + (764447229/124729)q⁴ + …)`,

with denominators `11`, `11·17`, `11·17·23`, `11·17·23·29`: it is not a character. §1ab proves
that such a solution satisfies the first-order equation `24E₄ϑ₀y + 8E₆y = κη¹²`; numerically
`κ = 20`. With `y = χg` this reads `Dg = (κ/24)η²⁰/E₄²`, and with `Dj = −E₄²E₆/Δ` `[memory]` it is
the classical reading `y₁ ∝ j^{1/3}∫j^{−4/3}(j − 1728)^{−1/2}dj`.

Proof route. Abel and the eigenvalue law are §1z's with `λ` free. Dependence uses
`ContinuousOn.isOpen_inter_preimage` for a ball where `y₁ ≠ 0`,
`IsOpen.exists_is_const_of_deriv_eq_zero` on the ball, and
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` on `ℍ`.
`E₄ ≢ 0` is Mathlib's `EisensteinSeries.E_ne_zero`; `E₄(τ + 1) = E₄(τ)` is
`SlashInvariantFormClass.periodic_comp_ofComplex`. The calibration script
`scripts/numerics/mms_family_check.py` checks the indicial roots for the nine values of `c` in
the list, the equation for `χ`, `χ³ = q⁻¹ + 744 + 196884q + …` and the second solution to `q²³`,
in exact arithmetic.

Classical links (no novelty claimed): the second-order modular equations and their list
`c ∈ {2/5, 1, 2, 14/5, 4, 26/5, 6, 7, 38/5, 8}` (Mathur, Mukhi and Sen 1988; Kaneko and Zagier,
Kaneko and Koike for the equivalent equation on modular forms `[memory]`; Mason, Nagatomo and Sakai,
arXiv:1803.11281, for the rigorous classification of vertex operator algebras with such
characters, checked 7 Dec 2026). The label `c` is the *effective* central charge: `λ` depends only
on `c(c + 4)`, so `c` and `−4 − c` give the same equation. The member `c = 2/5` is the Lee–Yang
model, whose central charge is `−4 − 2/5 = −22/5` (its `h = −1/5` field carries the most negative
exponent `−1/60`); every other member of the list has `c ≥ 0` and is its own label. `θ_{E₈} = E₄` and
`j^{1/3} = E₄/η⁸` (Hecke, Witt `[memory]`; Klein for `j`); the `(E₈)₁` character as the single
character of its theory `[memory]`. The links of ours that reached them: §1s's root line (for
`θ_{E₈}(τ, 0) = E₄`), §1x's Serre-flat `ηᵏ`, and §1z's Abel route with `λ` free.

Not done:
- whether `S` fixes the line of the second solution at `c = 8`: in the reading above
  `y₁(−1/τ) = −y₁(τ) + Cχ(τ)` with `C` a period of `η²⁰/E₄²` (since
  `η²⁰(−1/τ)/E₄(−1/τ)² = −τ²η²⁰/E₄²`), and `C ≠ 0` would make the monodromy on `ℂχ + ℂy₁` a
  non-split extension of the sign character (that of `η¹²`) by the character of `χ` (that of
  `η⁻⁸`);
- the other members of the list by their own characters (they come in pairs, §1ab).

## 1ab. The duality `c ↔ 8 − c`, and `E₇` as the dual of the semion (`MMSDuality`, 7 Dec 2026)

Commits `cb6ed57`, `abd183a`. One differential operator joins the members `c` and `8 − c` of the
family:

  `Φ_c u = (24E₄ϑ₀u + cE₆u)/η¹²`.

**How it was found.** By §1y, `ΔE_{4,1}` lies in `J^cusp_{16,1} = ℂE₆φ_{10,1} ⊕ ℂE₄φ_{12,1}`.
Its coefficients are `d(3) = 0`, `d(4) = 1`, so `jacobiCusp_sixteen`'s formula gives
`ΔE_{4,1} = (E₄φ_{12,1} − E₆φ_{10,1})/12` (as Jacobi forms; the membership of `ΔE_{4,1}` is not in
Lean). On theta components, `h¹⁰ = ±η¹⁸θ` (§1x) and `h¹² = −24ϑ_{19/2}h¹⁰` (§1v). So the
components of `E_{4,1}`, divided by `η⁷`, should be `±(24E₄ϑ₀u + E₆u)/(12η¹²)` for the semion
characters `u`. A symbolic check (sympy, with Ramanujan's rules) then showed that
`(aE₄ϑ₀u + E₆u)/η¹²` sends the member `c` to the member `8 − c` exactly when `a = 24/c`, for every
`c`.

**The duality.** Leibniz for Serre derivatives, `ϑ_{a+b}(fg) = (ϑ_a f)g + f(ϑ_b g)`, and Ramanujan
give, on solutions of the `c`-equation,

  `ϑ₆(24E₄ϑ₀u + cE₆u) = (c − 8)(E₆ϑ₀u + (c/24)E₄²u)`,
  `ϑ₈(E₆ϑ₀u + (c/24)E₄²u) = ((c − 12)/576)E₄(24E₄ϑ₀u + cE₆u)`.

With `η¹²` Serre-flat of weight 6 this is `ϑ₂ϑ₀Φ_c u = ((8 − c)(12 − c)/576)E₄Φ_c u`, the member
`8 − c`. Applying it twice, the `ϑ₀u` terms cancel:

  `Φ_{8−c}Φ_c u = c(c − 8)(E₄³ − E₆²)u/η²⁴ = 1728c(c − 8)u`,

by Mathlib's `Δ = (E₄³ − E₆²)/1728` and `Δ = η²⁴`. So for `c ≠ 0, 8` the operator `Φ_c` is an
isomorphism between the two solution spaces. The list is closed under `c ↔ 8 − c`:
`2/5 ↔ 38/5`, `1 ↔ 7`, `2 ↔ 6`, `14/5 ↔ 26/5`, `4 ↔ 4`, `8 ↔ 0`.

**`SL₂(ℤ)` and the pairing.** `E₄`, `E₆` are modular, `ϑ₀u` has weight 2 when `u` has weight 0
(`u′(−1/τ) = τ²g′(τ)` if `u(−1/σ) = g(σ)`), and `η¹²` has the sign character:
`η¹²(τ + 1) = −η¹²(τ)`, `η¹²(−1/τ) = −τ⁶η¹²(τ)`. So `Φ_c` intertwines `T` and `S` up to a sign.
The `E₆` terms cancel in the pairing:

  `u₁Φ_cu₂ − u₂Φ_cu₁ = 24E₄·(2πi)⁻¹W(u₁, u₂)/η¹² = (24w/2πi)·E₄/η⁸`,

so for every `c`, pairing the solutions of the `c`-equation with their duals gives `χ_{E₈}`.

**`c = 8`.** `Φ₈χ_{E₈} = 0`, since `η⁸ϑ₀χ = −E₆/3`. A solution `y` with `y(τ + 1) = −y(τ)` goes to
a constant: `Φ₈y` solves `ϑ₂ϑ₀z = 0` and is `T`-invariant; `ϑ₂(ϑ₀z) = 0` forces `ϑ₀z = bη⁴`, and
`η⁴(τ + 1) = e(1/6)η⁴(τ)` with `e(1/6) ≠ 1` forces `b = 0`. So
`24E₄ϑ₀y + 8E₆y = κη¹²` (`κ = 20` for §1aa's `y₁`, numerically).

| Lean name | Statement |
|---|---|
| `serreC_mul`, `serreC_congr`, `solvesMMS_add_smul` | Leibniz; `ϑ_w` sees only `ℍ`; solutions form a vector space |
| `e6C_add_one`, `e6C_neg_one_div`, `eta_pow_twelve_add_one`, `eta_pow_twelve_neg_one_div` | `E₆`, `η¹²` under `T` and `S` |
| `e4C_cube_sub_e6C_sq` | `E₄³ − E₆² = 1728η²⁴` on `ℍ` |
| `deriv_neg_one_div` | `u′(−1/τ) = τ²g′(τ)` when `u(−1/σ) = g(σ)` on `ℍ` |
| `dualMap`, `serreC_dualNum`, `eta_mul_serreC_dualMap` | `Φ_c`; the two Ramanujan steps |
| `solvesMMS_dualMap` | **`Φ_c` sends the member `c` to the member `8 − c`** |
| `dualMap_dualMap`, `exists_dualMap_eq` | **`Φ_{8−c}Φ_c = 1728c(c − 8)`**; every `(8 − c)`-solution is `Φ_c` of a `c`-solution (`c ≠ 0, 8`) |
| `dualMap_add_one`, `dualMap_neg_one_div` | **`(Φ_c u)(τ + 1) = −Φ_c(u(· + 1))(τ)`, `(Φ_c u)(−1/τ) = −Φ_c(u(−1/·))(τ)`** |
| `pairing_eq_wr`, `bilinear_dualMap` | **`u₁Φ_cu₂ − u₂Φ_cu₁ = w′·E₄/η⁸`** |
| `dualMap_e8Char`, `eq_mul_eta_pow_of_serreC_two`, `dualMap_eight_eq_const` | `Φ₈χ_{E₈} = 0`; `ϑ₂f = 0 ⇒ f = bη⁴`; **an `e(1/2)`-solution at `c = 8` has `Φ₈y` constant** |

**`E₇`.** Put

  `χ^{E₇}₀ = Φ₁χ₁/12 = q^{−7/24}(1 + 133q + 1673q² + …)`,
  `χ^{E₇}₁ = −Φ₁χ₀/12 = q^{11/24}(56 + 968q + …)`

(the expansions are calibration). In `Φ₁χ₀` the leading term cancels (`24·(−1/24) + 1 = 0`), so
`Φ₁` exchanges the vacuum and the non-vacuum: the semion's `h = 1/4` goes to `E₇`'s vacuum and the
semion's vacuum to `E₇`'s `h = 3/4`. They solve `ϑ₂ϑ₀y = (77/576)E₄y` and span its solutions
(`Φ₇Φ₁ = −12096`, so `y = Φ₁(Φ₇y)/(−12096)` and `Φ₇y` is a semion solution). From §1z through `Φ₁`:

  `T = diag(e(−7/24), e(11/24))`,   `S = (1/√2)[[1, 1], [1, −1]]`.

These are the modular data of `(E₇)₁` (`c = 7`, `h ∈ {0, 3/4}`): `T` is `e(−1/3)` times the inverse
of the semion's, and `S` is the semion's. The pairing with the semion Wronskian
`W(χ₀, χ₁) = πiη⁴` (§1z) gives `χ₀Φ₁χ₁ − χ₁Φ₁χ₀ = 24E₄(2πi)⁻¹πiη⁴/η¹² = 12E₄/η⁸`, that is

  **`χ_{E₈} = χ^{A₁}₀χ^{E₇}₀ + χ^{A₁}₁χ^{E₇}₁`**,

the coset decomposition of `(E₈)₁` along `A₁ × E₇ ⊂ E₈` (`c = 1 + 7`).

| Lean name | Statement |
|---|---|
| `e7Char0`, `e7Char1`, `solvesMMS_e7Char0`, `solvesMMS_e7Char1` | **`χ^{E₇}_μ` solve `ϑ₂ϑ₀y = (77/576)E₄y`** |
| `e7Char0_add_one`, `e7Char1_add_one` | **`T = diag(e(−7/24), e(11/24))`** |
| `e7Char_neg_one_div` | **`χ^{E₇}₀(−1/τ) = (χ^{E₇}₀ + χ^{E₇}₁)/√2`, `χ^{E₇}₁(−1/τ) = (χ^{E₇}₀ − χ^{E₇}₁)/√2`** |
| `e8Char_eq_coset` | **`χ_{E₈} = χ^{A₁}₀χ^{E₇}₀ + χ^{A₁}₁χ^{E₇}₁`** |
| `dualMap_e7Char`, `e7Char_independent`, `e7_solutions` | `Φ₇χ^{E₇}₀ = −1008χ₁`, `Φ₇χ^{E₇}₁ = 1008χ₀`; **the solutions are exactly `αχ^{E₇}₀ + βχ^{E₇}₁`** |
| `exp_neg_seven`, `exp_eleven`, `eq_smul_e7Char0` | a solution with `T`-eigenvalue `e(−7/24)` is a multiple of `χ^{E₇}₀` |

Proof route. Every step is a Serre-derivative identity on `ℍ` plus Ramanujan (Mathlib's
`serreDerivative_E₄`, `serreDerivative_E₆`), Mathlib's `discriminant_eq_E₄_cube_sub_E₆_sq`, the
corpus's `Δ = η²⁴` (definitional), TauCeti's `S`-transform of modular forms and `η` laws, and the
chain rule for `τ ↦ −1/τ`. No `q`-expansion enters the Lean proofs. The calibration script checks
`Φ₁χ₁ = 12χ^{E₇}₀`, `Φ₁χ₀ = −12χ^{E₇}₁`, that `h_μ/η⁷` (the theta components of `E_{4,1}`, from
Cohen's numbers) are the `E₇` characters, `E₄ = h₀θ_{1,0} + h₁θ_{1,1}`, and `κ = 20`.

**`Φ_c` is a Rankin–Cohen bracket.** (The owner's reading, 7 Dec 2026.) The first Rankin–Cohen
bracket of `f` (weight `k`) and `g` (weight `l`) is `[f, g]₁ = k·f·Dg − l·g·Df`, and in Serre
derivatives the `E₂` terms cancel: `[f, g]₁ = k·f·ϑ_l g − l·g·ϑ_k f`. Turn the character `u` into a
form of weight `c/2` by `g = η^c u` (`η^c` is Serre-flat of weight `c/2`, §1x). Then
`ϑ_{c/2}(η^c u) = η^cϑ₀u` and `ϑ₄E₄ = −E₆/3` give

  `[E₄, η^c u]₁ = 4E₄η^cϑ₀u + (c/6)E₆η^c u = η^c(24E₄ϑ₀u + cE₆u)/6`,  so  **`Φ_c u = 6[E₄, η^c u]₁/η^{c+12}`**.

So the duality is: weight the character by `η^c`, bracket with `E₄` (weight `4 + c/2 + 2 = 6 + c/2`),
and divide by `η^{c+12}` (weight `6 + c/2`) to return to weight 0. On leading exponents `Φ_c`
sends `q^x` to `(24x + c)q^{x−1/2}`: the root `(c + 4)/24` goes to `(c − 8)/24 = −(8 − c)/24`, the
vacuum root of the partner, and the vacuum root `−c/24` is killed at leading order and goes to
`−c/24 + 1/2 = ((8 − c) + 4)/24`, the partner's other root. In Lean, `rankinCohenC` (complex weights, on `ℂ`; the companion of the corpus's
`rankinCohenFun` on `ℍ`), `dualMap_eq_rankinCohen` (any Serre-flat `e` of weight `c/2`, nonzero at
`τ`, in place of `η^c`, so fractional `c` is covered by any branch) and
`dualMap_eq_rankinCohen_eta` (`e = ηⁿ`, `n ∈ ℕ`).

| Lean name | Statement |
|---|---|
| `rankinCohenC`, `rankinCohenC_eq_serreC` | `[f, g]₁ = k·f·Dg − l·g·Df = k·f·ϑ_l g − l·g·ϑ_k f`, complex weights |
| `dualMap_eq_rankinCohen`, `dualMap_eq_rankinCohen_eta` | **`Φ_c u = 6[E₄, e·u]₁/(e·η¹²)`** for Serre-flat `e` of weight `c/2`; **`Φ_n u = 6[E₄, ηⁿu]₁/η^{n+12}`** |

**A second partner.** Since `c` and `−4 − c` label the same equation, each equation has two duals:
`Φ_c` to the member `8 − c` and `Φ_{−4−c}` to the member `12 + c`, both isomorphisms when
`c ≠ 0, 8, −4, −12` (`Φ_{8−c}Φ_c = 1728c(c − 8)` with `c ↦ −4 − c`). For the semion the second
partner is `c = 13`: `Φ_{−5}χ₀ = −6q^{−13/24}(1 − 377q − 22126q² − …)` and
`Φ_{−5}χ₁ = 7488q^{17/24}(1 + …)` with non-integral ratios (calibration, exact arithmetic). The
negative coefficient says the `c = 13` partner is not a character; the list's pairing is the
`8 − c` one.

Classical links (no novelty claimed): the `(E₇)₁` characters and modular data, and the conformal
embedding `(A₁)₁ × (E₇)₁ ⊂ (E₈)₁` with `χ_{E₈} = Σ_μ χ^{A₁}_μχ^{E₇}_μ` (Kac and Peterson; Goddard,
Kent and Olive for cosets `[memory]`); the pairing of the `ℓ = 0` two-character theories by
`c̃ = 8 − c`, `h̃ = 1 − h` as cosets of `(E₈)₁` (`A₁`/`E₇`, `A₂`/`E₆`, `G₂`/`F₄`, `D₄` with itself:
Gaberdiel, Hampapura and Mukhi, arXiv:1602.01022, §4.1, and `c + c̃ = 24` in §4.2; checked
7 Dec 2026). Those papers obtain the pairing from the coset construction; an explicit differential
operator between the two equations was not found in them, nor in Mukhi's status report
arXiv:1910.02973 or in Mason–Nagatomo–Sakai (read 7 Dec 2026; a listing of three papers, not a
literature search). The first Rankin–Cohen bracket is Rankin 1956, Cohen 1975 `[memory]`;
the theta components of `E_{4,1}` as the theta series of `E₇` and of its non-trivial coset, so
that `h_μ/η⁷` are the `(E₇)₁` characters (Frenkel and Kac; Kac and Peterson `[memory]`).
The links of ours that reached them: the semion Wronskian `W = πiη⁴` (§1z), which is the coset
identity; §1y's `J^cusp_{16,1}` basis, which suggested `Φ₁`; and §1x's Serre-flat `ηᵏ`.

Not done:
- (done in §1ac: `χ^{E₇}_μ = h_μ/η⁷` for the theta components of `E_{4,1}`);
- the other pairs `2/5 ↔ 38/5`, `2 ↔ 6` (`A₂`, `E₆`), `14/5 ↔ 26/5` (`G₂`, `F₄`) and `4` (`D₄`,
  where `Φ₄² = −27648`) from their own characters;
- `S² = 1`, `(ST)³ = 1` on these spaces, and the whole `SL₂(ℤ)` action.

## 1ac. The `E₈` root line as `η⁷·χ^{E₇}` against the `A₁` thetas (`E7Theta`, 7 Dec 2026)

Lean `TauTrack/Braiding/E7Theta.lean`. The theta components of `E_{4,1}(τ, z) = θ_{E₈}(τ, zα)` are
the `E₇` characters of §1ab times `η⁷`:

  **`θ_{E₈}(τ, zα) = η(τ)⁷·(χ^{E₇}₀(τ)θ_{1,0}(τ, z) + χ^{E₇}₁(τ)θ_{1,1}(τ, z))`**  (`e8Line_eq_e7`).

**Route.** `E_{4,1}` is not a cusp form, and §1x's `CompData` takes components of cusp forms only,
so the components are taken through `Δ·E_{4,1}` (`JacobiMul.mulForm`), a cusp form of weight 16
and index 1:

1. Its discriminant function `d` has `d(N) = 0` for `N ≤ 0` (`Δ = q + …`), so it lies in the
   corpus's `jacobiCuspCoeffs 16` (`deltaLineCoeff_mem`); `d(3) = τ(1)·c(0, 1) = 0` and
   `d(4) = τ(1)·c(0, 0) = 1` (`deltaLineCoeff_three`, `deltaLineCoeff_four`; `c(0, ±1) = 0` from
   the support bound `r² ≤ 4n`, `c(0, 0) = 1` from §1s).
2. §1y's `jacobiCusp_sixteen` then gives **`d = (E₄φ_{12,1} − E₆φ_{10,1})/12`**
   (`deltaLineCoeff_eq`): the relation found in §1ab, now a theorem.
3. On components (`b_compDelta`, `comp_compDelta`): `h^{ΔE}_μ = (E₄h¹²_μ − E₆h¹⁰_μ)/12`, by the
   same Cauchy product as §1v's `comp_compFourteen`.
4. With `h¹⁰₁ = η¹⁸θ_{1,0}(τ, 0)`, `h¹⁰₀ = −η¹⁸θ_{1,1}(τ, 0)` (§1x), `h¹² = −24ϑ_{19/2}h¹⁰` (§1v) and
   `ϑ_{19/2}(η¹⁹u) = η¹⁹ϑ₀u`, the component is `−η¹⁹(24E₄ϑ₀χ₀ + E₆χ₀)/12 = η³¹χ^{E₇}₁` and
   `η³¹χ^{E₇}₀` (`comp_compDelta_one`, `comp_compDelta_zero`): the numerator of `Φ₁` appears
   verbatim.
5. Dividing by `Δ = η²⁴` (`e41Comp`): `h_μ = η⁷χ^{E₇}_μ` (`e41Comp_zero`, `e41Comp_one`), and the
   corpus's `CompData.jacobiFun_ofJacobi` gives the decomposition (`e8Line_eq_sum`,
   `e8Line_eq_e7`).

At `z = 0` this is `E₄ = η⁸(χ^{E₇}₀χ^{A₁}₀ + χ^{E₇}₁χ^{A₁}₁)`, §1ab's `e8Char_eq_coset` read off the
lattice. So the two routes to `E₇` meet: the duality `Φ₁` (an operator on the semion's equation)
and the lattice (`E₇` as the orthogonal complement of a root in `E₈`).

| Lean name | Statement |
|---|---|
| `deltaLine`, `deltaLineC`, `hasSum_deltaLine` | `Δ·E_{4,1}` as a `JacobiForm 16 1`, with its `(n, r)` coefficients |
| `deltaLineCoeff`, `deltaLineCoeff_nonpos`, `deltaLineCoeff_mem` | its discriminant function, a cusp coefficient function of weight 16 |
| `deltaLineCoeff_three`, `deltaLineCoeff_four`, `deltaLineCoeff_eq` | `d(3) = 0`, `d(4) = 1`; **`d = (E₄φ_{12,1} − E₆φ_{10,1})/12`** |
| `compDelta`, `b_compDelta`, `comp_compDelta` | its theta components: **`h^{ΔE}_μ = (E₄h¹²_μ − E₆h¹⁰_μ)/12`** |
| `compTwelve_eq`, `serreC_eta_nineteen`, `comp_compDelta_zero`, `comp_compDelta_one` | **`h^{ΔE}_μ = η³¹χ^{E₇}_μ`** |
| `e41Comp`, `e41Comp_zero`, `e41Comp_one`, `e8Line_eq_sum`, `e8Line_eq_e7` | **`θ_{E₈}(τ, zα) = η⁷(χ^{E₇}₀θ_{1,0} + χ^{E₇}₁θ_{1,1})`** |

Classical (no novelty claimed): the decomposition of `θ_{E₈}` along `A₁ ⊕ E₇ ⊂ E₈` and of the
`(E₈)₁` basic representation under `(A₁)₁ × (E₇)₁` (Kac and Peterson; Eichler and Zagier for
`E_{4,1}` `[memory]`). The links of ours that reached it: §1y's basis of `J^cusp_{16,1}` (with
`Δ` as the bridge from non-cusp to cusp), §1x's components, and §1ab's `Φ₁`. Build peak 5 GB;
standard axioms.

Not done: the same for the other pairs, where the sublattice is `A₂ ⊕ E₆`, `G₂`/`F₄` (not lattice
cosets: `G₂` and `F₄` are non-simply-laced, so their level-one characters are not lattice
thetas) and `D₄ ⊕ D₄`; Jacobi forms of lattice index `A₂` or `D₄` would be needed.

## 2. The table for `ℤ/2`

The family `ζ` with `ζ⁴ = 1` (`twoBraiding`) gives four braided categories on two simple objects:

| `ζ = R^{gg}` | `F^{ggg} = ζ²` | category | symmetric? |
|---|---|---|---|
| `1` | `1` | `ℤ/2`-graded vector spaces | yes |
| `−1` | `1` | super vector spaces (the parity) | yes |
| `i` | `−1` | the semion | no: double braiding `−1` |
| `−i` | `−1` | the anti-semion | no |

There are two dividing lines, both proved:

- `sq_self` gives `q(g)² = ω(g, g, g)`. So the trivial associator holds exactly the symmetric
  half, `q = ±1` (`R_ne_of_sq_eq_neg_one`).
- `self_ne_of_coboundary` and `semion_not_coboundary` show that no change of gauge moves the
  semion onto `F = 1`. The semion's twist needs a nontrivial class in `H³(ℤ/2, ℂˣ)`.

The parity of S49 is the second row. It is the symmetric braiding whose self-braiding is the
character `(−1)^F` (`diagHom_parity`). By `diagHom_sq`, every symmetric braiding over `F = 1`
carries such a character.

## 3. Odd order: the quadratic form is everything

For `|A|` odd:

- every quadratic form is realised over the trivial associator (`exists_quadForm_eq`), by halving
  the polar form;
- two braidings over `F = 1` with the same form are gauge equivalent (`gaugeEquiv_iff`);
- discriminant forms enter through a character (`existsUnique_braiding_of_quadraticMap`).

**Instance.** The `A₂` lattice has discriminant group `ℤ/3` and generator twist
`e(1/3) = exp(2πi/3)` (`a2QuadForm_gen`). Its braiding is `a2_braiding`. TauCeti supplies the
discriminant form, by its isometry `typeADiscriminantQuadraticIsometry` from the root lattice
`A₂`.

`E₈` is unimodular. Its group is trivial, and TauCeti's
`RSymbols.instUnique` (subsingleton index set) already says that its category is `Vec`.

## 4. Classical results our links reached

No claim of novelty is made. The statements are classical, and the Lean routes are our own.

- **`rSymbolsEquivBichar`.** Over the trivial associator, braidings on `Vec_A` are bicharacters.
  This is the first case of Joyal–Street's classification (*Braided tensor categories*,
  Adv. Math. 102 (1993)). We reach it from TauCeti's Kitaev-convention hexagons by reading each
  hexagon as linearity in one variable.
- **`gaugeEquiv_iff` and `exists_quadForm_eq`.** These are Joyal–Street's theorem
  (braided pointed categories ↔ pre-metric groups `(A, q)`) and Eilenberg–MacLane's
  `H³_ab(A, kˣ) ≅ Quad(A, kˣ)` `[memory]`, restricted to odd order and the trivial associator.
  The route is the half-polar bicharacter `polar^{(n+1)/2}`.
- **`sq_self`.** For an element of order two, `θ_g² = ω(g, g, g)`. This is the classical
  obstruction that puts the semion in the nontrivial class of `H³(ℤ/2, U(1)) = ℤ/2`
  (Moore–Seiberg 1989; Kitaev 2006, Appendix E `[memory]`).
- **`superVec` and `diagHom_sq`.** Super vector spaces and their parity. Deligne's theorem
  classifies symmetric tensor categories as `Rep(G, z)` (*Catégories tensorielles*, 2002
  `[memory]`). Its pointed shadow is `diagHom_sq`: over `F = 1`, a symmetric braiding carries a
  parity character.
- **`gaussSum_eq_signature`, `a2_gaussSum`, `semion_gaussSum_eq_signature`.** In a pointed
  modular category, the Gauss sum `∑ θ_a` is `√|A| · e(c/8)` (Kitaev 2006, App. E;
  Bakalov–Kirillov §3.1 `[memory]`). For discriminant forms this is Milgram's formula (Milnor–
  Husemoller, Appendix 4), which TauCeti proves. Our link reads TauCeti's Milgram through the
  bicharacter dictionary. It reaches `c = 1` for level-one `SU(2)` (the semion) and `c = 2` for
  level-one `SU(3)`.
- **`carryCocycle`, `cyclicBraiding`, `cyclicBraiding_quadForm`.** Every quadratic form on a
  cyclic group of even order comes from an abelian 3-cocycle, with the standard carry
  representative. This is Eilenberg–Mac Lane's computation of `H³_ab(ℤ/n)` `[memory]`, onto
  `Quad(ℤ/n)`. Together with `exists_quadForm_eq` it covers every cyclic group.
- **`rankOneBraiding`, `gauss4N_one_eq_signature`.** The braided category of the lattice vertex
  algebra `V_{⟨2N⟩}` (level-`2N` `U(1)` Chern–Simons theory, spins `μ²/4N`) `[memory]`, and
  Gauss's evaluation of `∑ e(μ²/4N)`, which TauCeti proves by Landsberg–Schaar. Our link reads the
  plus-space multiplier's `e(1/8)` as the central charge of that category.
- **`AbelianCocycle.quadForm`.** The twist of an abelian 3-cocycle is a quadratic form whose
  polar is the monodromy: Eilenberg–Mac Lane's trace map `H³_ab(A, Kˣ) → Quad(A, Kˣ)` `[memory]`
  (Joyal–Street §3). Our route sums four hexagon and cocycle instances in `Additive Kˣ`.
- **`modularS`, `modularT`, `braiding_modular`, `semion_modular`, `rankOneBraiding_modular`.** The
  modular data of a pointed modular category is the Weil representation of its discriminant
  form, with `(ST)³ = (p₊/D) S²`, `p₊ = Σ θ_a` (Bakalov–Kirillov §3.1; Kitaev 2006, App. E;
  Weil 1964; Nobs–Wolfart 1976 and Skoruppa for finite quadratic modules `[memory]`). The
  relations are PaperLib's. Our link identifies the braiding's `S` and `T` with PaperLib's
  operators, over nontrivial associators too.
- **`CompData.sLaw_iff_modularS`.** The theta components of a Jacobi form of index `N` transform
  under `S` by the Weil representation of `⟨2N⟩` (Eichler–Zagier 1985, §5 `[memory]`), here as
  `S⁻¹` of the `⟨2N⟩` braiding. Our link reaches it from the plus-space `S`-law of P2.
- **`thetaVec_S_smul`, `thetaVec_modularS`, `latticeModule_modular`.** The theta vector of an
  even lattice of rank `2k` is a vector-valued modular form of weight `k` for the Weil
  representation `ρ_L` of its discriminant form (Schoeneberg 1939; Borcherds 1998, Theorem 4.1
  `[memory]`). In vertex algebra terms, the characters of `V_L` transform by the modular data of
  its braided category, with central charge `rank L` (Dong 1993; Dong–Lepowsky `[memory]`). The
  analytic laws and the analytic Milgram formula are TauCeti's. Our link reads them as the
  matrices of a braiding and as PaperLib's operators.
- **`isotropicRes_comp_weilS`, `thetaCoset_eq_sum_glueSubgroup`.** Gluing: even overlattices are
  isotropic subgroups of the discriminant form, with discriminant form `H^⊥/H` (Nikulin 1979,
  §1.4, proved in TauCeti), and the theta series of the glued lattice is the sum of the coset theta
  series over the glue (Conway–Sloane, *SPLAG* ch. 4 `[memory]`). On vector-valued modular forms
  this is the map between the Weil representations of `A` and `H^⊥/H` (Bruinier, *Borcherds
  products on O(2, l)*; Scheithauer 2009 `[memory]`). In anyon language it is condensation of the
  bosons `H` (Bais–Slingerland 2009; Kong 2014 `[memory]`), which keeps the central charge
  (Gauss-sum invariance; Wall 1963, TauCeti). Our link proves the intertwining by character
  orthogonality on `H` and reads the lattice splitting through it.
- **`thetaSeries_dnPlus`, `E₄_eq_d8`, `thetaSeries_codeLattice`.** `E₈ = D₈⁺` and
  `D₁₆⁺ = D₁₆ ∪ (s + D₁₆)` with theta series `θ_0 + θ_s` over `Dₙ` (Conway–Sloane, *SPLAG*
  ch. 4 §7–8 `[memory]`); Construction A as `A(0)` glued along the code, the theta series a sum of
  coset theta series over the codewords (Conway–Sloane ch. 7; Broué–Enguehard 1972 `[memory]`).
  In physics, `Spin(16)₁ ⊂ (E₈)₁` by condensing the spinor boson `[memory]`.
- **`weilS_wordWeight`, `sum_wordWeight_add_sub`, `sum_wordWeight_gleasonS/T`,
  `eight_dvd_card_of_lagrangian`, `thetaSeries_codeLattice_eq_wordWeight`.** MacWilliams' identity
  (1963) and Gleason's invariances (1970) of weight enumerators; `8 ∣ n` for Type II codes; the
  theta series of Construction A as the weight enumerator at `(θ₃(2τ), θ₂(2τ))` (Broué–Enguehard
  1972; Conway–Sloane ch. 7 `[memory]`). The group generated per coordinate by the Hadamard matrix
  and `diag(1, i)` is the Clifford–Weil group of binary Type II codes (Nebe–Rains–Sloane, *Self-Dual
  Codes and Invariant Theory*, 2006 `[memory]`). Our link reaches these as the Weil `S`, `T` of
  `n` semions, MacWilliams as Poisson summation (the `0`-row of condensation), and `8 ∣ n` as the
  central charge.
- **`thetaVec_semionsIsometry`, `cosetTheta_S_smul_two`, `thetaSeries_codeLattice_S_smul`.** The
  inversion `θ₃(−1/z) = √(z/i) θ₃(z)` at `z = τ/2`, split by parity
  (`θ₃(τ/2) = θ₃(2τ) + θ₂(2τ)`), squared; and Broué–Enguehard's proof (1972 `[memory]`) that a
  Type II code gives a modular form of weight `n/2` because its weight enumerator is Gleason
  invariant. Our link reaches both from §1d's theta vector, identified with `n` semions by TauCeti's
  isometries.
- **`sum_completeWeight_fourier`, `sum_completeWeight_gleasonS/T`,
  `thetaSeries_codeLattice_S_smul_cyclic`, `thetaSeries_klemm_S_smul`.** MacWilliams' identity for
  complete weight enumerators (MacWilliams–Sloane ch. 5 `[memory]`); Type II codes over `ℤ/4`
  and their lattices `A₄(C)` (Bonnecaze–Solé–Bachoc–Mourrain 1997; Conway–Sloane 1993
  `[memory]`) and over `ℤ/2^r` (Dougherty–Gulliver–Harada 1999, as cited in TauCeti); Klemm's
  codes `K_n` (Klemm 1989 `[memory]`); the theta series of `A_m(C)` as the complete weight
  enumerator at the coset theta functions, modular for Type II codes over `ℤ/2k`
  (Bannai–Dougherty–Harada–Oura 1999 `[memory]`). Our link reaches these as the Weil `S`, `T` of
  `(ℤ/m)^ι`, the discriminant module of `√m ℤ^ι`, and the length condition `8 ∣ n` for every even
  `m` as its central charge.
- **`a2_braiding`.** The braided category of the `A₂` lattice vertex algebra (level-one `SU(3)`)
  has discriminant form `ℤ/3`, `q = e^{2πi/3}` (Nikulin 1979 for discriminant forms; Dong–Lepowsky
  for lattice VOAs `[memory]`). We reach it from TauCeti's root-lattice discriminant module.
- **`toSL_eq_one_iff`, `not_exists_section`, `exists_weilRep_eq_comp_toSL_iff`,
  `thetaVec_mslash`, `exists_eq_etaChar_pow`, `eta_mslash`.** The presentation of `Mp₂(ℤ)` by
  `S`, `T` with `S² = (ST)³` and `S⁸ = 1`; the Weil representation of a discriminant form on it,
  descending to `SL(2, ℤ)` exactly for even signature; the theta series of an even lattice of
  rank `n` as a vector-valued modular form of weight `n/2` for it (Borcherds, *Automorphic forms
  with singularities on Grassmannians*, 1998, §4; Bruinier, LNM 1780, 2002, ch. 1 `[memory]`); the
  multiplier system of `η` and `Mp₂(ℤ)ᵃᵇ ≅ ℤ/24` (Dedekind 1877, Rademacher `[memory]`); Jacobi's
  inversion of `θ³` (calibration). Our link reaches these from TauCeti's presentation of
  `SL(2, ℤ)` with one relation relaxed, the Weil operators of §1c, and Milgram read off the theta
  series (`σ = n`).
- **`fourier_powGauss`, `thetaVecH_mslash`, `cubeThetaVecP4_mslash`.** Hecke's identity
  `𝓕(P e^{−π‖x‖²}) = i^{−k} P e^{−π‖ξ‖²}` for harmonic `P` of degree `k` (Hecke; Bochner; Stein–
  Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, ch. IV `[memory]`); theta series
  with spherical harmonics as modular forms of weight `n/2 + k` (Hecke; Schoeneberg, *Elliptic
  Modular Functions*, ch. IX; Ogg 1969 `[memory]`), and in vector-valued form with the Weil
  representation (Borcherds 1998, Theorem 4.1 `[memory]`). The cube's `P₄` series is the classical
  route to the distribution of lattice points on spheres: its coefficients are those of a cusp
  form of weight `11/2`, which the Shimura correspondence (1973) sends to weight `10`, and whose
  squares Waldspurger's theorem (1981) ties to central values `L(f ⊗ χ_{−n}, 5)`; Iwaniec's bound
  for such coefficients gave Duke's equidistribution theorem (1988) `[memory]`. Our link reaches
  the modularity statements from §1i's Weil representation, with TauCeti's planar Wirtinger
  argument moved to isotropic powers in any dimension; the Shimura/Waldspurger step is
  calibration only.
- **`card_hfib`, `sum_hur_eq_lift`, `hasSum_shimuraLift`.** The parametrisation of Pythagorean
  quadruples by pairs of Gaussian integers (Euler; Lebesgue 1868 `[memory]`) and the count of
  quaternions over a point of a sphere (Venkov 1929, Pall 1940 `[memory]`); the Shimura
  correspondence (Shimura 1973) for `t = 1` with its divisor-sum formula; the lift realised as a
  theta series of a quaternion order (Eichler; Ponomarev 1976; theta-integral form by Niwa and
  Shintani 1975 `[memory]`). Our links reach them through the Hopf map `γ ↦ γiγ̄` on `ℤ[i]²`,
  Bézout in `ℤ[i]`, the Gaussian count `r₂ = 4 Σ χ₄` of S54 and CauchyDirichlet, and §1j's
  harmonic theta vectors in degree `8`. The Euler product is reached through the Bell series of
  CauchyDirichlet; the eigenvalues as those of the newform remain calibration.
- **`ray_eq`, `twLift_eq_eulerProduct`, `LSeries_ray`, `twLift_P4Z`, `r3_ray`.** Shimura's
  correspondence for every square class with its independence of `t`, and the ray as
  `L(f, s)/L(s − e, χ_t)`, the form of Shimura's main theorem (1973 `[memory]`); at weight
  `3/2`, Hurwitz's class-number relations for `r₃` (1907) and Cohen's Eisenstein series (1975).
  Our links reach them through the Bell series of CauchyDirichlet, with the twist read as a
  Teichmüller vector removed and added back (`Hub/LocalFactors`), S73's `RayEuler` (`e = 0`, odd
  `m`), and S73's `heckeRel_P4Z` (Pall's count) for the unconditional `P₄` statements.
- **`thetaQ`, `gamma0_two_le_stab`, `thetaQ_eq`, `coeff_f2_prime`.** The Hecke–Schoeneberg
  theorem for harmonic theta series of level `N` (Schoeneberg 1939, Hecke 1940 `[memory]`) at
  `D₄`, `N = 2`; the generation of `Γ₀(2)` (classical; Kulkarni's Farey symbols 1991, in
  TauCeti); with S73, the newform `2.10.a.a` as `η⁸(z)η⁸(2z)Θ_{D₄}` and as the Shimura image of the
  cube's weight-`11/2` form (Shimura 1973, Sturm 1987). Our links reach them through
  condensation (§1e) lifted to all of `Mp₂(ℤ)`, the even-weight bridge from §1i's presented group,
  and `T² = 1` on the `D₄` module. The empty classes `t ≡ 7 (mod 8)` are Legendre's three-square
  theorem in one direction; the vanishing central values there are Waldspurger's, not proved.
- **`thetaQ_fricke`, `W2_f2_of_theta`, `coeff_f2_two_of_theta`.** The Fricke transformation of
  a harmonic theta series of a modular lattice (Hecke 1940, Schoeneberg 1939; modular lattices,
  Quebbemann 1995 `[memory]`), at `D₄ = √2𝒪`, and with S73, Atkin–Lehner's `a_p = −p^{k/2−1}w_p`
  (1970) at `p = 2`. Our links reach them through Poisson summation for the harmonic theta vector
  (§1j), the glue vector of §1m, and the similarity `(1 + i)` of the Hurwitz order, under which
  `P₄ ∘ Hopf` is invariant.
- **`halfIntegralLaw_of_mslash`, `halfIntegralLaw_cubeSum`, `gamma0_four_le`.** Shimura's forms of
  half-integral weight on `Γ₀(4)` through the theta multiplier (1973), the classical fact that a
  harmonic theta series of `ℤ³` of degree `ν` has weight `3/2 + ν` on `Γ₀(4)` (Schoeneberg 1939,
  Hecke 1940 `[memory]`), and the generation of `Γ₀(4)` by `−1`, `T`, `(1 0; 4 1)` (standard;
  Koblitz's text, Ch. IV `[memory]`). Our links reach them through the Weil representation of
  semions (§1g, §1i), the metaplectic slash factored into a cocycle, and `T⁴ = 1` on `2`-torsion
  modules.
- **`mslash_vec_iff`, `plusOfMslash`, `exists_mslash_of_plusCuspFormLevel`.** The theta
  decomposition of Jacobi forms into vector-valued forms for the dual Weil representation
  (Eichler and Zagier 1985, Theorem 5.1) and Kohnen's plus space at level `4N` (1980, 1982),
  read as forms for `⟨−2N⟩` (Bruinier and Bundschuh 2003 at prime level `[memory]`). Our links
  reach them through the S-matrix of the `⟨2N⟩` braiding (§1c), the presented `Mp₂(ℤ)` (§1i), the
  factored slash (§1o), and the branch identity `sFactorLevel_eq_halfPow`.
- **`diagPair_weilRep`, `weilRep_tensor`, `jacobiFun_S_of_mslash`.** The Weil representation of
  `A(−1)` as the dual of that of `A`, and of an orthogonal sum as the tensor product (Borcherds
  1998, §4; Bruinier 2002 `[memory]`); the invariant of a self-dual isotropic subgroup (Scheithauer
  2009 `[memory]`); and
  the theta decomposition read as a pairing of dual vector-valued forms (Eichler and Zagier 1985,
  Theorem 5.1). Our links reach them through §1e's condensation along the diagonal Lagrangian of
  `A ⊕ A(−1)`, with the presented `Mp₂(ℤ)` (§1i) and the corpus's `sum_thetaIndex_S`.
- **`jtheta_S_smul`, `jthetaVec_s`, `e8Theta_S`, `e8LineJacobi`.** The transformation law of the
  theta function of a lattice with an elliptic variable (Eichler and Zagier 1985, §5, in rank one;
  Borcherds 1998, Theorem 4.1 `[memory]`), Jacobi forms of lattice index (Gritsenko 2018
  `[memory]`), `θ_{E₈}(τ, z)` as a Jacobi form of weight 4 and index `E₈`, and its restriction to a
  root line as a Jacobi form of weight 4 and index 1 (classically `E_{4,1}`, Eichler and Zagier
  1985 `[memory]`; the identification is not in Lean). Our links reach them through Poisson
  summation of a modulated Gaussian (Mathlib's Fourier transform, TauCeti's Poisson formula), the
  coset splitting of §1d, §1q's pairing, and the corpus's `jacobiThetaL` and `JacobiForm`.
- **`jacobiFourOne_eq`, `lineCoef_root_eq`, `fjCoeff_two_thetaE8`, `finrank_jacobiOneCoeffs`.**
  `dim J_{4,1} = 1` with `E_{4,1}` the `E₈` root line, `J_{k,1} = 0` in odd weight and
  `dim J_{k,1} = dim M_k + dim S_{k+2}` (Eichler and Zagier 1985, §2, §7 and Theorem 3.5
  `[memory]`), the root-independence of `E₈` counts (classically the Weyl group's transitivity on
  roots), and `240·E_{4,1}` as the first Fourier–Jacobi coefficient of `Θ⁽²⁾_{E₈}` (Witt 1941
  `[memory]`). Our links reach them through §1r's root line, the corpus's Taylor bound for cusp
  forms (`JacobiDimBound`) and its theta Fourier–Jacobi formula (`ThetaJacobi`), and the product
  with `E₄ᵃE₆ᵇ` (`JacobiMul`, with S55's `mono`).
- **`heat_S_law`, `modHeatCoef_mem`, `eSixOne`, `jacobiSixOne_eq`, `finrank_jacobiOneCoeffs_even`.**
  The heat operator `L_m = 8πim∂_τ − ∂²_z`, its `E₂`-modification `J_{k,m} → J_{k+2,m}` (index 1
  here), `J_{6,1} = ℂE_{6,1}` and `dim J_{k,1} = dim M_k + dim S_{k+2}` for every even `k ≥ 4`
  (Eichler and Zagier 1985, §3 and Theorem 3.5 `[memory]`), with the transformation of `E₂`
  (Mathlib). Our links reach them through termwise derivatives along the lines `t ↦ (t, at + b)`
  in place of a joint chain rule, the corpus's `chi2_S` at every `z`, and §1s's splitting.
- **`wr_eq_mul_eta_pow` (for every `λ`), `indicial_eq`, `wr_eq_zero_of_eigen`, `solvesMMS_e8Char`,
  `e8Char_neg_one_div`, `eq_smul_e8Char`.** The second-order modular equations of Mathur, Mukhi
  and Sen (1988) with Wronskian index 0, their indicial roots and list of central charges
  (Kaneko–Zagier and Kaneko–Koike for the equivalent equation on modular forms `[memory]`), and
  `j^{1/3} = E₄/η⁸ = θ_{E₈}/η⁸` as the `(E₈)₁` character (Hecke, Witt; Klein's `j` `[memory]`).
  Our links reach them through §1z's Abel route with `λ` free, §1s's `θ_{E₈}(τ, 0) = E₄` and §1x's
  Serre-flat `ηᵏ`.
- **`solvesMMS_dualMap`, `dualMap_dualMap`, `bilinear_dualMap`, `e7Char_neg_one_div`,
  `e8Char_eq_coset`.** The pairing of the MMS list under `c ↔ 8 − c` as cosets of `(E₈)₁`, the
  `(E₇)₁` modular data and the conformal embedding `(A₁)₁ × (E₇)₁ ⊂ (E₈)₁` with
  `χ_{E₈} = Σ_μ χ^{A₁}_μχ^{E₇}_μ` (Mathur, Mukhi and Sen; Kac and Peterson; Goddard, Kent and
  Olive `[memory]`). Our links reach them through `Φ_c`, found from §1y's basis of
  `J^cusp_{16,1}`, and through §1z's `W(χ₀, χ₁) = πiη⁴`, which is the coset identity.

## 5. What the libraries had, and what this adds

The listing was made on 6 Dec 2026 at TauCeti pin `0ebf08ec8a`.

- **TauCeti `CategoryTheory/Monoidal/FSymbols/`** (`Defs, Basic, Model, Extraction,
  Reconstruction, Transport`) has the symbols, the trivial and symmetric `ofMul` symbols, and the
  subsingleton case. Its Transport docstring mentions the `F = −1` symbols of `ℤ/2` with
  `R = ±i` over `ℤ[i]`, but it defines neither them nor any cocycle F-symbols.
- **`Braided/`** (`Adjunction, Balanced, Basic, Functor, ListTensor, Ribbon, TensorPow`) and
  **`Grading/`** (`Adjoint, Character, Classification, MonoidalAut, Universal`) contain no
  bicharacter, quadratic form or abelian cocycle. The grep was for `quadratic`, `bicharacter`,
  `Joyal` and `Eilenberg`. The `Joyal` hits cite their tensor-calculus conventions.
- **Mathlib** has no bicharacters or quadratic forms on groups as braiding data. The octo
  distances were 0.79–0.89.
- **Our corpus** had nothing either. This was found by grep before S76. On the owner's request
  the check was repeated on 6 Dec 2026 over the promoted public repository as well:
  - `morley-smith-formal` at `origin/main` (`2aadd4e`, 748 Lean files) and `origin/promotion`;
  - the staging worktrees `msf-promote` and `msf-promotion`;
  - the grep was `git grep` for `RSymbols`, `FSymbols`, `bichar`, `semion`, `braiding`,
    `braided`, `QuadForm`, `Milgram`, `gaussSign`, `FiniteQuadraticModule` and
    `discriminantQuadraticModule`.

  It found no braiding data. The `gaussSign` there is an unrelated sign table on `ℤ[i]`
  (`HeckeCharacters/GaussianPsi.lean`). The nearest result is `gauss4N_one` (`Siegel/`): it is
  Milgram's sum for `⟨2N⟩`, obtained from Shimura's multiplier (§1b).
- **TauCeti `IntegralLattice/RankOne/`** (`Basic`, `Discriminant`, `Characteristic`,
  `Hyperbolic`) has `rankOne a`, its discriminant group `≃ ℤ/|a|`, the values `q(k · g)`, and its
  signature. `IntegralLattice/Milgram.lean` proves Milgram by induction down to `⟨2m⟩`, whose
  Gauss sum it gets from `ModularForms/JacobiTheta/GaussSum.lean`. These were missed in the first
  listing of §5 (the grep was for `Milgram` and `gaussSum`, not `rankOne`). §6 then wrongly said
  that `⟨2N⟩` was not in TauCeti's model; it was found by `ls` of `IntegralLattice/` on 6 Dec.
- **TauCeti `LinearAlgebra/FiniteBilinearModule/`** (`GaussSum`, `Cyclic`, …) and
  **`IntegralLattice/Milgram.lean`** have the Gauss sum of a finite quadratic module, its
  invariant `gaussSign : ZMod 8`, and Milgram's formula. They do not have braidings. S76's
  `Milgram.lean` joins the two.
- **The Weil representation listing** (6 Dec 2026, TauCeti pin `0ebf08ec8a`).
  - TauCeti has no finite Weil representation on `ℂ[A]` for a `FiniteQuadraticModule`. The grep
    was for `weilS`, `weilT`, `Weil` and `metaplectic` in `LinearAlgebra/FiniteBilinearModule/` and
    `NumberTheory/ModularForms/ThetaSeries/`. It has the analytic laws on `ZLattice`'s own
    `DiscriminantGroup L`: `ZLattice.IsEven.thetaCosetClass_slash_T`,
    `ZLattice.IsIntegral.thetaCoset_slash_S` (with `discriminantPairingChar`) and
    `ThetaSeries/FiniteFourier.lean`. It also has the analytic `HeisenbergModel/WeilOperators.lean`.
    The next sentence of this listing was wrong: "Nothing in `ThetaSeries/` mentions
    `FiniteQuadraticModule` or `FiniteBilinearModule`, so there is no bridge between the two
    discriminant groups." TauCeti has the bridge, the rational model
    (`Algebra/Module/ZLattice/RationalModel.lean`: `ratModel`, `ratModelDiscriminantGroupEquiv`,
    `isEven_ratModel_iff`, `instIsNondegenerateRatModel`). `ThetaSeries/QExpansion.lean` and
    `ThetaSeries/FiniteFourier.lean` define the theta phases through it. The grep was for the
    names of the finite modules, not for `ratModel`. The search for §1d found it.
  - Mathlib has none.
  - PaperLib (commit `91adefe`) has `LinearAlgebra/FiniteBilinearModule/{WeilOperator, WeilRep,
    WeilBruhat, WeilCongruence, IsotropicInduction}.lean`. In the four files read there is no
    `sorry` and no `axiom`. `WeilOperator.lean` is copied (§1c).
  - AxiomMath `erh-totally-real` has a local and adelic Weil representation (`lean/New/Colmez/`),
    a different setting.
  - Our corpus and `morley-smith-formal` at `origin/main` (`2aadd4e`): `git grep` for `weilS`,
    `weilRep`, `Weil representation`, `modularS`, `S-matrix` and `zFourier` finds only `zFourier`
    (`Siegel/PlusSpaceComponents.lean`, also public) and prose in STRUCTURES 1.42–1.43 and the
    S70 notes. The row "Weil representation: not found" in PROOF-OUTLINES (genus-`g` table)
    predates the PaperLib scan.
- **The lattice bridge listing** (6 Dec 2026, TauCeti pin `0ebf08ec8a`).
  - TauCeti: the rational model above. `ThetaSeries/FiniteFourier.lean` identifies the
    character-weighted theta sum with `Σ_δ e(b_L(γ, δ)) θ_δ`, and `ThetaSeries/Inversion.lean` has
    the vector-valued inversion law `thetaCoset_S_smul`. Neither reads the law as a Weil operator
    or as the S-matrix of a braiding.
  - Our corpus and `morley-smith-formal` at `origin/main` (`2aadd4e`): `git grep` for `thetaVec`,
    `latticeModule`, `ratModelDiscriminantGroupEquiv`, `discriminantQuadraticChar` and
    `thetaCoset_S_smul` finds nothing outside `LatticeTheta.lean`.
- **The gluing listing** (6 Dec 2026, TauCeti pin `0ebf08ec8a`).
  - TauCeti has the overlattice package on the rational side. It covers intermediate carriers,
    integral and even ones as isotropic subgroups, `A_M ≅ H^⊥/H` and naturality
    (`IntegralLattice/Overlattice/`, `OrthogonalQuotient/{Bilinear, Quadratic, OrthogonalSum}`).
  - It also has the quadratic `orthogonalQuotient` with `|H^⊥/H| |H|² = |A|`, Gauss-sum reduction
    `G(A) = |H| G(H^⊥/H)` (`FiniteBilinearModule/Orthogonal/GaussSum.lean`), and the coset
    splitting `hasSum_thetaCoset_add_out` (`ThetaSeries/Basic.lean`).
  - It has no Weil operators, so it has no condensation map, and no theta statement for
    overlattices.
  - PaperLib (commit `91adefe`): `isotropicInd` and `isotropicRes` are defined in the copied
    `WeilOperator.lean`. The intertwining theorems (`weilS_comp_isotropicInd`) are in
    `IsotropicInduction.lean`. That file was not copied, and its proofs were not used: since
    6 Dec 2026 the owner's rule is to build our own, and §1e does.
  - Our corpus and `morley-smith-formal` at `origin/main` (`2aadd4e`): `git grep` for
    `orthogonalQuotient`, `isotropicInd`, `condens`, `IntermediateCarrier` and
    `hasSum_thetaCoset` finds only the copied `PaperLibWeilOperator.lean`. The prose mentions of
    gluing are in `CS-FRAMES.md` (`K₁₂ ⊕ K₁₂ ⊂ Λ`) and `DICTIONARY.md` (primitive overlattices).
- This file set adds:
  - the bicharacter dictionary;
  - cocycle F-symbols and abelian-cocycle R-symbols;
  - the odd-order classification;
  - the parity and the semion as symbols;
  - the obstruction `q² = ω`;
  - the bridge from TauCeti's discriminant forms.

- **Worked gluings (listed 6 Dec 2026).** TauCeti: `RootLattice/TypeD/Plus.lean`
  (`checkerboardPlusLattice`, `isLagrangian_checkerboardSpinorSubgroup`,
  `checkerboardPlusLattice_form`), `ConstructionA/{Basic, CoordinateDiscriminant, Even}.lean`
  (`zeroLattice`, `discriminantQuadraticIsometry`), `ThetaSeries/RankSixteen.lean` (`Θ_{D₁₆⁺} = E₄²`
  by uniqueness). `grep -rn "realModel" … (le|mono|Sub|sub|inclusion|Overlattice|ofLE|map)` over
  `TauCeti/` found no lemma placing a sublattice in an overlattice's real model space (only private
  Leech lemmas). In the corpus (tau-track, and morley-smith-formal at `origin/main` by `git grep`),
  `checkerboardPlusLattice`, `checkerboardSpinor` and `zeroLattice` occur in `Hub/CheckerboardRoots`,
  `Hub/D4Count`, `Hub/SchottkyCount`, `Hub/SerrePoint`, `Hub/K12Theta`, `S44/ProductPrinciple`,
  `S44/Systole/Split`, `S46/Schottky`, `Schottky/` (roots, counts and Schottky forms), none with a
  coset decomposition `Θ = θ_0 + θ_s`.

- **Codes and MacWilliams (listed 6 Dec 2026).** TauCeti `InformationTheory/Coding/`:
  `MacWilliams/{Basic, Elementary, Normalized, ZeroWhole}.lean`
  (`natCard_mul_weightEnumerator_euclideanDual`, by additive characters),
  `Binary/WeightEnumerator.lean` (`aeval_weightEnumerator_add_sub_of_isSelfDual`,
  `IsDoublyEven.aeval_weightEnumerator_mul_I`), `Binary/TypeII.lean` (`IsTypeII.eight_dvd_card`,
  from the invariances), `Discriminant.lean` (orthogonal complement = Euclidean dual, isotropic =
  doubly even). `grep -rln "weilS\|weilFourier"` over `TauCeti/` finds no file (the Weil
  operators are PaperLib's); `grep -rln "Gleason"` finds nine files, none about codes
  (Gleason–Montgomery–Zippin, Gleason's averaging argument, I. Gleason's specialization maps); no
  `gaussSign` lemma mentions `coordinatePower` (its Gauss sign is that of `pi`, by `rfl`). In the
  corpus, `git grep -i
  "macwilliams\|gleason"` at morley-smith-formal `origin/main` finds nothing; in tau-track,
  `weightEnumerator` and `MacWilliams` occur only in this file. `Hub/CodeTheta` (zeta-tate's
  consolidation) has the enumerator formula for `Θ_{A(C)}` by direct factorisation.
- **Codes over `ℤ/m` (§1h, 6 Dec 2026).** TauCeti has the Hamming MacWilliams identity over any
  finite ring with a primitive character, such as `ZMod m` (`MacWilliams/Basic.lean`), the
  Construction A criteria for evenness and unimodularity (`ConstructionA/Even.lean`, `Basic.lean`)
  and Type II codes over `ℤ/2^r` (`TwoPowTypeII.lean`). `grep -rn "complete weight"` over
  `TauCeti/` finds one unrelated line (`AlgebraicGeometry/.../FiveFork.lean`), and
  `grep "AdditiveCode (ZMod 4)"` finds no example code over `ℤ/4`; octo (mathlib corpus) returns
  nothing on complete weight enumerators. In the corpus, `git grep -il` for "complete weight",
  "completeWeight", "Klemm" and "octacode" at morley-smith-formal `origin/main` finds nothing,
  and tau-track has only STRUCTURES 1.105's proposal line.
- **Odd rank and `Mp₂(ℤ)` (§1i, 6 Dec 2026).** `grep -rliw "metaplectic\|Mp₂\|Mp2"` over
  `TauCeti/` finds seven files, all docstrings or references (Kudla's splitting of metaplectic
  covers in `HeckeCharacter/Splitting.lean` and `CMField/UnitaryGroup/{WeilData, FiniteVacuum}`;
  the Schrödinger model in `RepresentationTheory/Heisenberg/Schroedinger/Basic.lean`; Neuhauser,
  the Heisenberg cover and Reiter in three more); none defines a metaplectic group over `ℤ`. The
  same grep over Mathlib finds nothing. TauCeti has the presentation of `SL(2, ℤ)`, its
  abelianization `ℤ/12` (`slAbelianizationMulEquiv`), `η`'s transformation laws
  (`eta_neg_one_div`, `eta_add_one`) and theta inversion for rank `2k` only. PaperLib's Weil
  operators (§1c) come with PaperLib's own metaplectic group, which we did not use. In the corpus,
  morley-smith-formal `origin/main` lists "odd rank, half-integral weight, theta multiplier,
  metaplectic group, Weil representation" as not found (PROOF-OUTLINES, the 13 Nov 2026 table),
  and `Tones/formalization.yaml` lists the multiplier of `η` as not included; in tau-track the
  only other mention is a pointer in S73's `LatticeHeat.lean` to this item.
- **Harmonic theta series (§1j, 7 Dec 2026).** `find -ipath "*harmonic*"` over `TauCeti/` lists
  67 files; the ones on Fourier transforms or theta series are
  `Analysis/SpecialFunctions/Gaussian/Harmonic.lean` (degree one in every dimension,
  `fourier_inner_mul_cexp_neg_mul_norm_sq`; every degree on `ℂ`,
  `fourier_pow_mul_cexp_neg_mul_norm_sq`), `NumberTheory/LFunctions/Theta/Harmonic.lean` (Hecke's
  lemma on `mixedSpace K` for the harmonic factor of an infinity type: degree at most one at real
  places) and `Grossencharacter/Theta.lean` (Hecke's twisted theta series on the imaginary axis).
  `RingTheory/MvPolynomial/Harmonic{,/Orthogonal}.lean` is the algebra (Laplacian, Fischer
  decomposition), with no Fourier transform. `grep -rlE "spherical harmonic|harmonic
  polynomial|Hecke.?s identity|harmonic theta"` over TauCeti and Mathlib finds 26 TauCeti files
  and no Mathlib file; none has a harmonic theta series of a lattice in a Euclidean space of
  dimension `≥ 3`, a weight `n/2 + k` law, or a Weil representation on such series. In the corpus,
  `git grep -il` for "harmonic theta", "spherical harmonic", "isotropic power" and "cubic harmonic"
  at morley-smith-formal `origin/main` (`2aadd4e`) finds S42's harmonic theta series of `ℤ[i]`
  (ROADMAP row S42, on TauCeti's planar transform) and Note 10's planar cubic harmonic
  `K₄(x, y)` (`GaussianHeckeChar/Challenge.lean`): §1j is their rank-`n` form.
- **The Shimura lift (§1k, 7 Dec 2026).** octo queries "Shimura lift half-integral weight",
  "Shimura correspondence", "Hurwitz quaternion order", "Pythagorean quadruples quaternion" over
  Mathlib, TauCeti and the local index found no Shimura lift and no Hurwitz order. `grep -rniE
  "Shimura (lift|corresp|map)|Shintani|Niwa"` over TauCeti finds only
  `GroupTheory/FixedSubgroup/Shintani.lean` (Shintani descent for finite groups). PaperLib (`gh`
  code search for "Shimura correspondence", "Shimura lift", "half-integral weight Hecke") returns
  nothing on the lift; its `Shimura*` hits are the multiplier, the dimension formula, reciprocity,
  periods and unitary Shimura varieties. The corpus has no Lean lift (STRUCTURES calibrates
  Tunnell's), and `git grep` at morley-smith-formal `origin/main` finds none.
- **Every square class (§1l, 7 Dec 2026).** Corpus first: S73's `RayEuler.lean` (`e = 0`,
  `ray_eq` for odd `m`, `LSeries_ray`), `Hub/RamanujanEuler.lean` (`cohenAF = (μχ) ⋆ σ₁`, Cohen's
  tower over a Dirichlet character), `DIRICHLET-ALGEBRA-STRUCTURE.md` §5 item 4 (open), S69's
  `ShimuraLink` (the Shimura integral of Rankin–Selberg, a different object), and
  `Manin/Level11Twist` (`L(f ⊗ χ)` in weight 2). octo (`--scope everything`) for "Shimura
  correspondence square class twisted lift half-integral weight", "Hecke operator T(p^2)
  half-integral weight Fourier coefficients relation", "Dirichlet series of coefficients
  b(t m^2) quotient L-function quadratic character", "Kohnen Zagier Waldspurger central value"
  finds Mathlib's `DirichletCharacter.LSeries.mul_mu_eq_one` and `LFunction` but no
  half-integral `T(p²)` or ray identity. `grep -rliE "Kohnen|Waldspurger|halfIntegral"` over
  TauCeti (pin `0ebf08ec8a`) gives 17 files, all references in period polynomials, genus
  characters and root systems (7 Dec 2026).
- **The scalar `Γ₀(2)` form (§1m, 7 Dec 2026).** octo (`--scope everything`) for "Gamma0 2 is
  generated by T and the matrix (1 0; 2 1)" and "subgroup closure generators of congruence
  subgroup Gamma0" returns Mathlib's `Gamma0` API and `SL2Z_generators`, no generators of
  `Γ₀(N)`. `grep -rln "Gamma0 2\|Γ₀(2)"` over TauCeti (pin `0ebf08ec8a`) lists four files:
  `ThetaSeries/D4.lean`, `Modular/CosetTriple.lean`, `Modular/FareySymbol/Basic.lean` and
  `FareySymbol/Generators.lean` (`comap_group_gamma0Two`, used here). TauCeti's
  `ThetaSeries/GeneralLevel.lean` is the Hecke–Schoeneberg theorem for plain theta series
  (`thetaFormGamma0`), and `ThetaSeries/Basic.lean` and `Cusp.lean` have holomorphy and the cusp
  limit for plain coset theta series only (`grep -n "MDifferentiable\|IsZeroAtImInfty"` over
  `ThetaSeries/`); nothing for harmonic weights or the metaplectic slash.
- **The theta-side Fricke involution (§1n, 7 Dec 2026).** octo (`--scope everything`) for "dual
  lattice of a scalar multiple of the span of an orthonormal basis" returns Mathlib's
  `BilinForm.dualSubmodule_span_of_basis`. `grep -rn "dual_smul\|dual_span_orthonormal"` over
  TauCeti (pin `0ebf08ec8a`) finds `ZLattice.dual_smul` (`Scaling.lean`) and
  `dual_span_orthonormalBasis` (`Dual.lean`); `ZLattice.covolume_smul` and
  `IsUnimodular.covolume_eq_one` give the covolume. TauCeti's `ThetaSeries/Fricke.lean`
  (`thetaSeries_slash_frickeGL`) is the Fricke law for plain theta series `Θ_L`, with
  `√N • L^∨` as partner; no harmonic version and no similarity of a quaternion order.
- **The odd-weight bridge (§1o, 7 Dec 2026).** octo (`--scope everything`) for "Gamma0 4 is
  generated by -1, T and the matrix (1 0; 4 1)" returns Mathlib's `CongruenceSubgroup.Gamma0`
  API (`Gamma0_mem`, `Gamma0Map`, `Gamma0_is_congruence`), no generators; "metaplectic automorphy
  factor half-integral weight cocycle square root of cz+d" and "theta series of a lattice with
  harmonic polynomial is a modular form of half-integral weight on Gamma0(4)" return the
  discriminant `Δ`, `E₄`, `ModularForm.Λ` and `jacobiTheta_T_sq_smul`, nothing half-integral.
  `grep -rln "Gamma0 4"` over TauCeti (pin `0ebf08ec8a`) lists two files:
  `CongruenceSubgroups/Basic.lean` (`Gamma0_four_index`) and `JacobiTheta/Multiplier.lean`
  (`thetaAutomorphy` and Shimura's formula on `Γ₀(4)`, used here). TauCeti's worked Farey symbols
  are `levelOne`, `oddSingleton`, `gamma0Two`, `gammaTwo` and `indexSeven43`, none for `Γ₀(4)`.
  Corpus: `Siegel/PlusSpace.lean` says its route "avoids square roots and generators of `Γ₀(4)`";
  `Siegel/PlusSpaceConverse.lean` uses `(1 0; 4 1)` as one element; `HalfIntegralLaw` is used by
  `S73/LatticeHeat` (`θ³`, from the theta monoid) and `Siegel/TunnellSeries`. `git grep "Gamma0 4"`
  over `morley-smith-formal` at `origin/main` lists the same `Siegel/` files.
- **Levels `4N` (§1p, 7 Dec 2026).** octo (`--scope everything`) for "Jacobi forms correspond to
  vector-valued modular forms for the dual Weil representation" returns Mathlib's `ModularForm`
  basics (`levelOne_weight_four_rank_one`, `E₄`, `mvPolynomialEquiv`), nothing vector-valued; for
  "Weil representation of negated finite quadratic module dual representation" it returns
  `QuadraticForm.toDualProd`, `QuadraticMap.instNeg`, `sigNeg_neg`. `grep -rln "weilRep.*\.neg\|
  dualWeil\|dual Weil"` over `TauTrack/` and TauCeti (pin `0ebf08ec8a`) lists only
  `Braiding/RankOneJacobi.lean` (a docstring: the generators); `git grep` over
  `morley-smith-formal` at `origin/main` finds no `weilRep`. TauCeti has
  `FiniteQuadraticModule.neg`, `gaussSign_neg`, `gaussSum_neg`, `isNondegenerate_neg` (used here).
  Corpus: the plus space at level `4N` (`PlusCuspFormLevel`, `toPlusCuspFormLevel`), the `S`-law
  of components (`CompData.SLaw`, `hComp_S`), the families `fourComp`, `discComp`,
  `CompData.ofJacobi`, and `sum_levelPart` (`PlusSpaceLevelFour`); no `Mp₂(ℤ)` statement.
- **The pairing (§1q, 7 Dec 2026).** octo (`--scope everything`) for five queries ("Weil
  representation of the negated discriminant form is dual …", "invariant bilinear pairing between
  Weil representation of A and A(-1)", "Lagrangian self-dual isotropic subgroup gives invariant
  vector …", "theta decomposition of Jacobi form as pairing …", "Weil representation of orthogonal
  direct sum is tensor product") returns Mathlib only: `QuadraticForm.toDualProd`,
  `RootPairing.InvariantForm`, `Representation.tprod`, `jacobiTheta`, no Weil representation.
  TauCeti (pin `0ebf08ec8a`) has no finite Weil operators (its `weilRep` is the Heisenberg model's,
  `Analysis/HeisenbergModel/WeilOperators.lean`). In `TauTrack/`, `weilRep` or `weilSMp` next to
  `.prod` occurs only in this file; `PaperLibWeilOperator.lean` uses `A₀.prod A₀.neg` only as the
  witness for `(ST)³ = C`. `morley-smith-formal` at `origin/main` has no `weilRep`. PaperLib
  (`gh search code`, `google-deepmind/formal-papers`): `LinearAlgebra/FiniteBilinearModule/
  WeilRep.lean` has `weilRep_prod_intertwine` (its own `Mp₂(ℤ)` Weil representation on `A ⊕ B`
  through `prodTensorEquiv`), `weilInner_weilRep` (unitarity) and `isotropicRes_comp_weilRep`, and
  nothing on `A.neg` or the bilinear pairing of `A` with `A(−1)`; `JacobiForms/
  ThetaDecomposition.lean` has Eichler–Zagier Theorem 5.1 as a decomposition of Fourier
  expansions, and `IndexThetaSeries.lean` a unitary DFT matrix, with no `S`-law of the theta vector.
  So `weilRep_tensor` repeats PaperLib's intertwining for our presented `Mp₂(ℤ)`, proved here on
  generators, not ported; `diagPair_weilRep`, `mslash_pair` and the Jacobi `S`-law through the
  pairing are not in the libraries listed.

- **§1r, lattice index (listed 7 Dec 2026).** Octo (`--scope everything`; "Jacobi form of lattice
  index theta function transformation", "theta function of a lattice with elliptic variable S
  transformation", "E8 lattice Jacobi theta function weight 4", "Eisenstein Jacobi form E_{4,1}")
  returns Mathlib's `jacobiTheta_S_smul`, `jacobiTheta_T_sq_smul`, `jacobiTheta₂` and `E₄` only.
  TauCeti (pin `0ebf08ec8a`): `grep -rln "JacobiForm|LatticeIndex|ellipticVariable"` finds only
  `Geometry/Manifold/Riemannian/Cone/JacobiForm/` (Jacobi fields, unrelated); its lattice theta
  functions (`ZLattice.thetaCoset`, `thetaCoset_S_smul`) have no elliptic variable. `TauTrack/`:
  `Siegel/` has scalar-index Jacobi forms (`JacobiForm`, `jacobiThetaL` with elliptic laws only,
  `JacobiIndexOne`, `JacobiDimBound` for cusp forms, `PhiTwelveForm`) and no `S`-law of
  `jacobiThetaL` and no `E_{4,1}`. `morley-smith-formal` at `origin/main` (`git grep`): the same
  `Siegel/` files and theta series without an elliptic variable. PaperLib
  (`google-deepmind/formal-papers`, `JacobiForms/`: eleven files): `IndexThetaSeries.lean` has the
  unary index-`m` theta series with elliptic and `T` laws, the heat equation and a unitary DFT
  matrix, no `S`-law; `ThetaDecomposition.lean` has Eichler–Zagier Theorem 5.1 on Fourier
  expansions; no lattice index and no `E₈`. So `jtheta_S_smul`, the vector laws with `z`, the
  pairing in lattice index, `θ_{E₈}(τ, z)` and `e8LineJacobi` are not in the libraries listed.

- **§1s, `J_{4,1}` and products (listed 7 Dec 2026).** Octo (`--scope everything`; "Jacobi
  Eisenstein series of weight 4 index 1", "space of Jacobi forms of weight 4 and index 1 is one
  dimensional", "product of a modular form and a Jacobi form is a Jacobi form", "dimension of
  Jacobi forms of index one") returns Mathlib's `E₄`, `levelOne_weight_four_rank_one`,
  `ModularForm.mul`, `CuspForm.mulModularForm` and level-one dimensions only. TauCeti (pin
  `0ebf08ec8a`): `grep -rlnE "JacobiForm|E_\{4,1\}"` finds only the Riemannian
  `Cone/JacobiForm/` files. `TauTrack/` and `morley-smith-formal` at `origin/main` (`git grep
  "E_{4,1}|J_{4,1}|mulForm|jacobiOneCoeffs"`): only the docstring of `Siegel/JacobiDimEq.lean`
  citing Eichler–Zagier; `jmul`/`jmulMap` there multiply cusp coefficient functions, not
  `JacobiForm`s. PaperLib (`gh search code`, "JacobiForm", "eisensteinJacobi", "E41"):
  `EichlerZagierJacobi.lean` has products of Jacobi-invariant functions at the slash level and
  `WeakJacobiForm.lean` products of weak Jacobi series, with `φ_{−2,1}`, `φ_{0,1}`; no `E_{4,1}`, no
  `dim J_{4,1}`, no `E₈` line. So `jacobiFourOne_eq`, `lineCoef_root_eq`, `fjCoeff_two_thetaE8` and
  `finrank_jacobiOneCoeffs` are not in the libraries listed; `mulForm` is our own construction on
  the corpus type, not a port.

- **§1t, the heat operator and `E_{6,1}` (listed 7 Dec 2026).** Octo (`--scope everything`; "heat
  operator on Jacobi forms raises weight by two", "Jacobi Eisenstein series of weight 6 and index
  1", "modified heat operator with E2 quasimodular correction", "transformation of the derivative
  of a Jacobi form under S") returns Mathlib's `E₄`, `E₆`, `serreDerivative_E₆`,
  `normalizedDerivOfComplex_E₂`, `jacobiTheta_S_smul` and similar, nothing on Jacobi forms.
  TauCeti (pin `0ebf08ec8a`): `grep -rliE "heat ?operator|heatOperator|E_\{6,1\}|J_\{6,1\}"`
  finds only parabolic-PDE and Ricci-flow files, none mentioning Jacobi or modular forms.
  `TauTrack/` and `morley-smith-formal` at `origin/main` (`git grep`, same pattern): citations of
  Eichler–Zagier (`Siegel/JacobiDimEq.lean`, `JacobiMul.lean`) and S22's outline, which lists "the
  heat operator of a Jacobi form of index `m`" as not proved. PaperLib (`gh search code`:
  "heatOperator", "heat operator Jacobi", "eisensteinJacobi", "modifiedHeat"; "heat" in
  `EichlerZagierJacobi.lean`): PDE heat kernels, and `eichlerZagier_theta_heat_and_weil_unitary`
  (the heat equation of the theta components `θ_{m,μ}`); no heat operator on Jacobi forms, no
  anomaly, no `E_{6,1}`. So `heat_S_law`, `modHeatCoef_mem`, `eSixOne` and
  `finrank_jacobiOneCoeffs_even` are not in the libraries listed.

- **§1u, the heat operator in index `m` and the Serre reading (listed 7 Dec 2026).** Octo
  (`--scope everything`; "Serre derivative of vector-valued modular form with multiplier system",
  "Serre derivative transforms under S in half-integral weight", "heat operator on Jacobi form
  equals Serre derivative of theta components", "derivative of q-series termwise Cauchy product
  with E2") returns Mathlib's `Derivative.serreDerivative`, `serreDerivativeMF`,
  `serreDerivative_slash_equivariant` (weight `k ∈ ℤ`, scalar slash by `SL₂(ℤ)`),
  `normalizedDerivOfComplex_E₂` and `jacobiTheta_S_smul`; nothing in complex or half-integral
  weight, nothing with a matrix multiplier, nothing on Jacobi forms. TauCeti (pin `0ebf08ec8a`):
  `grep -rliE "serre ?derivative|serreDeriv"` finds no file; "heat operator" finds only §1t's
  parabolic-PDE and Ricci-flow files. `TauTrack/` and `morley-smith-formal` at `origin/main`
  (`git grep -lE "serreDerivative|heat operator|heatOp"`): only `SerreDerivative/Basic`,
  `Challenge` and `Solution` (`∂₁₂Δ = 0`, Ramanujan's vector field; scalar, level one). PaperLib
  (`gh search code`): "serreDerivative" gives `QuasiModular.lean`, `RankinCohen/Bracket.lean` and
  `ModularDifferentialEquation/`, all scalar on `ℍ`; "serreDerivative weil", "serreDerivative
  vector valued", "serreDerivative jacobi", "theta decomposition heat" and "modifiedHeat" give no
  hits. So `serreC_S`, `sLaw_serreFam`, `modHeatOp_eq_sum`, `exists_heat_jacobiForm`, and
  `heat_S_law` and `modHeat_mem` in index `m`, are not in the libraries listed.

- **§1v, `L_{10,1}φ_{10,1} = (2π²/3)φ_{12,1}` (listed 7 Dec 2026).** Octo (`--scope everything`,
  "Jacobi cusp form phi_{12,1} from phi_{10,1} by the heat operator") returns only Mathlib's
  `CuspForm.discriminant` lemmas. TauCeti (pin `0ebf08ec8a`):
  `grep -rliE "phiTwelve|φ_\{12,1\}|phi_\{12,1\}"` finds no file. PaperLib (`gh search code`:
  "phi_{12,1}", "phi121", "φ_{12,1}", "phi_{10,1}"): only `SiegelGritsenkoLift.lean` (`χ₁₀` as the
  Gritsenko lift of `φ_{10,1}`, known from S66) and an annotation file; no `φ_{12,1}`, no heat
  operator. The corpus has `φ_{10,1}`, `φ_{12,1}`, `χ₁₀`, `χ₁₂` as separate constructions (S66) and
  no relation between them. So `modHeatOp_phiTen`, `phiTwelveC0_eq`, `serreC_compTen` and
  `coeff₂_chiTwelveLift_heat` are not in the libraries listed.
- **§1w, the ladder in three pictures (listed 7 Dec 2026).** Octo (`--scope everything`): "Serre
  derivative second order modular linear differential equation theta function", "differential
  operator on Siegel modular forms of degree two determinant of derivatives Maass lift", "heat
  operator on Jacobi forms maps weight k to weight k+2" return Mathlib's
  `Derivative.serreDerivative`, `serreDerivativeMF`, `serreDerivative_E₂` (Ramanujan) and `E₄`
  only. TauCeti (pin `0ebf08ec8a`): `grep -rliE "serreDeriv|Serre derivative|heat
  operator|Kaneko|Mathur|modular linear differential|Maass lift|Saito.Kurokawa"`: "heat operator"
  only in Ricci flow and hyperfunctions (the PDE operator), "Kaneko" only in multiple zeta values.
  PaperLib (`gh search code`): "serreDerivative" finds `ModularDifferentialEquation/Basic.lean`
  (iterated Serre derivatives on `ℍ`, integral weight, level-one quasimodular forms, formal
  `q`-Serre derivatives) and `Extremal.lean` (low-depth quasimodular Sturm bound), `QuasiModular`,
  `RankinCohen/Bracket`; "Maass lift", "Saito-Kurokawa" find `SiegelFourierJacobi`,
  `MaassRecurrenceSpace`, `AndrianovSpinorFactor`, `ArthurPacket` (statements read, nothing
  ported); "heat operator Jacobi", "Kaneko Zagier" find nothing. None has theta components in
  half-integral weight, the plus-space Serre derivative, the operator `Δ` on degree-two Siegel
  series, or `χ₁₂`, `χ₁₄` through `Δ`. `morley-smith-formal` (`git grep origin/main`) has the
  Maass lift (S66, promoted) and no heat operator. So the theorems of §1w are not in the libraries
  listed.

- **§1x, the semion in Lean (listed 7 Dec 2026).** Octo (`--scope everything`): "Serre
  derivative of the Dedekind eta function vanishes", "derivative of eta power times function Serre
  derivative", "theta decomposition of Jacobi form eta^18 theta squared", "modular differential
  equation satisfied by theta function characters" return Mathlib's `Derivative.serreDerivative`
  API, `jacobiTheta`, `jacobiTheta₂` and the discriminant identities only. Mathlib has
  `logDeriv_eta_eq_E2` and `serreDerivative_discriminant` (`ϑ₁₂Δ = 0`, on `ℍ`). TauCeti (pin
  `0ebf08ec8a`): `grep -rln "serreDerivative\|logDeriv_eta\|semion\|Mathur"` finds nothing.
  `morley-smith-formal` (`git grep origin/main`): `logDeriv_eta` in `EtaQuotients/LogDerivative.lean`
  (log-derivatives of `η(w)/η(Nw)` and its powers) and `HeckeBoundary/EisensteinDlog.lean`;
  `cosetTheta` in `Hub/CodeTheta.lean`; no Serre-flat `ηᵏ` for general `k`, no theta components
  of `φ_{10,1}`, no equation for `θ_{1,μ}`. PaperLib as in the §1w listing (integral weight, level
  one). So `compTen_one`, `compTen_zero`, `serreC_eta_pow_mul`, `serreC_serreC_cosetTheta` and
  `serreC_serreC_semionChar` are not in the libraries listed.

- **§1y, weight 16 (listed 7 Dec 2026).** Octo (`--scope everything`): "Jacobi cusp forms of
  weight 16 index 1 dimension" returns Mathlib's level-one dimension formulas
  (`CuspForm.rank_eq_one_of_weight_eq_twelve`, `levelOne_weight_four_rank_one`) only; "heat
  operator Leibniz rule Jacobi forms" returns Lie derivations, vector-field Leibniz identities and
  `jacobiTheta₂_term_fderiv` only. Mathlib has Ramanujan's `serreDerivative_E₄`,
  `serreDerivative_E₆` (used here). TauCeti (pin `0ebf08ec8a`): `grep -rli "jacobi
  form\|JacobiForm\|heat operator"` finds only Jacobi fields on Riemannian cones and Ricci-flow
  heat equations. `morley-smith-formal` (`git grep origin/main`): `jacobiPair_bijective` (the free
  module, promoted from the corpus) and Serre derivatives of `E₄`, `E₆` in
  `SerreDerivative/Basic.lean`; no heat operator (`heatOp`, `modHeatOp`, "heat operator": no hits).
  PaperLib (`gh search code`): `JacobiForms/` has the Heisenberg–Jacobi group, slash action, theta
  decomposition, Maass recurrence and Fourier coefficients (statements read, nothing ported);
  "heat operator" finds only PDE heat semigroups. So `modHeatOp_mul`, `modHeatOp_pair`, the
  `L_{16,1}` matrix and `jacobiCusp_sixteen` with explicit coefficients are not in the libraries
  listed; the span itself is the corpus's `jacobiPair_bijective`.
- **§1z, the monodromy (listed 7 Dec 2026).** Octo (`--scope everything`): "Wronskian of two
  solutions of a second order linear differential equation", "Abel identity Wronskian derivative"
  return Mathlib's `Polynomial.wronskian` only; "modular linear differential equation solutions"
  returns the `ModularForm` API only; "theta function transformation tau plus one coset" returns
  Mathlib's `jacobiTheta_S_smul`, `jacobiTheta_T_sq_smul`, `jacobiTheta_two_add`. TauCeti (pin
  `0ebf08ec8a`): `grep -rli wronskian` finds Wronskians of function fields
  (`FieldTheory/FunctionField/Differential/Wronskian.lean`: non-zero iff independent over the
  constants), of derivations and of Hasse derivatives, all algebraic;
  `grep -rl "\^ 42\|Mathur\|modular linear differential"` finds nothing. TauCeti has `eta_add_one` and `eta_neg_one_div` (used
  here). `morley-smith-formal` (`git grep origin/main`): the Wronskian of `φ, ψ` at `ρ`
  (`LatticeLadder/AtRhoRungThree.lean`, `φψ + 4(φθψ − θφψ) = 2P⁶`), the same shape of identity
  (a Wronskian equal to an eta power) for a different pair; no MLDE solution space, no semion
  `S`, `T`. PaperLib (`gh search code`): `ModularDifferentialEquation/Wronskian.lean` has the
  holomorphic Wronskian on `ℍ` with "non-zero iff linearly independent" for any finite family
  (`wronskianDet_ne_zero_of_linearIndependent`, `exists_linearDependent_of_wronskianDet_eq_zero`),
  quasimodular orbit bases and low-depth dimension formulas; `Extremal.lean` has a quasimodular
  Sturm bound (statements read, nothing ported; our independence is the easy direction, from
  `W(χ₀, χ₁) = πiη⁴`). "Mathur" finds nothing relevant. So `wr_eq_mul_eta_pow`, `nW_eq`,
  `wr_semionChar_eq_pi`, `solvesSemion_iff`, the `T`, `S` laws of `θ_{1,μ}/η` and
  `eq_smul_semionChar_zero` are not in the libraries listed.
- **§1aa–§1ab, the MMS family, `E₈`, the duality and `E₇` (listed 7 Dec 2026).** Octo
  (`--scope everything`): "second order modular differential equation E4 coefficient solutions",
  "E8 lattice theta series divided by eta to the eighth", "cube root of the j invariant",
  "operator mapping solutions of one modular differential equation to another", "Wronskian of
  solutions of a modular linear differential equation" return Mathlib's `E₄`, `eta`,
  `serreDerivative_E₄`, `WeierstrassCurve.j` and `Polynomial.wronskian` only; "E4 cubed minus E6
  squared equals 1728 times eta to the 24" returns `discriminant_eq_E₄_cube_sub_E₆_sq` (used here).
  TauCeti (pin `0ebf08ec8a`): `grep -rliE "Mathur|E₇|\bE7\b|kaneko|modular linear
  differential|coset character|jInvariant"` finds only a variable named `E₇` in
  `ThetaLift/ChainErrorBudget.lean` and unrelated profinite and root-datum files; TauCeti has
  `comp_ofComplex_S_transform`, `eta_add_one`, `eta_neg_one_div_sq`, `im_neg_one_div_pos` (used
  here). Own corpus (`TauTrack/`, `docs/`, `scripts/`): only §1x–§1z's semion files and their
  docs mention Mathur–Mukhi–Sen; `dualMap` elsewhere is Mathlib's `LinearMap.dualMap`.
  `morley-smith-formal` (`git grep origin/main`): the only hit is a Kaneko–Zagier citation for
  supersingular polynomials (`EisensteinLine/Supersingular.lean`); no `E₄/η⁸`, no `E₇`, no MLDE.
  PaperLib (`gh search code` in `google-deepmind/formal-papers`): "MathurMukhiSen", "E7
  character", "Kaneko Zagier" find nothing; "ModularDifferentialEquation" finds
  `Extremal.lean` (quasimodular extremal forms, read for §1z). So `SolvesMMS` with Abel for every
  `λ`, `eq_smul_of_wr_eq_zero`, the `E₈` vacuum laws, `dualMap` with `solvesMMS_dualMap` and
  `dualMap_dualMap`, `dualMap_eight_eq_const`, the `E₇` characters and `e8Char_eq_coset` are not
  in the libraries listed.

## 6. Open

1. **Even order in general.** Cyclic groups are done (§1b, `cyclicBraiding_quadForm`). Still
   open: non-cyclic groups of even order, such as `ℤ/2 × ℤ/2` and the discriminant of `D₄`.
2. **`q` is quadratic for every abelian cocycle.** Done (§1c, `AbelianCocycle.quadForm`).
3. **Gauss sums.** Done (§1a, §1b). The anti-semion's form `ℤ/2`, `q(x) = −x²/4`, has invariant
   `−1` (§1p, `gaussSign_dualModule` at `N = 1`). Still open: the anti-semion `ζ = −i` as a
   braiding over its associator, and as `⟨−2⟩` through TauCeti's
   `gaussSign_discriminantQuadraticModule_rankOne` (which covers `m < 0`).
4. **Modularity.** `S`, `T` and their relations are done (§1c). Still open:
   - the representation of `Mp₂(ℤ)` itself is done (§1i, `weilRep` on the presented group);
   - the dual Weil representation on all of `Mp₂(ℤ)` for the plus-space components is done
     (§1p: the Weil representation of `⟨−2N⟩`, and the `S`-law is invariance);
   - the bridge from TauCeti's `ZLattice.DiscriminantGroup` to `FiniteQuadraticModule` is done
     (§1d, through TauCeti's rational model): the theta vector carries `S` and `T`. Odd rank is
     done (§1i: `Mp₂(ℤ)` presented, its Weil representation, the theta vector of every rank in
     weight `n/2`), and so are harmonic weights (§1j: weight `n/2 + k`). Still open: the
     identification with the
     analytic `Mp₂(ℤ)` of pairs `(γ, √(cτ + d))` in odd weight (even weight is §1m's
     `mslash_eq_slashSL`; odd weight on `Γ₀(4)` for `2`-torsion modules is §1o's
     `halfIntegralLaw_of_mslash`; for `ρ(t)⁴ ≠ 1` the plus space at level `4N` is §1p, through
     theta components). The pairing `Σ_μ F_μθ_μ` is the condensation of `⟨2N⟩ ⊕ ⟨−2N⟩` along its
     diagonal Lagrangian (§1q); open there: the lattice gluing into `U`. Lattice index is done
     (§1r: the `z`-theta vector of any even `L` with `S`, `T` and elliptic laws, `θ_{E₈}(τ, z)` of
     weight 4 and index `E₈`, the root line a corpus `JacobiForm 4 1`); the
     identification with `E_{4,1}` is done (§1s: `J_{4,1} = ℂ·θ_{E₈}(τ, zα)`, and
     `dim J_{k,1} = dim M_k + dim S_{k+2}` for every even `k ≥ 4` with §1t's `E_{6,1}`); open
     there: a lattice-index Jacobi form type. The
     scalar `Γ₀(2)` form of the Shimura lift and the newform identification are done (§1m, with
     S73's 1.118), and so is its Fricke involution on the theta side (§1n, with S73's 1.120);
   - genus `g`: `Sp(2g, ℤ)` on `ℂ[A]^{⊗g}` (S73 H3; PaperLib's `prodTensorEquiv`);
   - condensation of a boson subgroup is done (§1e, our own proof that the fibre sum intertwines
     `S` and `T`), and so is gluing for theta series, with worked examples `Dₙ ⊂ Dₙ⁺` and
     Construction A (§1f). Still open: transporting TauCeti's `A_M ≅ H^⊥/H` to
     `latticeModule hM`, and `K₁₂ ⊕ K₁₂ ⊂ Λ₂₄`. The coset values, the coding side and their
     join through `latticeModule` of `A(0)` ≅ `semions ι` are done (§1g), and so are codes over
     `ℤ/m` for even `m` (§1h) and odd `n` (§1i); open there: odd `m`, and `A₄(K_n) = D_n⁺`. The
     Schottky pair `E₈ ⊕ E₈`, `D₁₆⁺` (S44, S46) could take the spinor gluing to genus `g`.
5. **Links inside the corpus.**
   - The half-spin modules of S49 (`(−1)^F`).
   - The lattice vertex algebras of S70: `A₂`, and `E₈` with trivial category.
   - The theta transformation laws at genus `g`, through `Sp(2g, ℤ)` acting on `ℂ[A]^{⊗g}`.
6. **The MMS family** (§1aa–§1ab). Done: Abel and the eigenvalue law for every `λ`, `E₈` at
   `c = 8`, the duality `Φ_c` between `c` and `8 − c`, and `E₇` as `Φ₁` of the semion with
   `χ_{E₈} = Σ_μ χ^{A₁}_μχ^{E₇}_μ`. Still open:
   - `χ^{E₇}_μ = h_μ/η⁷` for the theta components of `E_{4,1}` in Lean (`ΔE_{4,1}` in
     `J^cusp_{16,1}`, a non-cusp `CompData`);
   - the pairs `2/5 ↔ 38/5`, `2 ↔ 6`, `14/5 ↔ 26/5` and the self-dual `4` from their characters;
   - whether the `c = 8` monodromy splits (the period `C` in §1aa).
