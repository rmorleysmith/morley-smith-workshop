# Ш(27a3)[3] = 0: progress

Loop prompt: `docs/RALPH-SHA3.md`. Sheet: `docs/CS-SHA3-27.md`. Started 28 Nov 2026 on the author's word (he
was asked whether to run Ш[3] now as its own batch, and agreed).

The work is on `E = E27Q : y² + y = x³` itself (not on S52's model), so no transfer is needed at the end, and
`c₃(E) = 1` is already proved there (`tamagawaNumberAt_curve27_primeThree`, `S56/BSD27Local.lean`).

## The route (fixed in iteration 1, after reading TauCeti's isogeny-Selmer files)

Notation: `φ = veluIsogeny E Φ : E → E'`, `Φ = {O, T, −T}`, `T = (0, 0)`, `φ̂ = φ.dual`. All local conditions are
indices of points (TauCeti `natCard_localCondition_selmerStructure`), so the local work at 3 is a count of points,
done with TauCeti's Kummer ratio `kummerRatio_eq_of_isMinimal_smul` (`[E₂(F) : φE₁(F)] / #E₁(F)[φ] =
|c|⁻¹·c(E₂)/c(E₁)` for minimal models, `φ*ω₂ = cω₁`, `2 ≠ 0`).

1. `E' = veluCurve E Φ = 27a1 : y² + y = x³ − 7` (A1), and `φ*ω' = ω`, so `c = 1` (A2).
2. At `ℚ₃`: `c₃(E') = 3` (Tate's algorithm, type IV*; C1), so the Kummer ratio of `φ` is 3 and
   `#H¹_φ(ℚ₃) = 3·#E(ℚ₃)[φ] = 9` (C2). TauCeti's product formula at a finite place,
   `#H¹_φ·#H¹_φ̂ = #E(ℚ₃)[φ]·#E'(ℚ₃)[φ̂]·#(ℤ₃/3)`, with `E'(ℚ₃)[φ̂] = 0` (C3), gives `#H¹_φ̂(ℚ₃) = 1`.
3. `E'[φ̂] ≅ μ₃` (TauCeti `kerCoeffWeilPairing`, since `E[φ] = Φ` is a trivial Galois module) and Kummer theory
   (`kummerIso`, `kummerMap_mem_unramifiedOutsideKummerCohomology_iff`) put `Sel_φ̂` inside the classes of
   `ℚ^×/ℚ^{×3}` unramified outside 3, i.e. `{1, 3, 9}` (B1). With `H¹_φ̂(ℚ₃) = 0` and 3 not a cube in `ℚ₃`:
   `Sel_φ̂ = 0` (D).
4. The class of 3 satisfies the `φ̂`-conditions away from 3 (unramified at good `p`, TauCeti
   `localCondition_selmerStructure_eq_unramifiedKerCohomology`; `E'` has good reduction away from 3), so the
   `φ̂`-Selmer group relaxed at 3 has index ≥ 3 over `Sel_φ̂` (B2).
5. TauCeti's orthogonality bound for `φ̂` at `S = {3}` (with `dual_dual`):
   `[Sel_φ̂^{3} : Sel_φ̂]·[Sel_φ : Sel_φ,{3}] ≤ [H¹(ℚ₃, μ₃) : H¹_φ̂(ℚ₃)] ≤ 9`, so `[Sel_φ : Sel_φ,{3}] ≤ 3` (F);
   `Sel_φ,{3} = 0` because a homomorphism `G_ℚ → ℤ/3` unramified everywhere is trivial (Minkowski, E). So
   `#Sel_φ ≤ 3`.
6. `Ш(E)[φ] = 0`: `#Sel_φ = [E'(ℚ) : φE(ℚ)]·#Ш(E)[φ]` (`card_selmerGroup`), `φE(ℚ) = φΦ = 0` and
   `(3, 4) ∈ E'(ℚ)` is nonzero, so the index is ≥ 3 (G). `Ш(E')[φ̂] = 0` from `Sel_φ̂ = 0`
   (`selmerShaMap_surjective`). Then `Ш(E)[3] = 0` through `φ̂∘φ = [3]` (H).

## Stages

| Stage | What | State | Lean / evidence |
|---|---|---|---|
| A1 | `Φ = {O, T, −T}`; Vélu's `X = x + 1/x²`, `Y = y − (2y+1)/x³`; `veluCurve E Φ = 27a1` | **done** | `S56/Sha27ThreeVelu.lean`: `kerΦ`, `three_nsmul_pointT`, `veluX_curve27`, `veluY_curve27`, `veluCurve_curve27` |
| A2 | `φ*ω' = ω`; `φ = phi27 : E → E'` of degree 3 | **done** | `Sha27ThreeVelu.lean`: `phi27` (Vélu then the identity change of variables onto 27a1), `pullbackDifferential_phi27`, `degree_phi27` |
| C1 | `c₃(27a1) = 3` (Tate, IV*) | **done** | `S56/Sha27ThreeTamagawa.lean`: `isTateTerminal_curve27a1_integer`, `tamagawaNumberAt_curve27a1_primeThree`; also `Δ_E27Q' = −3⁹` and `E27Q'.IsElliptic` in `Sha27ThreeVelu.lean` |
| C2a | Kummer ratio of `φ` over `ℚ₃` is 3 | **done** | `S56/Sha27ThreeLocal.lean`: `isGlobalMinimal_E27Q'`, `finiteKummerRatio_phi27_primeThree` (TauCeti `finiteKummerRatio_eq_of_isGlobalMinimal`) |
| C2b | `#E(ℚ₃)[φ] ≤ 3`, so `[E'(ℚ₃) : φE(ℚ₃)] = 3·#E(ℚ₃)[φ] ≤ 9` | **done** | `Sha27ThreeLocal.lean`: `natCard_ker_phi27_map_le` (any field of char. 0), `finite_ker_phi27_map`, `index_range_phi27_primeThree`, `index_range_phi27_primeThree_le` |
| C3a | `φ(T) = O` over every field `K ⊇ ℚ`; `#E(K)[φ] = 3` | **done** | `S56/Sha27ThreeKernel.lean`: `pointMap_eq_zero_of_mem_ker` (any field), `pointMap_phi27_map_pointT`, `natCard_ker_phi27_map` |
| C3b | `μ₃(ℚ₃) = 1` (`−3` not a square in `ℚ₃`); Galois-invariant elements of `KummerCoeff ℚ₃ 3` are 0 | **done** | `S56/Sha27ThreeMu.lean`: `not_exists_sq_eq_neg_three`, `eq_one_of_pow_three_eq_one`, `eq_zero_of_mem_H0_kummerCoeff_three` |
| C3c | `E'(ℚ₃)[φ̂] = 0`: an invariant `Q` pairs with the invariant `E[φ]` into `μ₃(ℚ₃) = 1`, so `Q = 0` (`kerCoeffWeilPairing_smul`, `_nondegenerate_right`) | **done** | `S56/Sha27ThreeDualKernel.lean`: `smul_kerCoeff_phi27_map` (G_K trivial on `E[φ]`), `ker_dual_phi27_map_eq_bot`, `ker_dual_phi27_primeThree_eq_bot` |
| C3d | `#H¹_φ̂(ℚ₃) = 1` (product formula at a finite place, Kummer ratio 3) | **done** | `S56/Sha27ThreeLocalDual.lean`: `natCard_quotient_three_adicCompletionIntegers`, `natCard_localCondition_phi27_primeThree` (`= 9`), `natCard_localCondition_dual_phi27_primeThree` (`= 1`) |
| C4a | The 3-adic facts for any Dedekind `R` with fraction field `ℚ` and `v(3) = exp(−1)`; `placeThree : HeightOneSpectrum (𝓞 ℚ)` | **done** | `S56/Sha27ThreeAdic.lean`: `irreducible_three_of_valued`, `eq_zero_of_mem_H0_kummerCoeff_three_of_valued`, `natCard_quotient_three_of_valued`, `placeThree`, `valued_three_placeThree`, `natCard_quotient_three_placeThree` |
| C4b | Kummer ratio 3 at `placeThree`: `c₃(E) = 1`, `c₃(E') = 3` and minimality at any `v` with `v(3) = exp(−1)` | done | `Sha27ThreeTamagawaPlace.lean`: `tamagawaNumberAt_curve27_of_irreducible`, `tamagawaNumberAt_curve27a1_of_irreducible`, `isMinimal_E27Q_placeThree`, `isMinimal_E27Q'_placeThree`, `finiteKummerRatio_phi27_placeThree` |
| C4c | At `placeThree`: `[E'(ℚ₃) : φE(ℚ₃)] = 9`, `#H¹_φ̂ = 1`, for the `Place ℚ` family of TauCeti's `Comparison.lean` | **done** | `S56/Sha27ThreeLocalPlace.lean`: `index_range_phi27_placeThree` (9), `index_range_dual_phi27_placeThree` (1), `natCard_localKummerCondition_phi27_placeThree` (9), `natCard_localKummerCondition_dual_phi27_placeThree` (1), `natCard_H1_dual_phi27_placeThree` (9), `index_localKummerCondition_dual_phi27_placeThree` (9, the local factor of stage F) |
| B1a | `E'[φ̂] ≅ μ₃` as Galois modules, and `H¹(K, E'[φ̂]) ≅ H¹(K, μ₃)` | **done** | `S56/Sha27ThreeMuEquiv.lean`: `weilDualAt` (`Q ↦ e_φ(P, Q)`, any isogeny, `P` fixed), `weilDualAt_bijective` (`P` generating), `h1WeilDualAt`, `exists_zmultiples_eq_top_kerCoeff_phi27_map` |
| B1b | Naturality: `ε` commutes with restriction to `ℚ_v` along `τ` (Kummer coefficients at the level `φ.degree`), and preserves unramified classes | **done** | `S56/Sha27ThreeMuLocal.lean`: `conjCoeff` (the local map `b ∘ ε ∘ a⁻¹`), `explicitMap1_explicitCoeff1_conj`, `explicitCoeff1_mem_unramifiedH1`, `explicitMap1_explicitCoeff1_mem_unramifiedH1`, `pointCoeffBaseChange_injective`, `kerCoeffBaseChange_dual_phi27_bijective` |
| B1c | Assembly: `ε_*` of a `Sel_φ̂` class lies in `unramifiedOutsideKummerCohomology τ {placeThree} 3`, so it is the Kummer class of `a` with `[a] ∈ ℚ({3}, 3)` | **done** | `Sha27ThreeSelmerKummer.lean`: `exists_kummer_of_mem_selmerGroup_dual`, `h1MuThree` |
| B1d | `ℚ({3}, 3) = {[1], [3], [9]}` | **done** | `S56/Sha27ThreeKummerGroup.lean`: `exists_eq_three_pow_mul_cube_of_mem_selmerGroup` (`a = 3^k·d³`, `k < 3`), `mk_three_pow_mem_selmerGroup`, `threeUnit` |
| D | `Sel_φ̂ = 0`, `Ш(E')[φ̂] = 0` | **done** | `S56/Sha27ThreeSelmerDual.lean`: `eq_zero_of_pow_three_eq_three_pow` (3, 9 not cubes in `ℚ₃`), `selmerGroup_dual_phi27_eq_bot`, `shafarevichTateGroupKer_dual_phi27_eq_bot` |
| B2a | `Sel_φ̂^{3}` (relaxed at 3) maps under `ε_*` into `{κ(1), κ(3), κ(9)}`: finite, `#Sel_φ̂^{3} ≤ 3` | **done** | `S56/Sha27ThreeRelaxed.lean`: `relaxedSelmerDual`, `h1MuThree_mem_range_of_mem_relaxedSelmerDual`, `natCard_relaxedSelmerDual_le`, `finite_relaxedSelmerDual` |
| B2b | `ε_*⁻¹ κ(3)` satisfies the local condition at every prime `v ≠ 3` (good reduction of both curves; `κ(3)` unramified at `v`; B1b's square backwards) | **done** | `S56/Sha27ThreeRelaxedClass.lean`: `muThreeInv` (`ε⁻¹`), `h1MuThree_symm_apply`, `kummerCoeffBaseChange_bijective`, `isElliptic_integralModel_E27Q_of_notMem`, `classThree` (`x₃`), `kerRes_classThree_mem_localKummerCondition` |
| B2c | `ε_*⁻¹ κ(3)` satisfies the local condition at the real place (`3` is a cube in `ℝ`), so `#Sel_φ̂^{3} = 3` | **done** | `S56/Sha27ThreeRelaxedReal.lean`: `kerRes_classThree_eq_zero_of_cube` (any `L ⊇ ℚ` where 3 is a cube), `kerRes_classThree_mem_localKummerCondition_inr`, `classThree_mem_relaxedSelmerDual`, `kummerMap_threeUnit_pow_ne_one` (3, 9 not cubes in `ℚ`), `classThree_ne_zero`, `two_nsmul_classThree_ne_zero`, `natCard_relaxedSelmerDual` (= 3) |
| E1 | A class of `Sel_φ,{3}` (strict at 3) restricts to an unramified class at every prime `v` | **done** | `S56/Sha27ThreeStrict.lean`: `strictSelmer`, `kerRes_placeThree_eq_zero_of_mem_strictSelmer`, `kerRes_mem_unramifiedKerCohomology_of_mem_strictSelmer` |
| E2 | Trivial action: such a class is a continuous homomorphism `χ : G_ℚ → ℤ/3` (TauCeti `H1EquivOfSmulEqSelf`), and `χ ∘ absoluteGaloisGroupMap τ_v` kills the local inertia `separableClosureInertiaSubgroup ℚ_v` for every `v` | **done** | `S56/Sha27ThreeStrictChar.lean`: `kerCoeffBaseChange_phi27_bijective`, `smul_kerCoeff_baseChange_phi27` (trivial `G_L`-action on `E(Lˢ)[φ]`), `strictChar` (`H1EquivOfSmulEqSelf`), `strictChar_apply_inertia` |
| E3a | Local converse, one place: if local inertia along `τ_v` maps into `E.fixingSubgroup` for a finite subextension `E ⊆ Kˢ` (any number field `K`), then some `w | v` of `E` has `e(w | v) = 1` | **done** | `S56/Sha27ThreeInertiaLocal.lean`: `exists_algHom_adicCompletion_eq_and_fixes` (TauCeti's extension to `E_w`, with: what fixes `τ(E)` fixes `τ'(E_w)`), `exists_ramificationIdx_eq_one_of_inertia_le` |
| E3b | For `E/K` Galois, all `w | v` share `e`, so `v ∉ ramifiedSupport K E` (Mathlib `Ideal.ramificationIdx_eq_of_isGaloisGroup`, TauCeti `mem_ramifiedSupport_iff_exists`) | **done** | `S56/Sha27ThreeInertiaGalois.lean`: `notMem_ramifiedSupport_of_inertia_le`, `isUnramifiedAt_of_inertia_le` |
| E4 | `Sel_φ,{3} = 0`: the fixed field of `ker χ` has empty ramified support, so degree 1 by Minkowski (TauCeti `finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn`, Mathlib `NumberField.exists_not_isUnramifiedIn`), so `χ = 0` | **done** | `S56/Sha27ThreeStrictZero.lean`: `eq_one_of_forall_inertia` (a continuous character of `G_ℚ` to a discrete group killing every inertia group is trivial), `strictSelmer_eq_bot` |
| F | `#Sel_φ ≤ 3` | **done** | `S56/Sha27ThreeSelmerBound.lean`: `natCard_selmerGroup_phi27_le` (TauCeti orthogonality bound for `φ̂` at `{3}`: `3 · #Sel_φ ≤ 9`) |
| G | `Ш(E)[φ] = 0` | **done** | `S56/Sha27ThreeShaPhi.lean`: `natCard_point_E27Q` (3), `pointMap_phi27_eq_zero`, `range_pointMapHom_phi27` (`φE(ℚ) = 0`), `three_le_natCard_point_E27Q'`, `shafarevichTateGroupKer_phi27_eq_bot` |
| H | `Ш(E)[3] = 0`: `torsionBy E27Q.sha 3 = ⊥`; BSD input restated | **done** | `S56/Sha27ThreeSha.lean`: `torsionBy_shafarevichTateGroup_three_E27Q` (any `τ`), **`sha_torsionBy_three_E27Q`**, `natCard_sha_E27Q_eq_one` (finite + no `p`-torsion for `p ≥ 5`), `birchSwinnertonDyer_27a3_of_sha_primes` |
| I | Records: S56-PROGRESS, PROOF-OUTLINES, CS-SHA3-27, STATUS, memory | **done** | S56-PROGRESS tenth entry and ledger lines; PROOF-OUTLINES "S56 (tenth)"; CS-SHA3-27 marked closed; STATUS-2026-11-28 rows; memory `s56-lattice-point-path` |

## Queue

(empty: the batch is complete.)

## Notes from iterations

**Iteration 1 (28 Nov 2026).** Search: TauCeti `GaloisCohomology/Selmer/Isogeny/*` (Selmer group, descent
sequence, `Sel_φ → Sel_n → Sel_φ̂` exact, local conditions as point indices, product formula at finite places,
orthogonality bound), `Isogeny/Velu/*` (curve characterised, coefficients not computed),
`Affine/Point/Index/Isogeny/Tamagawa.lean` (Kummer ratio = `|c|⁻¹·c₂/c₁`), `Isogeny/Differential.lean`
(pullback of differentials), `Isogeny/Dual/Basic.lean` (`dual_dual`, `comp_dual`),
`NumberField/Discriminant/RamifiedSupport/*` and `NumberField/GaloisCohomology/FiniteRamification.lean`
(field unramified ⇒ class unramified; the converse needed for E is not yet located). The explicit Kummer map
`δ(P) = f(P)` is not in TauCeti (`Isogeny/KummerCharacter.lean` has the character of a function only); the route
above avoids it. Earlier batches: S56 `BSD27Local.lean` has `c₃(E) = 1` by TauCeti's Tate algorithm (pattern
for C1), `ShaTransfer.lean` the change-of-variables transfer.

A1 by hand: `T + T = (0, −1)`; `x(P ± T) = ((y or y+1)/x)² − x`, so `X = (2y² + 2y + 1)/x² − x = x + 1/x²`;
`y(P + T) = −y³/x³ + y − 1`, `y(P − T) = −(y+1)³/x³ + y + 1`, so `Y = 3y + 1 − (2y+1)(x³+1)/x³ = y − (2y+1)/x³`;
with `s = x³`, `Y² + Y = s − 4 + 3/s + 1/s² = X³ − 7`. In Lean the equation is
`linear_combination (x³ − 2)²·(y² + y − x³)`.

**Iteration 2 (28 Nov 2026).** A2: `dX = (1 − 2/x³) dx` (Mathlib `Derivation.leibniz_inv`,
`leibniz_pow`) and `2Y + 1 = (2y + 1)(x³ − 2)/x³`, so `φ^*(dX/(2Y+1)) = dx/(2y+1)`; `x³ ≠ 2` because `x` is
transcendental. `phi27` composes TauCeti's `veluIsogeny` with `variableChangeIsogeny 1` so that the target is
`E27Q'` on the nose (no dependent rewriting later).

**Iteration 3 (28 Nov 2026).** C1: change of variables `(1, 3, 0, 4)` takes 27a1 to `[0, 9, 9, 27, 0]`, which
meets TauCeti's `IV*` stopping test at 3 (`b₆ = 81`); the Step-8 quadratic `y² + 9y` has the root 0, so
`tateLocalIndex = 3` (`tateLocalIndex_IVStar_of_hasTateYRoot`). Pattern copied from `BSD27Local.lean`'s `c₃ = 1`.

**Iteration 4 (28 Nov 2026).** C2a: both equations globally minimal (`Δ = −3³`, `−3⁹`, below `3¹²`; pattern of
`Period27.lean`'s `isGlobalMinimal_E27Q`); TauCeti's `finiteKummerRatio_eq_of_isGlobalMinimal` with `c = 1`
gives `1⁻¹·3/1 = 3`. Next: the kernel count over `ℚ₃`, then the index.

**Iteration 5 (28 Nov 2026).** C2b: `E(K)[φ] ≃ H⁰(G_K, E[φ])` (TauCeti `kerPointMapEquivInvariants`), a
subgroup of the geometric kernel, which has `deg φ = 3` points (`natCard_kerCoeff_eq_degree`; separability from
`isSeparable_dual_and_self_iff`, `3 ≠ 0`). The Kummer ratio then gives `[E'(ℚ₃) : φE(ℚ₃)] = 3·#E(ℚ₃)[φ]`. The
instance of `algebraMap ℚ ℚ₃` inside `finiteKummerRatio` differs from the default one; `finiteKummerRatio_def`
moves between them. In fact `#E(ℚ₃)[φ] = 3` (`T` is rational), but only the bound is needed. Note for C3: by
TauCeti's product formula at a finite place, `#H¹_φ·#H¹_φ̂ = #E(ℚ₃)[φ]·#E'(ℚ₃)[φ̂]·3`, so the Kummer ratio 3 gives
`#H¹_φ̂(ℚ₃) = #E'(ℚ₃)[φ̂]` whatever `#E(ℚ₃)[φ]` is; C3 needs `E'(ℚ₃)[φ̂] = 0` (from `E'[φ̂] ≅ μ₃` and
`μ₃(ℚ₃) = 1`). TauCeti's `natCard_H1_kerCoeff` (p-adic fields) gives `#H¹(ℚ₃, E'[φ̂]) = #ker φ̂ · #ker φ · 3`.

**Iteration 6 (28 Nov 2026).** C3a. Search: TauCeti has `ker_veluIsogeny` (the translation kernel is `Φ`) and
`mem_ker_iff_toPointHom_eq_zero`, but only over a separably closed field; no `ker_map`. The forward direction holds
over any field by the same argument through places (`Hom.pointMap_ofIsogeny_eq_iff_restrict`,
`translation_smul_pointEquivDegreeOnePlace`), proved here as `pointMap_eq_zero_of_mem_ker`. Then `φ(T) = O` over
`ℚ`, transported to every `K ⊇ ℚ` by `Hom.pointMap_map`, and with C2b `#E(K)[φ] = 3`. Consequence for C3c: `G_K`
acts trivially on `E(Kˢ)[φ]` (all three points are `K`-rational, `kerPointMapEquivInvariants`).

**Iteration 7 (28 Nov 2026).** C3b. Search: TauCeti `mem_H0_kummerCoeff_iff` / `baseRootsOfUnityEquivInvariants`
(invariants of `μ_n(Kˢ)` = `μ_n(K)`); `valued_three` (S56 `BSD27Local.lean`, `v(3) = exp(−1)`). A square has even
valuation (`WithZero.exp_log`, `exp_nsmul`), so `−3` is not a square, and `ζ³ = 1`, `ζ ≠ 1` would give
`(2ζ + 1)² = −3`.

**Iteration 8 (28 Nov 2026).** C3c. `E(Kˢ)[φ]` is fixed by `G_K` because its invariants already have 3
elements (C3a, `AddSubgroup.eq_top_of_card_eq`); then an invariant `Q ∈ E'(Kˢ)[φ̂]` pairs to invariant cube roots of
unity (`kerCoeffWeilPairing_smul`), all 0 over `ℚ₃` (C3b), so `Q = 0` (`kerCoeffWeilPairing_nondegenerate_right`).
The degree `deg φ_K = 3` is only propositional, so the vanishing of invariants is restated for any `n = 3`. This
also covers bridge B1's first half (`E'[φ̂] ≅ μ₃`) in the form the descent uses.

**Iteration 9 (28 Nov 2026).** C3d. TauCeti `natCard_localCondition_selmerStructure_mul_natCard_localCondition_dual`
gives `9 · #H¹_φ̂ = 3 · 1 · #(ℤ₃/3)`; `#(ℤ₃/3) = 3` through `integerEquivAdicCompletionIntegers`,
`irreducible_three_integer` and `residueFieldEquivAdicCompletion`. **Instances (for every later stage):** TauCeti's
Selmer structures are stated over a general field, so at `K = ℚ` they carry the general algebra structures on
`ℚ_v` and on the separable closures, not `DivisionRing.toRatAlgebra`. Files that state Selmer facts switch the
default off (`attribute [-instance] DivisionRing.toRatAlgebra`); the earlier local lemmas now take any
`[Algebra ℚ K]`. `Isogeny.baseChange` and `φ.map (algebraMap …)` agree only up to defeq of the curve types: pass
through `exact`/`have`, not `rw`.

**Iteration 10 (28 Nov 2026).** Reading `Selmer/Isogeny/Comparison.lean` and `Selmer/NumberField.lean`: the
orthogonality bound and `WeierstrassCurve.sha` use localisations indexed by `GlobalNumberFields.Place ℚ`, whose
finite places are `HeightOneSpectrum (𝓞 ℚ)` (completion `v.adicCompletion ℚ` by definition, as in Ш[2]'s
`placeTwo`). C1–C3d were done at `primeThree : HeightOneSpectrum ℤ` (where `tamagawaNumberAt` of the BSD statement
lives), a different type of completion. The field-generic lemmas (`natCard_ker_phi27_map`,
`ker_dual_phi27_map_eq_bot`, any `[Algebra ℚ K]`) carry over unchanged; the 3-specific ones are redone for any
Dedekind `R` with `v(3) = exp(−1)` (C4a now; C4b, C4c next) and specialised to `placeThree`. TauCeti's
`finiteKummerRatio_eq_of_isGlobalMinimal` and the Tamagawa machinery are generic in `R`. (Mathlib's
`adicCompletion.padicEquiv` identifies both completions with `ℚ_[3]`, but transporting point indices along it
would cost more than restating.)

**Iteration 11 (28 Nov 2026).** C4b. The Tate-algorithm proofs of `BSD27Local.lean` (type `II`) and
`Sha27ThreeTamagawa.lean` (type `IV*`) use the prime only through `Irreducible (3 : 𝒪[ℚ_v])`, so they are restated
for any Dedekind `R` with fraction field `ℚ` and finite quotients, with that hypothesis as the parameter, and
specialised with C4a's `irreducible_three_of_valued`. Minimality at `placeThree` by TauCeti's
`isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ` on the integer equation read over `𝓞 ℚ`
(`isMinimal_placeThree_of_not_dvd`: divisibility pulled back to `ℤ` by `Rat.ringOfIntegersEquiv`). Then the local
form `finiteKummerRatio_eq_of_isMinimal` (no global minimality over `𝓞 ℚ` needed), with `c = 1`, `2 ≠ 0` and
`deg φ = 3 ≠ 0` in `𝓞 ℚ` proved inline (TauCeti's own versions are private).

**Iteration 12 (28 Nov 2026).** C4c. Everything stated with `localKummerCondition` of `φ.baseChange ℚ₃`, which is
what the orthogonality bound of `Comparison.lean` multiplies (no `τ` needed locally). Index 9 from the Kummer
ratio and `#ker = 3`; index 1 for `φ̂` from TauCeti's `Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul`
(`9 · x = 3 · 1 · 3`); Kummer images via `Isogeny.range_kummerMap` and `natCard_range_kummerMap`; and
`#H¹(ℚ₃, E'[φ̂]) = 1 · 9` from local Tate duality, `natCard_localKummerCondition_mul_dual_eq_natCard_H1` at
`p = natGenerator placeThree`, which needs TauCeti's `FinitePadicExtension (v.adicCompletion ℚ) (natGenerator v)`
instance (`LocalField/RatCompletion.lean`) and `Isogeny.dual_dual`. **Stage F reading of the bound:** apply it to
`ψ = φ̂` at `S = {placeThree}`: `[Sel_φ̂^S : Sel_φ̂] · [Sel_φ : Sel_φ,S] ≤ [H¹(ℚ₃, E'[φ̂]) : H¹_φ̂] = 9`, with
`ψ̂ = φ̂̂ = φ` (`dual_dual`); with `Sel_φ̂ = 0` (D), the class of 3 in `Sel_φ̂^S` (B2, so the first factor ≥ 3) and
`Sel_φ,S = 0` (E), this gives `#Sel_φ ≤ 3`. Rare `rw` lesson: `Isogeny.baseChange` is an abbreviation that `rw`
does not unfold, so `degree_map` is applied by term (`degree_baseChange_phi27`).

**Iteration 13 (28 Nov 2026).** B1 split into a–d. Search: TauCeti has no comparison of the `φ̂`-descent with
field Kummer theory (checked `WeilPairing/{Kummer,KummerComparison,Rational,Isogeny}.lean`,
`Isogeny/KummerComparison.lean`); it has the pieces: `kerCoeffWeilPairing` with `_smul`, `_nondegenerate_right`
and base-change naturality `coe_kerCoeffWeilPairing_baseChange`; `explicitCoeff1`, `explicitCoeff1Equiv` and
commuting squares `explicitMap1_explicitMap1_of_comp_eq` (`ContCohomology/ExplicitFunctoriality.lean`); on the
Kummer side `unramifiedOutsideKummerCohomology` and `kummerMap_mem_unramifiedOutsideKummerCohomology_iff`
(`DedekindDomain/Kummer/SelmerGroup.lean`), both built from `explicitMap1` and `unramifiedH1`; and on the Selmer
side `kerRes_mem_unramifiedKerCohomology_of_mem_selmerGroup` (arbitrary localisation family, so the `Place ℚ`
family works at `.inl v`). B1a done generically. **For B1b:** the local `ε` uses the image `kerCoeffBaseChange τ P`
of the global generator, and lands in `KummerCoeff L (φ.baseChange L).degree`; that level equals `φ.degree` only
propositionally, so a cast of Kummer coefficients (compared through values in `Lˢ`, as
`coe_kerCoeffWeilPairing_baseChange` does) is needed.

**Iteration 14 (28 Nov 2026).** B1b, without a local Weil pairing and without the degree cast foreseen in
iteration 13: since `kerCoeffBaseChange τ : E'(ℚˢ)[φ̂] → E'(Lˢ)[φ̂]` is bijective (injective, and three points on
each side), the local map is *defined* as `ε' = kummerCoeffBaseChange ∘ ε ∘ (kerCoeffBaseChange)⁻¹`; it is
`G_L`-equivariant by the two equivariances along `absoluteGaloisGroupMap τ`, and the square commutes by
construction. Both Kummer coefficient modules are at the level `phi27.degree`, so no cast arises. Proved for
abstract discrete modules (`conjCoeff`), then `unramifiedH1` (kernel of restriction to inertia) is preserved by
any coefficient map. **For B1c:** the global `ε` is over `K = ℚ`, i.e. for `phi27` itself, not
`phi27.map (algebraMap ℚ ℚ)` (a different term); `smul_kerCoeff_phi27_map` and the generator lemma are stated for
the latter, so B1c restates them for `phi27` (`#E(ℚ)[φ] ≥ 3` from `pointT₀`, `pointNegT₀`, `0`, as in
`natCard_ker_phi27_map`).

**Iteration 15 (28 Nov 2026).** B1c in `Sha27ThreeSelmerKummer.lean`. Over `ℚ` itself: `G_ℚ` fixes
`E(ℚˢ)[φ]` (`#E(ℚ)[φ] ≥ 3` from `O, T, −T`, so the invariants are everything), `kerGen` generates, and
`h1MuThree := h1WeilDualAt phi27 … kerGen …` is `ε_* : H¹(ℚ, E'[φ̂]) ≅ H¹(ℚ, μ₃)`. Good reduction of 27a1 at
`v ∤ 3` by hand (`isIntegral_of_exists_lift` with lifts `0, 0, 1, 0, −7`; `Δ = −3⁹` a unit), and
`v ≠ placeThree → 3 ∉ v`. A `φ̂`-Selmer class at `.inl v` lies in the local Kummer condition
(`mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition`, read at `v.adicCompletion ℚ` by
definition), hence in `unramifiedKerCohomology` (`localKummerCondition_le_unramifiedKerCohomology`); B1b
carries it across `ε`, and `mem_unramifiedOutsideKummerCohomology_iff_exists` gives `a ∈ ℚˣ` with
`[a] ∈ ℚ({3}, phi27.degree)` and `kummerMap a = ε_* c`. The level is kept as `phi27.degree` (rewrite with
`degree_phi27` in B1d).

**Iteration 16 (28 Nov 2026).** B1d in `Sha27ThreeKummerGroup.lean`, all from TauCeti. Search: Mathlib's
`RingTheory/DedekindDomain/SelmerGroup.lean` defines `K⟮S, n⟯` and leaves the exact sequence as TODO; TauCeti
supplies it (`RingTheory/DedekindDomain/SInteger/SelmerGroup/Basic.lean`), with
`selmerGroup.exists_mul_pow_mem_unit` (when the primes of `S` generate the class group, `a·c^n` is an `S`-unit).
The class group of `𝓞 ℚ` is trivial (TauCeti `Rat.RingOfIntegers.isPrincipalIdealRing`, Mathlib
`card_classGroup_eq_one`), and TauCeti's `mem_sUnits_rat_iff_eq_sign_mul_prod` (`NumberField/SUnits/Rat/Structure.lean`)
writes a rational `{3}`-unit as `±3^z`. So `a = 3^(z mod 3)·(±3^(z div 3)/c)³`. Translating `{placeThree}` to
`{v | primesEquiv v ∈ {3}}` is `singleton_placeThree_eq`. Not needed after all: `Rat.padicValuation`
(Mathlib has only `valuation_equiv_padicValuation`, an equivalence, not an equality). **For D:** a Selmer class `c`
has `ε_* c = kummer(a)` with `a = 3^k d³`, so `ε_* c = k·kummer(3)`; at `placeThree` the local condition is trivial
(C4c, `#H¹_φ̂(ℚ₃) = 1`), so the restriction of `c` is 0, and the local `ε` is injective on `H¹` (`conjCoeff` is
bijective, so `explicitCoeff1` of it is an isomorphism), so `kummer(3^k)` restricts to 0 in `H¹(ℚ₃, μ₃)`, i.e. `3^k`
is a cube in `ℚ₃` (`kummerMap` injective mod cubes), which forces `k = 0` by valuation (`v₃(3^k) = k`, cubes have
valuation in `3ℤ`); then `ε_* c = 0` and `c = 0` (`h1MuThree` is an isomorphism).

**Iteration 17 (28 Nov 2026).** D in `Sha27ThreeSelmerDual.lean`, by the route recorded in iteration 16, with no
new search needed beyond TauCeti's `explicitMap1_kummerMap` (restriction of a Kummer class is the Kummer class of
the image), `kummerMap_eq_one_iff`, and `selmerShaMap_surjective` (`Sel_φ̂ ↠ Ш(E')[φ̂]`, the right end of the
descent sequence). The trivial local condition: `AddSubgroup.eq_bot_of_card_eq` on C4c's count. The cube test in
`ℚ₃`: `log ∘ Valued.v` turns `y³ = 3^k` into `3·log v(y) = −k`. One `rw` lesson: rewriting with
`← h1WeilDualAt_apply` leaves the generator hypothesis as a side goal unless it is passed by name
(`(hgen := zmultiples_kerGen)`). **For B2:** the class to exhibit is `ε_*⁻¹(κ(3))` in the `φ̂`-Selmer group relaxed
at `Sum.inl '' {placeThree}`; its local conditions are needed at every other place, including the real place
(`.inr`): at finite `v ∤ 3` use `localKummerCondition_eq_unramifiedKerCohomology` (both 27a3, `Δ = −27`, and 27a1
have good reduction there) and B1b's square read backwards (`conjCoeff` is bijective, so restriction of
`ε_*⁻¹(κ(3))` is unramified iff that of `κ(3)` is, which is `kummerMap_mem_unramifiedH1_iff` with `v(3) = 0`); at
the real place `H¹(ℝ, E'[φ̂])` should vanish (odd order module, `G_ℝ` of order 2) — search TauCeti for the
archimedean local condition first. Alternatively, if the relaxed group's index is easier to bound below through
the strict group of `φ`, re-read the bound in `Comparison.lean`.

**Iteration 18 (28 Nov 2026).** Re-reading the bound of stage F in `Comparison.lean`: for `ψ = phi27.dual` it is
`Sel_ψ.relIndex Sel_ψ^{3} · Sel_{ψ̂,{3}}.relIndex Sel_ψ̂ ≤ [H¹(ℚ₃, E'[φ̂]) : H¹_φ̂(ℚ₃)] = 9`, where Mathlib's
`H.relIndex K = [K : H ⊓ K]` (and `0` when infinite). With D the first factor is `#Sel_φ̂^{3}`, so B2 must show that
this group is finite and has 3 elements; with E the second factor is `#Sel_φ` (for `ψ̂ = phi27`, by
`Isogeny.dual_dual`), and stage G will also need `Sel_φ` finite (TauCeti `Selmer/Isogeny/Finite.lean`). B2 is split
into a (upper bound and finiteness: done), b (the finite places) and c (the real place). B2a reuses B1c's argument
with the relaxed hypotheses (`SelmerStructure.mem_selmerGroup_relaxedAt_iff`), and `κ(3^k d³) = κ(3^k)`. Name clash
met: `selmerStructure_localization` exists for both `Isogeny` and `WeierstrassCurve`; qualify. **For B2c:** rather
than `H¹(ℝ, μ₃) = 0`, use that `3 = (3^{1/3})³` in the completion at the real place, so `κ(3)` restricts to `0` there
(`explicitMap1_kummerMap`, `kummerMap_eq_one_iff`) and, across the square with bijective coefficient maps, so does
`ε_*⁻¹ κ(3)`, which is then in the local condition (a subgroup).

**Iteration 19 (28 Nov 2026).** B2b done. `ε⁻¹` is the inverse of `weilDualAt` as a `G_ℚ`-equivariant map
(`AddEquiv.symm_map_smul_of_map_smul`), and `ε_*⁻¹ = (ε⁻¹)_*` holds by `rfl`. At `v ∤ 3`, `κ(3)` is unramified
(B1d's `[3] ∈ ℚ({3}, 3)`), and a generic lemma carries unramifiedness across `(ε⁻¹)_*` with bijective coefficient base
change. Good reduction of 27a3 at `v` comes from `Δ = −27`, and that of 27a1 from B1c. Two build lessons:
(1) in one proof, the chain of rewrites (local condition = unramified, `kerRes` = `explicitMap1`, unfolding
`classThree`) followed by `exact` exhausts the kernel's memory, although elaboration is fast (`debug.skipKernelTC`
let it pass); split into three theorems, each is cheap. (2) `lake build` was killed, but not by Lean. Lake stores in
each module's trace the import warning "designed for use with the module system" for every import path, so the logs
grew with depth (2.4 GB for `Sha27ThreeRelaxed.trace`), and lake's output filled the RAM-backed `/tmp`. Fix:
`allowNonModules = true` in `tau-track/lakefile.toml` (Lake's documented opt-out; no rebuild triggered). The existing
traces' logs were deduplicated in place: build cache 16 GB → 1.9 GB, same 15858 jobs up to date.

**Iteration 20 (28 Nov 2026).** B2c done, so all of B2 is done: `#Sel_φ̂^{3} = 3`, the first factor of stage F's
bound. The real place: ℚ is totally real (Mathlib's `IsTotallyReal ℚ`), and its completion at an infinite place is
`≃+* ℝ` (`InfinitePlace.Completion.ringEquivRealOfIsReal`), which also supplies `CharZero` for the generic lemma. The
argument is stated for any `L ⊇ ℚ` of characteristic 0 in which 3 is a cube: B1b's square (`conjCoeff`) with
`kummerCoeffBaseChange_bijective`, then `explicitMap1_kummerMap` and `kummerMap_eq_one_iff`. That 3 and 9 are not
rational cubes comes from stage D's ℚ₃ lemma by mapping a rational cube root into ℚ₃. The lower bound is an
injection `Fin 3 → Sel_φ̂^{3}`, `k ↦ k·x₃`. **For E:** the strict group of `phi27` at `{3}` consists of classes of
`H¹(ℚ, ℤ/3)` (trivial action, B1c's `smul_kerCoeff_phi27`) that satisfy the local condition everywhere and are 0 at 3;
at `v ∤ 3` the condition is unramified (good reduction, as in B2b, for `phi27` itself). First search TauCeti for
`Hom(G_ℚ, ℤ/n)` unramified everywhere ⇒ 0 (class field / Minkowski; grep `unramified`, `abs_discr_gt_two`,
`Minkowski`, `isUnramified`), and check whether `strictAt` at 3 already forces the restriction at the inertia of 3 to
vanish (then only "unramified everywhere ⇒ trivial" is needed).

**Iteration 21 (28 Nov 2026).** Stage E split into E1–E4; E1 done. **What I searched:**
- Mathlib has Minkowski's theorem in the forms `NumberField.abs_discr_gt_two` and `NumberField.exists_not_isUnramifiedIn` / `finrank_eq_one_of_unramified` (`NumberTheory/NumberField/ExistsRamified.lean`). TauCeti adds the relative form `NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn`.
- TauCeti has trivial-action `H¹ ≃ continuous homs` as `H1EquivOfSmulEqSelf` (`ContCohomology/LowDegree.lean`).
- The bridge between global and local inertia exists in TauCeti in only one direction: away from the ramified support, local inertia fixes the field (`absoluteGaloisGroupMap_mem_fixingSubgroup_of_notMem_ramifiedSupport`, `LocalGlobal/AbsoluteGaloisGroup.lean`; `explicitMap1_mem_unramifiedH1_of_notMem_ramifiedSupport`, `GaloisCohomology/FiniteRamification.lean`). The converse (E3) is ours to build.

Pieces for E3:
- `exists_algHom_adicCompletion_eq` gives `w | v` and `τ' : E_w → ℚ_vˢ` compatible with `τ`;
- `separableClosureInertiaSubgroup_le_fixingSubgroup_iff` says inertia fixes `F` ⇔ `F/ℚ_v` is unramified (with a local-field structure on `F`);
- `ramificationIndex_adicCompletion` (`RingTheory/DedekindDomain/AdicValuation/RamificationIndex.lean`) says `e(E_w/ℚ_v) = e(w|v)`;
- `mem_ramifiedSupport_iff_exists` says `1 < e`;
- for Galois `E`, all `w | v` have the same `e`.

The step I expect to be hardest: inertia fixing `τ(E)` implies it fixes `τ'(E_w)`, since `E_w = ℚ_v·E`. Look for a lemma that the image of `ℚ_v ⊗ E` is all of `E_w`, or use that `τ'.fieldRange` is the compositum. TauCeti has no "ℚ has no unramified cubic character" result to reuse; the Kronecker–Weber file (`ClassFieldTheory/ClassFields/KroneckerWeber.lean`) would need the same bridge. In stage F the strict group is that of `phi27.dual.dual`; rewrite with `Isogeny.dual_dual`.

**Iteration 22 (28 Nov 2026).** E2 done. Proof steps:
- Take a cocycle `f` representing `c` (`QuotientAddGroup.induction_on`).
- Unfold unramifiedness: `unramifiedKerCohomology_eq_unramifiedH1`, `kerRes_eq_explicitMap1`, `unramifiedH1_def`, then `explicitMap1_mk` (it rewrites both maps).
- `G_{ℚ_v}` acts trivially on `E(ℚ_vˢ)[φ]` by the bijective base change, so `H1EquivOfSmulEqSelf` on the inertia group sends the zero class to the trivial character.
- Evaluating at `g` gives `b(f(τ_v g)) = 0`, and `b` is injective.

`erw` was needed where `explicitMap1_mk` and `H1EquivOfSmulEqSelf_mk` meet the `Z1` coercion; pass `smul_kerCoeff_phi27` explicitly to `H1EquivOfSmulEqSelf_mk`. **For E3** (the local converse), state it for any number field `K`, any `E : IntermediateField K Kˢ` with `[NumberField E]` and `IsGalois K E`, and any `τ`: if `absoluteGaloisGroupMap τ` maps inertia into `E.fixingSubgroup`, then `v ∉ ramifiedSupport K E`. E4 applies it to `E = fixedField (ker χ)`, which is Galois over `ℚ` since `ker χ` is normal.

**Iteration 23 (28 Nov 2026).** E3a done. It is stated for any number field `K`, finite place `v`, embedding `τ` and
finite subextension `E ⊆ Kˢ`, and builds the inertia bridge in the direction TauCeti lacks. Steps:
- Rerun TauCeti's proof of `exists_algHom_adicCompletion_eq` through `K_v ⊗ E ≅ ∏ E_u`. On pure tensors the map is
  `a ⊗ x ↦ a·τ(x)`, so a `K_v`-endomorphism fixing `τ(E)` fixes every value; no density argument is needed.
- An inertia element fixes `τ(E)` (`absoluteGaloisGroupMap_commutes`), so inertia lies in the fixing subgroup of
  `τ'.fieldRange`.
- With TauCeti's `finiteIntermediateField…` instances, `separableClosureInertiaSubgroup_le_fixingSubgroup_iff` makes
  that field unramified; then `IsUnramified.of_algEquiv` transfers this to `E_w`.
- `ramificationIndex_adicCompletion` turns it into `e(w | v) = 1`.

Build note: the TauCeti modules imported (`LocalGlobal.AbsoluteGaloisGroup`,
`AdicValuation.RamificationIndex`, `Unramified.Existence`) were not yet built in the pin; `lake build` of them took a
few minutes. **For E3b:** Mathlib `Ideal.ramificationIdx_eq_of_isGaloisGroup` (`NumberTheory/RamificationInertia/Galois.lean:140`)
needs an `IsGaloisGroup` instance for `Gal(E/K)` acting on `𝓞 E`; TauCeti's ramified-support files show the setup
(`exists_not_isUnramifiedAt_int_of_isGalois` in Mathlib's `ExistsRamified.lean` builds the action).

**Iteration 24 (28 Nov 2026).** E3b done (`Sha27ThreeInertiaGalois.lean`). For any number field `K`, finite place
`v`, finite Galois `E ⊆ Kˢ` and `τ`: if inertia maps into `E.fixingSubgroup`, then `v ∉ ramifiedSupport K E`. The
proof takes E3a's `w | v` with `e(w | v) = 1`; Mathlib's `Ideal.ramificationIdx_eq_of_isGaloisGroup` (with
`IsGaloisGroup.of_isFractionRing _ _ _ K E`) gives every prime `P | v` the same index; TauCeti's
`mem_ramifiedSupport_iff_exists` asks for one with `e > 1`; `omega` closes it. The TauCeti names live in
`TauCeti.NumberField` and must be written out in full, because Mathlib's `NumberField` shadows them. Corollary
`isUnramifiedAt_of_inertia_le` (from `isUnramifiedAway_ramifiedSupport`). **For E4:** the fixed field of `ker χ`
needs to be an `IntermediateField ℚ ℚˢ` that is finite (it has index ≤ 3) and Galois (`ker χ` is normal).
Minkowski (TauCeti `finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn` with `K = ℚ`, or Mathlib
`NumberField.finrank_eq_one_of_unramified`) then gives degree 1, so `ker χ = ⊤`.

**Iteration 25 (28 Nov 2026).** E4 done (`Sha27ThreeStrictZero.lean`): `strictSelmer_eq_bot`. Search: Mathlib
`FieldTheory/Galois/Infinite.lean` (`fixingSubgroup_fixedField` for a `ClosedSubgroup`, `isOpen_iff_finite`,
`normal_iff_isGalois`), `Subgroup.isClosed_of_isOpen`, `IntermediateField.finrank_eq_one_iff`,
`IntermediateField.fixingSubgroup_bot`; TauCeti `NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn`
(`ExistsRamified.lean`, a relative form of Mathlib's `exists_not_isUnramifiedAt_int`) with `F = ℚ`. The kernel
of `χ` is open because the target is discrete, hence closed; its fixed field is a finite Galois number field
(`{ to_finiteDimensional := hfin }`) whose primes are all unramified by E3b, so it is `ℚ`. Instance note: the
file needs `attribute [-instance] DivisionRing.toRatAlgebra` like its neighbours, or `τ` does not typecheck
against the `Algebra ℚ (SeparableClosure ℚ)` of the Selmer files; with it, `NumberField E` and `finrank ℚ E`
worked at once. **For F:** apply `relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le` with
`φ := phi27.dual`, `S = {3}`; the first factor is `#relaxedSelmerDual / #Sel_φ̂ = 3 / 1` (B2c, D), the second is
`[Sel_φ : Strict_{φ,{3}}] = #Sel_φ` (E4, after `Isogeny.dual_dual`); the right side is the product of the local
indices, 9 at 3 (`hfin` from `finite_H1_kerCoeff_adicCompletion_rat`).

**Iteration 26 (28 Nov 2026).** F done (`Sha27ThreeSelmerBound.lean`): `natCard_selmerGroup_phi27_le`. TauCeti's
`relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le phi27.dual τ {placeThree} (fun _ _ ↦ inferInstance)`,
then `rw` with `Finset.prod_singleton`, C4c's `index_localKummerCondition_dual_phi27_placeThree` (needs
`classical` for `DecidableEq ℚ₃`), `Isogeny.dual_dual` (rewrites inside `selmerStructure` without trouble),
`Finset.coe_singleton`, D's `selmerGroup_dual_phi27_eq_bot`, E4's `strictSelmer_eq_bot` and
`AddSubgroup.relIndex_bot_left` twice; B2c's `natCard_relaxedSelmerDual` gives `3 · #Sel_φ ≤ 9`, and `omega`.
`H.relIndex K = [K : H ⊓ K]`, so the first factor is `#Sel_φ̂^{3}` and the second `#Sel_φ`, as planned. **For
G:** TauCeti `card_selmerGroup` (`Selmer/Isogeny/Finite.lean:83`, needs `Algebra.IsSeparable` of the function
field, as in D, and `DecidableEq ℚ`): `#Sel_φ = [E'(ℚ) : φE(ℚ)] · #Ш(E)[φ]`. So it suffices that the index is at
least 3: `E'(ℚ)` has the points `(3, 4)`, `(3, −5)` of order 3 on `y² + y = x³ − 7`; show that the image of
`E(ℚ)` is `0` (S52's rank 0 for 27a3 gives `E(ℚ) = {O, T, −T}`, and `φ` kills `Φ`, C3a) or, without the rank,
that `Q = (3, 4)` is not in `φE(ℚ)` and neither is `2Q` (then the three cosets of `0, Q, 2Q` are distinct).

**Iteration 27 (28 Nov 2026).** G done (`Sha27ThreeShaPhi.lean`): `shafarevichTateGroupKer_phi27_eq_bot`. Search:
S56 `BSD27Local.lean` already had `mem_torsion_curve27` (rank 0 from S52) and `card_torsion_curve27` (3) for
`E27Q` itself, so `#E(ℚ) = 3`; Mathlib `AddSubgroup.eq_bot_or_eq_top_of_prime_card` with C3a's
`pointMap_phi27_pointT` gives `ker φ = E(ℚ)`. TauCeti `Selmer/Isogeny/Finite.lean`: `card_selmerGroup`
(`#Sel_φ = [E'(ℚ) : φE(ℚ)] · #Ш(E)[φ]`), `finite_selmerGroup_place` (unconditional), and
`Hom.finiteIndex_range_pointMapHom` (needs `fg_point_of_numberField` as a local instance) for the index being
nonzero, hence `E'(ℚ)` finite. The points `(3, 4)`, `(3, −5)` of `E'` give `#E'(ℚ) ≥ 3`; `nlinarith` closes
`#E'(ℚ) · #Ш[φ] ≤ 3`. Byproduct (not stated separately): `#E'(ℚ) = 3` and `#Sel_φ = 3`. **For H:** for `c` with
`3c = 0` in `Ш(E)`: `φ_* c ∈ Ш(E')[φ̂]` because `φ̂ ∘ φ = [3]` (TauCeti `shafarevichTateMap_comp`,
`Hom.ofIsogeny_comp_ofIsogeny`, `ofIsogeny_dual_comp_ofIsogeny`), so `φ_* c = 0` (D), so
`c ∈ Ш(E)[φ] = 0` (G). Here `Ш(E)` is `WE.shafarevichTateGroup τ`; then pass to `E27Q.sha` (TauCeti
`sha_eq_shafarevichTateGroup`, as in `finite_selmerGroup_place`) and, if needed, `ShaTransfer.lean`.

**Iteration 28 (28 Nov 2026).** H done (`Sha27ThreeSha.lean`): **`sha_torsionBy_three_E27Q :
AddSubgroup.torsionBy E27Q.sha 3 = ⊥`**, standard three axioms. No change of variables was needed: `phi27` is
built on `E27Q` itself, so TauCeti's `sha_eq_shafarevichTateGroup` (with `τ₀ = fun _ ↦ IsSepClosed.lift`) is the
only bridge. The chain: `ofIsogeny_dual_comp_ofIsogeny` + `shafarevichTateMap_comp` / `_nsmul` / `_id` give
`φ̂_*φ_* c = 3c`; D and G finish. Lean notes: `AddSubgroup.torsionBy A n` takes `n : ℤ`, so with a literal `3`
the membership is `(3 : ℤ) • c = 0` by definition (`torsionBy.nsmul_iff` only matches `↑(n : ℕ)`); then
`← natCast_zsmul` and `exact_mod_cast`. Also: `natCard_sha_E27Q_eq_one` by Cauchy (Mathlib
`exists_prime_addOrderOf_dvd_card'`) from `Ш` finite and `Ш[p] = 0` for primes `p ≥ 5`, and
`birchSwinnertonDyer_27a3_of_sha_primes`: BSD for 27a3 now rests on exactly those two inputs. **For I:** the
records listed in the prompt; then the promise.

**Iteration 29 (28 Nov 2026).** I done: the records listed above. The batch is complete:
`sha_torsionBy_three_E27Q` is proved with the standard three axioms, and everything is pushed.

## Questions for the owner

(none)
