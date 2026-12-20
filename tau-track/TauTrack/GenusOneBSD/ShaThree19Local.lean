/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GenusOneBSD.Velu19
public import TauTrack.GenusOneBSD.PrimeLevelInvariants
public import TauTrack.Szpiro.Places11
public import TauTrack.Szpiro.Tamagawa11
public import TauTrack.Szpiro.LocalCondition11
public import TauTrack.Szpiro.Reduction11

/-!
# Local data for Vélu's 3-isogeny `φ : 19a3 → 19a1`

This module establishes the local ingredients for the 3-isogeny descent on `19a1`:

1. **Differential pullback**: `pullbackDifferential_isogeny19` shows `φ^* ω₁ = ω₃` (so the
   scaling constant is `1`), using `dX/dx = (x³ − 2x − 2) / x³` and `2Y + 1 = (2y + 1) · (dX/dx)`.
2. **Places `3` and `19`, Tamagawa numbers, and minimality**: both `19a3` (`Δ = −19`) and `19a1`
   (`Δ = −19³`) are minimal at `3` and `19`, have `c₃ = 1`, and (from `PrimeLevelInvariants`)
   `c₁₉(19a1) = 3` and `c₁₉(19a3) = 1`.
3. **Local Kummer ratios**: `finiteKummerRatio_isogeny19_placeNineteen = 3` and
   `finiteKummerRatio_isogeny19_placeThree = 1`.
4. **Good reduction away from `19`** and **local Kummer conditions at `3` and `19`**:
   * `localKummerCondition_dual_isogeny19_placeNineteen_eq_bot`: **`H¹_φ̂(ℚ₁₉) = 0`**,
   * `index_localKummerCondition_dual_isogeny19_placeNineteen_le`: **`[H¹ : H¹_φ̂(ℚ₁₉)] ≤ 9`**,
   * `index_localKummerCondition_dual_isogeny19_placeThree_le`: **`[H¹ : H¹_φ̂(ℚ₃)] ≤ 3`**.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain ValuativeRel
open TauCeti TauCeti.Isogeny TauCeti.ContCohomology Polynomial
open TauTrack.BSDLadder TauTrack.Szpiro.Places TauTrack.Szpiro.Tamagawa
open TauTrack.Szpiro.LocalCondition TauTrack.Szpiro.Reduction
open scoped NumberField

namespace TauTrack.GenusOneBSD.ShaThree19

/-! ### 1. Differential pullback `φ^* ω₁ = ω₃` -/

section Differential

local notation "𝐱" => W19a3.genericX
local notation "𝐲" => W19a3.genericY
local notation "𝐃" => KaehlerDifferential.D ℚ W19a3.FunctionField

theorem aeval_genericX_W19a3_ne_zero {P : ℚ[X]} (hP : P ≠ 0) : aeval 𝐱 P ≠ 0 := fun h ↦
  transcendental_genericX W19a3 ⟨P, hP, h⟩

/-- Vélu's `X'` as a quotient of polynomials in `x`. -/
theorem veluX19_eq_aeval :
    veluX19 = aeval 𝐱 (X ^ 3 + C 2 * X + 1 : ℚ[X]) / aeval 𝐱 (X ^ 2 : ℚ[X]) := by
  rw [veluX19, velNX19]
  simp [map_ofNat]

/-- `r = dX'/dx = (x³ − 2x − 2) / x³`. -/
noncomputable def veluR19 : W19a3.FunctionField :=
  (𝐱 ^ 3 - 2 * 𝐱 - 2) / 𝐱 ^ 3

/-- **`dX' = r dx`.** -/
theorem D_veluX19 : 𝐃 veluX19 = veluR19 • 𝐃 𝐱 := by
  rw [veluX19_eq_aeval, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval,
    smul_smul, smul_smul, ← sub_smul, smul_smul, veluR19]
  congr 1
  have h0 := genericX_W19a3_ne_zero
  have hN : aeval 𝐱 (X ^ 3 + C 2 * X + 1 : ℚ[X]) = 𝐱 ^ 3 + 2 * 𝐱 + 1 := by simp [map_ofNat]
  have hN' : aeval 𝐱 (derivative (X ^ 3 + C 2 * X + 1 : ℚ[X])) = 3 * 𝐱 ^ 2 + 2 := by
    simp only [derivative_mul, derivative_X_pow, derivative_X, derivative_one, derivative_ofNat,
      map_add, map_mul, map_pow, map_natCast, map_ofNat, aeval_X, map_zero, map_one]
    ring
  have hQ : aeval 𝐱 (X ^ 2 : ℚ[X]) = 𝐱 ^ 2 := by simp
  have hQ' : aeval 𝐱 (derivative (X ^ 2 : ℚ[X])) = 2 * 𝐱 := by
    simp only [derivative_X_pow, map_mul, map_pow, map_natCast, aeval_X]
    ring
  rw [hN, hN', hQ, hQ']
  field_simp
  ring

theorem veluR19_ne_zero : veluR19 ≠ 0 := by
  have h0 := genericX_W19a3_ne_zero
  have hA : 𝐱 ^ 3 - 2 * 𝐱 - 2 ≠ 0 := by
    have h := aeval_genericX_W19a3_ne_zero (P := X ^ 3 - C 2 * X - C 2) (fun h ↦ by
      have := congrArg (Polynomial.eval 0) h
      simp at this)
    simpa [map_ofNat] using h
  rw [veluR19]
  exact div_ne_zero hA (pow_ne_zero _ h0)

/-- **`2Y' + 1 = (2y + 1) · r`**, an identity of rational functions. -/
theorem two_mul_veluY19_add_one : 2 * veluY19 + 1 = (2 * 𝐲 + 1) * veluR19 := by
  have h0 := genericX_W19a3_ne_zero
  rw [veluY19, velNY19, veluR19]
  field_simp
  ring

/-- **Vélu's isogeny `19a3 → 19a3/Φ19` preserves the invariant differential.** -/
theorem pullbackDifferential_veluIsogeny_W19a3 :
    (veluIsogeny W19a3 Φ19).pullbackDifferential
        (invariantDifferential (veluCurve W19a3 Φ19).toAffine) = invariantDifferential W19a3 := by
  have ha₁ : (veluCurve W19a3 Φ19).a₁ = 0 := by rw [veluCurve_Φ19]; simp
  have ha₃ : (veluCurve W19a3 Φ19).a₃ = 1 := by rw [veluCurve_Φ19]; simp
  rw [invariantDifferential_def, invariantDifferential_def, Isogeny.pullbackDifferential_smul,
    Isogeny.pullbackDifferential_D, map_inv₀, invariantDifferentialDenom_def,
    invariantDifferentialDenom_def]
  simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, fieldPullback_veluIsogeny_genericX,
    fieldPullback_veluIsogeny_genericY, veluX_Φ19, veluY_Φ19]
  rw [ha₁, ha₃, D_veluX19, smul_smul]
  have hWa₁ : (W19a3.a₁ : ℚ) = 0 := by simp
  have hWa₃ : (W19a3.a₃ : ℚ) = 1 := by simp
  rw [hWa₁, hWa₃]
  congr 1
  simp only [map_zero, map_one, zero_mul, add_zero]
  rw [two_mul_veluY19_add_one, mul_inv, mul_assoc, inv_mul_cancel₀ veluR19_ne_zero, mul_one]

/-- **`φ^* ω₁ = ω₃`** for Vélu's 3-isogeny `isogeny19 : 19a3 → 19a1`. -/
theorem pullbackDifferential_isogeny19 :
    isogeny19.pullbackDifferential (invariantDifferential W19a1) = invariantDifferential W19a3 := by
  rw [isogeny19, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  simp only [map_smul, pullbackDifferential_veluIsogeny_W19a3]
  rw [show ((1 : VariableChange ℚ).u : ℚ) = 1 from rfl, one_smul]

theorem pullbackDifferential_isogeny19_eq_one_smul :
    isogeny19.pullbackDifferential
        (Affine.invariantDifferential (Level19.curve19a1.baseChange ℚ).toAffine) =
      (1 : ℚ) • Affine.invariantDifferential (curve19a3.baseChange ℚ).toAffine := by
  rw [one_smul]
  exact pullbackDifferential_isogeny19

end Differential

/-! ### 2. The places `3` and `19` of `ℚ` -/

section Places

/-- The prime 3. -/
abbrev primeThree : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- The prime 19. -/
abbrev primeNineteen : Nat.Primes := ⟨19, by norm_num⟩

/-- **The place 3 of `ℚ`.** -/
noncomputable abbrev placeThree : HeightOneSpectrum (𝓞 ℚ) := place primeThree

/-- **The place 19 of `ℚ`.** -/
noncomputable abbrev placeNineteen : HeightOneSpectrum (𝓞 ℚ) := place primeNineteen

theorem placeThree_ne_placeNineteen : placeThree ≠ placeNineteen := fun h ↦ by
  have := congrArg Rat.HeightOneSpectrum.natGenerator h
  rw [natGenerator_place, natGenerator_place] at this
  exact absurd this (by norm_num)

theorem irreducible_three_placeThree : Irreducible (3 : 𝒪[placeThree.adicCompletion ℚ]) := by
  have h := irreducible_natCast_place primeThree
  rwa [show ((primeThree : ℕ) : 𝒪[placeThree.adicCompletion ℚ]) = 3 by norm_cast] at h

theorem irreducible_natCast_three :
    Irreducible ((3 : ℕ) : 𝒪[placeThree.adicCompletion ℚ]) := by
  have h := irreducible_three_placeThree
  rwa [← Nat.cast_ofNat] at h

theorem irreducible_nineteen_placeNineteen :
    Irreducible (19 : 𝒪[placeNineteen.adicCompletion ℚ]) := by
  have h := irreducible_natCast_place primeNineteen
  rwa [show ((primeNineteen : ℕ) : 𝒪[placeNineteen.adicCompletion ℚ]) = 19 by norm_cast] at h

theorem valued_nineteen_placeNineteen :
    Valued.v (19 : placeNineteen.adicCompletion ℚ) = WithZero.exp (-1) := by
  have h := valued_natCast_place primeNineteen
  rwa [show ((primeNineteen : ℕ) : placeNineteen.adicCompletion ℚ) = 19 by norm_cast] at h

theorem three_mem_placeThree_iff {n : ℕ} : (n : 𝓞 ℚ) ∈ placeThree.asIdeal ↔ 3 ∣ n :=
  natCast_mem_place_iff primeThree

theorem nineteen_mem_placeNineteen_iff {n : ℕ} : (n : 𝓞 ℚ) ∈ placeNineteen.asIdeal ↔ 19 ∣ n :=
  natCast_mem_place_iff primeNineteen

/-- `Valued.v 3 = 1` at the place 19. -/
theorem valued_three_placeNineteen : Valued.v (3 : placeNineteen.adicCompletion ℚ) = 1 := by
  have h := Rat.HeightOneSpectrum.valuation_natGenerator_of_ne (v := placeThree) (w := placeNineteen)
    placeThree_ne_placeNineteen.symm
  rw [natGenerator_place] at h
  have h3 := valued_natCast placeNineteen 3
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h3
  rw [h3]
  exact h

end Places

/-! ### 3. Tamagawa numbers, minimality, and local Kummer ratios -/

section TamagawaAndKummer

attribute [-instance] DivisionRing.toRatAlgebra

/-- **`c₃(19a1) = 1`**: good reduction at 3 (`3 ∤ −19³`). -/
theorem tamagawaNumberAt_E19Q_placeThree :
    (Level19.curve19a1.baseChange ℚ).tamagawaNumberAt placeThree = 1 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex placeThree Nat.prime_three irreducible_natCast_three
    Level19.curve19a1 1 (s := .I 0)
    (by rw [one_smul, isTateTerminal_I_zero, Level19.Δ_curve19a1]; norm_num)]
  exact tateLocalIndex_I_zero

/-- **`c₃(19a3) = 1`**: good reduction at 3 (`3 ∤ −19`). -/
theorem tamagawaNumberAt_E19a3_placeThree :
    (curve19a3.baseChange ℚ).tamagawaNumberAt placeThree = 1 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex placeThree Nat.prime_three irreducible_natCast_three
    curve19a3 1 (s := .I 0)
    (by rw [one_smul, isTateTerminal_I_zero, Δ_curve19a3]; norm_num)]
  exact tateLocalIndex_I_zero

instance isMinimal_E19Q_placeNineteen :
    IsMinimal (Localization.AtPrime placeNineteen.asIdeal) (Level19.curve19a1.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeNineteen Level19.curve19a1 (by
    rw [Level19.Δ_curve19a1]; change ¬ (19 : ℤ) ^ 12 ∣ -6859; norm_num)

instance isMinimal_E19a3_placeNineteen :
    IsMinimal (Localization.AtPrime placeNineteen.asIdeal) (curve19a3.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeNineteen curve19a3 (by
    rw [Δ_curve19a3]; change ¬ (19 : ℤ) ^ 12 ∣ -19; norm_num)

instance isMinimal_E19Q_placeThree :
    IsMinimal (Localization.AtPrime placeThree.asIdeal) (Level19.curve19a1.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeThree Level19.curve19a1 (by
    rw [Level19.Δ_curve19a1]; change ¬ (3 : ℤ) ^ 12 ∣ -6859; norm_num)

instance isMinimal_E19a3_placeThree :
    IsMinimal (Localization.AtPrime placeThree.asIdeal) (curve19a3.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeThree curve19a3 (by
    rw [Δ_curve19a3]; change ¬ (3 : ℤ) ^ 12 ∣ -19; norm_num)

theorem degree_isogeny19_ne_zero : (isogeny19.degree : 𝓞 ℚ) ≠ 0 := by
  rw [degree_isogeny19]
  intro h
  have := congrArg Rat.ringOfIntegersEquiv h
  rw [map_natCast, map_zero] at this
  norm_num at this

/-- **The local Kummer ratio of `φ` at 19 is 3**: `|1|⁻¹ · c₁₉(19a1) / c₁₉(19a3) = 3 / 1`. -/
theorem finiteKummerRatio_isogeny19_placeNineteen :
    isogeny19.finiteKummerRatio placeNineteen = 3 := by
  rw [Isogeny.finiteKummerRatio_eq_of_isMinimal isogeny19 pullbackDifferential_isogeny19_eq_one_smul
    placeNineteen (two_ne_zero_adicCompletion _) degree_isogeny19_ne_zero,
    tamagawaNumberAt_19_E19Q, tamagawaNumberAt_19_curve19a3]
  simp

/-- **The local Kummer ratio of `φ` at 3 is 1**: `|1|⁻¹ · c₃(19a1) / c₃(19a3) = 1`. -/
theorem finiteKummerRatio_isogeny19_placeThree :
    isogeny19.finiteKummerRatio placeThree = 1 := by
  rw [Isogeny.finiteKummerRatio_eq_of_isMinimal isogeny19 pullbackDifferential_isogeny19_eq_one_smul
    placeThree (two_ne_zero_adicCompletion _) degree_isogeny19_ne_zero,
    tamagawaNumberAt_E19Q_placeThree, tamagawaNumberAt_E19a3_placeThree]
  simp

/-! ### 4. Base change, good reduction, and local conditions -/

section BaseChange

variable (L : Type*) [Field L] [Algebra ℚ L]

theorem degree_baseChange_isogeny19 : (isogeny19.baseChange L).degree = 3 :=
  (Isogeny.degree_map isogeny19 _).trans degree_isogeny19

theorem degree_baseChange_dual_isogeny19 : (isogeny19.dual.baseChange L).degree = 3 :=
  (Isogeny.degree_map isogeny19.dual _).trans ((Isogeny.degree_dual isogeny19).trans degree_isogeny19)

theorem dual_baseChange_isogeny19 : isogeny19.dual.baseChange L = (isogeny19.baseChange L).dual :=
  Isogeny.dual_map _ _

theorem degree_baseChange_isogeny19_ne_zero : ((isogeny19.baseChange L).degree : L) ≠ 0 := by
  have := charZero_of_algebraRat L
  rw [degree_baseChange_isogeny19]
  norm_num

theorem degree_baseChange_dual_isogeny19_ne_zero :
    ((isogeny19.dual.baseChange L).degree : L) ≠ 0 := by
  have := charZero_of_algebraRat L
  rw [degree_baseChange_dual_isogeny19]
  norm_num

variable [DecidableEq L]

theorem natCard_ker_isogeny19_le :
    Nat.card (Hom.ofIsogeny (isogeny19.baseChange L)).pointMapHom.ker ≤ 3 :=
  (degree_baseChange_isogeny19 L) ▸
    natCard_ker_le_degree _ (degree_baseChange_isogeny19_ne_zero L)

theorem natCard_ker_dual_isogeny19_le :
    Nat.card (Hom.ofIsogeny (isogeny19.dual.baseChange L)).pointMapHom.ker ≤ 3 :=
  (degree_baseChange_dual_isogeny19 L) ▸
    natCard_ker_le_degree _ (degree_baseChange_dual_isogeny19_ne_zero L)

end BaseChange

/-- **19a1 has good reduction at every `v ≠ 19`**: `Δ = −19³`. -/
theorem isElliptic_integralModel_E19Q {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ≠ placeNineteen) :
    letI := isIntegral_adicCompletion Level19.curve19a1 v
    (integralModel 𝒪[v.adicCompletion ℚ]
      ((Level19.curve19a1.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic :=
  isElliptic_integralModel_of_notMem Level19.curve19a1 v (19 ^ 3)
    (by rw [Level19.Δ_curve19a1]; norm_num)
    (fun h ↦ natCast_notMem_of_ne_place primeNineteen hv
      (v.isPrime.mem_of_pow_mem 3 (by exact_mod_cast h)))

/-- **19a3 has good reduction at every `v ≠ 19`**: `Δ = −19`. -/
theorem isElliptic_integralModel_E19a3 {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ≠ placeNineteen) :
    letI := isIntegral_adicCompletion curve19a3 v
    (integralModel 𝒪[v.adicCompletion ℚ]
      ((curve19a3.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic :=
  isElliptic_integralModel_of_notMem curve19a3 v 19
    (by rw [Δ_curve19a3]; norm_num)
    (natCast_notMem_of_ne_place primeNineteen hv)

/-- At `v ≠ 3`, `deg φ = 3` is a unit in the residue field of `ℚ_v`. -/
theorem degree_baseChange_isogeny19_ne_zero_residueField {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ≠ placeThree) :
    ((isogeny19.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
  rw [degree_baseChange_isogeny19, Ne, ringChar.spec, v.ringChar_residueField_adicCompletion_dvd_iff]
  exact natCast_notMem_of_ne_place primeThree hv

/-- At `v ≠ 3`, `deg φ̂ = 3` is a unit in the residue field of `ℚ_v`. -/
theorem degree_baseChange_dual_isogeny19_ne_zero_residueField {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ≠ placeThree) :
    ((isogeny19.dual.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
  rw [degree_baseChange_dual_isogeny19, Ne, ringChar.spec,
    v.ringChar_residueField_adicCompletion_dvd_iff]
  exact natCast_notMem_of_ne_place primeThree hv

section LocalConditions

variable (v : HeightOneSpectrum (𝓞 ℚ)) [DecidableEq (v.adicCompletion ℚ)]

/-- **`[E₁(ℚ_v) : φE₃(ℚ_v)] = r · #E₃(ℚ_v)[φ]`** where `r` is the local Kummer ratio. -/
theorem index_range_isogeny19_eq {r : ℕ} (hr : isogeny19.finiteKummerRatio v = r) :
    (Hom.ofIsogeny (isogeny19.baseChange (v.adicCompletion ℚ))).pointMapHom.range.index =
      r * Nat.card (Hom.ofIsogeny (isogeny19.baseChange (v.adicCompletion ℚ))).pointMapHom.ker := by
  have h := Isogeny.kummerRatio_mul_card_ker (isogeny19.map (algebraMap ℚ (v.adicCompletion ℚ)))
  rw [← Isogeny.finiteKummerRatio_def isogeny19 v, hr] at h
  exact_mod_cast h.symm

/-- **`#H¹_φ(ℚ_v) = [E₁(ℚ_v) : φE₃(ℚ_v)]`.** -/
theorem natCard_localKummerCondition_isogeny19 :
    Nat.card (isogeny19.baseChange (v.adicCompletion ℚ)).localKummerCondition =
      (Hom.ofIsogeny (isogeny19.baseChange (v.adicCompletion ℚ))).pointMapHom.range.index := by
  have := ((isogeny19.baseChange (v.adicCompletion ℚ)).isSeparable_dual_and_self_iff.2
    (degree_baseChange_isogeny19_ne_zero _)).2
  rw [← Isogeny.range_kummerMap, natCard_range_kummerMap]

/-- **`#H¹_φ̂(ℚ_v) = [E₃(ℚ_v) : φ̂E₁(ℚ_v)]`.** -/
theorem natCard_localKummerCondition_dual_isogeny19 :
    Nat.card (isogeny19.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition =
      (Hom.ofIsogeny (isogeny19.dual.baseChange (v.adicCompletion ℚ))).pointMapHom.range.index := by
  have := ((isogeny19.dual.baseChange (v.adicCompletion ℚ)).isSeparable_dual_and_self_iff.2
    (degree_baseChange_dual_isogeny19_ne_zero _)).2
  rw [← Isogeny.range_kummerMap, natCard_range_kummerMap]

/-- **`[H¹(ℚ_v, E₁[φ̂]) : H¹_φ̂(ℚ_v)] = #H¹_φ(ℚ_v)`**, by local Tate duality. -/
theorem index_localKummerCondition_dual_isogeny19 :
    (isogeny19.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition.index =
      Nat.card (isogeny19.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
  have h := natCard_localKummerCondition_mul_dual_eq_natCard_H1
    (Rat.HeightOneSpectrum.natGenerator v) (isogeny19.dual.baseChange (v.adicCompletion ℚ))
  have hdd : (isogeny19.dual.baseChange (v.adicCompletion ℚ)).dual =
      isogeny19.baseChange (v.adicCompletion ℚ) := by
    rw [dual_baseChange_isogeny19, Isogeny.dual_dual]
  rw [hdd] at h
  have h2 := (isogeny19.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition.card_mul_index
  have hpos :
      0 < Nat.card (isogeny19.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
    rw [natCard_localKummerCondition_dual_isogeny19]
    have := (Hom.ofIsogeny (isogeny19.dual.baseChange (v.adicCompletion ℚ))
      ).finiteIndex_range_pointMapHom_of_degree_ne_zero v (by
        rw [Hom.degree_ofIsogeny, degree_baseChange_dual_isogeny19]
        exact degree_isogeny19 ▸ degree_isogeny19_ne_zero)
    exact Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  rw [← h] at h2
  exact Nat.eq_of_mul_eq_mul_left hpos h2

end LocalConditions

section Nineteen

variable [DecidableEq (placeNineteen.adicCompletion ℚ)]

theorem index_range_isogeny19_placeNineteen :
    (Hom.ofIsogeny (isogeny19.baseChange (placeNineteen.adicCompletion ℚ))).pointMapHom.range.index
      = 3 * Nat.card
        (Hom.ofIsogeny (isogeny19.baseChange (placeNineteen.adicCompletion ℚ))).pointMapHom.ker :=
  index_range_isogeny19_eq placeNineteen
    (by rw [finiteKummerRatio_isogeny19_placeNineteen]; norm_num)

/-- **`[E₃(ℚ₁₉) : φ̂E₁(ℚ₁₉)] = 1`**, from the local product formula at a place prime to 3. -/
theorem index_range_dual_isogeny19_placeNineteen :
    (Hom.ofIsogeny
      (isogeny19.dual.baseChange (placeNineteen.adicCompletion ℚ))).pointMapHom.range.index = 1 := by
  have hdual : Hom.ofIsogeny (isogeny19.dual.baseChange (placeNineteen.adicCompletion ℚ)) =
      (Hom.ofIsogeny (isogeny19.baseChange (placeNineteen.adicCompletion ℚ))).dual := by
    rw [Hom.dual_ofIsogeny, dual_baseChange_isogeny19]
  have hdeg :
      ((Hom.ofIsogeny (isogeny19.baseChange (placeNineteen.adicCompletion ℚ))).degree : 𝓞 ℚ) ∉
        placeNineteen.asIdeal := by
    rw [Hom.degree_ofIsogeny, degree_baseChange_isogeny19, nineteen_mem_placeNineteen_iff]
    norm_num
  have h := Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual placeNineteen hdeg
  rw [← hdual, index_range_isogeny19_placeNineteen] at h
  have hk := natCard_ker_pos _ (degree_baseChange_isogeny19_ne_zero (placeNineteen.adicCompletion ℚ))
  have hk' := natCard_ker_pos _
    (degree_baseChange_dual_isogeny19_ne_zero (placeNineteen.adicCompletion ℚ))
  have hle := natCard_ker_dual_isogeny19_le (placeNineteen.adicCompletion ℚ)
  generalize (Hom.ofIsogeny
    (isogeny19.dual.baseChange (placeNineteen.adicCompletion ℚ))).pointMapHom.range.index = x at h ⊢
  generalize Nat.card (Hom.ofIsogeny
    (isogeny19.baseChange (placeNineteen.adicCompletion ℚ))).pointMapHom.ker = k at h hk
  generalize Nat.card (Hom.ofIsogeny
    (isogeny19.dual.baseChange (placeNineteen.adicCompletion ℚ))).pointMapHom.ker = k' at h hk' hle
  have h3 : k * (3 * x) = k * k' := by rw [← h]; ring
  have h3' : 3 * x = k' := Nat.eq_of_mul_eq_mul_left hk h3
  omega

/-- **`H¹_φ̂(ℚ₁₉) = 0`**: the local condition of `φ̂` at 19 is trivial. -/
theorem natCard_localKummerCondition_dual_isogeny19_placeNineteen :
    Nat.card (isogeny19.dual.baseChange (placeNineteen.adicCompletion ℚ)).localKummerCondition =
      1 := by
  rw [natCard_localKummerCondition_dual_isogeny19, index_range_dual_isogeny19_placeNineteen]

theorem localKummerCondition_dual_isogeny19_placeNineteen_eq_bot :
    (isogeny19.dual.baseChange (placeNineteen.adicCompletion ℚ)).localKummerCondition = ⊥ :=
  AddSubgroup.eq_bot_of_card_eq _ natCard_localKummerCondition_dual_isogeny19_placeNineteen

/-- **`[H¹(ℚ₁₉, E₁[φ̂]) : H¹_φ̂(ℚ₁₉)] ≤ 9`.** -/
theorem index_localKummerCondition_dual_isogeny19_placeNineteen_le :
    (isogeny19.dual.baseChange (placeNineteen.adicCompletion ℚ)).localKummerCondition.index ≤
      9 := by
  rw [index_localKummerCondition_dual_isogeny19, natCard_localKummerCondition_isogeny19,
    index_range_isogeny19_placeNineteen]
  have := natCard_ker_isogeny19_le (placeNineteen.adicCompletion ℚ)
  omega

end Nineteen

section Three

variable [DecidableEq (placeThree.adicCompletion ℚ)]

theorem index_range_isogeny19_placeThree :
    (Hom.ofIsogeny (isogeny19.baseChange (placeThree.adicCompletion ℚ))).pointMapHom.range.index =
      Nat.card
        (Hom.ofIsogeny (isogeny19.baseChange (placeThree.adicCompletion ℚ))).pointMapHom.ker := by
  rw [index_range_isogeny19_eq placeThree (r := 1)
    (by rw [finiteKummerRatio_isogeny19_placeThree]; norm_num), one_mul]

/-- **`[H¹(ℚ₃, E₁[φ̂]) : H¹_φ̂(ℚ₃)] ≤ 3`.** -/
theorem index_localKummerCondition_dual_isogeny19_placeThree_le :
    (isogeny19.dual.baseChange (placeThree.adicCompletion ℚ)).localKummerCondition.index ≤ 3 := by
  rw [index_localKummerCondition_dual_isogeny19, natCard_localKummerCondition_isogeny19,
    index_range_isogeny19_placeThree]
  exact natCard_ker_isogeny19_le _

end Three

end TamagawaAndKummer

end TauTrack.GenusOneBSD.ShaThree19
