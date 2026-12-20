/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level109.Theta109
public import TauTrack.BSDLadder.PrimeLevelNewform
public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# The rational newform `f₁₀₉` of level 109 and weight 2

Constructs the cusp form
  `f₁₀₉ = (θ₂ − θ₅)/2 + (θ₈ − θ₅)/2 + (θ₃ − θ₅) = (θ₂ + θ₈)/2 + θ₃ − 2θ₅`
  `= q + q² − q³ − q⁴ − 3q⁵ − q⁶ − 3q⁷ + ⋯`
on `Γ₀(109)` from the four quaternion lattices `g109_2, g109_3, g109_5, g109_8`,
promotes it to a TauCeti `Newform 109 2` via `PrimeLevel.TableEigen 109` (`S = 19`, `M = 324`,
Sturm bound `⌊2·110/12⌋ = 18`), and proves its Fricke sign is `−1` (`a₁₀₉ = 1`, `f₁₀₉ ∣₂ W₁₀₉ = −f₁₀₉`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.Level109

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.PrimeLevel
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

/-- **`f₁₀₉ = (θ₂ − θ₅)/2 + (θ₈ − θ₅)/2 + (θ₃ − θ₅)`** as a weight-2 cusp form on `Γ₀(109)`. -/
def cusp109 : CuspForm ((Gamma0 109).map (mapGL ℝ)) 2 :=
  (g109_2.halfDiffCusp g109_5 prime_109 + g109_8.halfDiffCusp g109_5 prime_109) +
    (2 : ℂ) • g109_3.halfDiffCusp g109_5 prime_109

theorem qExpansion_cusp109_coeff (m : ℕ) :
    (qExpansion 1 cusp109).coeff m =
      ((g109_2.lattice.representationNumber (2 * m) : ℂ) +
        g109_8.lattice.representationNumber (2 * m)) / 2 +
      (g109_3.lattice.representationNumber (2 * m) : ℂ) -
      2 * (g109_5.lattice.representationNumber (2 * m) : ℂ) := by
  have h1 := g109_2.qExpansion_halfDiffCusp_coeff g109_5 prime_109 m
  have h2 := g109_8.qExpansion_halfDiffCusp_coeff g109_5 prime_109 m
  have h3 := g109_3.qExpansion_halfDiffCusp_coeff g109_5 prime_109 m
  have ha1 := ModularFormClass.analyticAt_cuspFunction_zero (g109_2.halfDiffCusp g109_5 prime_109)
    one_pos (one_mem_strictPeriods_Gamma0_map 109)
  have ha2 := ModularFormClass.analyticAt_cuspFunction_zero (g109_8.halfDiffCusp g109_5 prime_109)
    one_pos (one_mem_strictPeriods_Gamma0_map 109)
  have ha12 := ModularFormClass.analyticAt_cuspFunction_zero
    (g109_2.halfDiffCusp g109_5 prime_109 + g109_8.halfDiffCusp g109_5 prime_109)
    one_pos (one_mem_strictPeriods_Gamma0_map 109)
  have ha3 := ModularFormClass.analyticAt_cuspFunction_zero (g109_3.halfDiffCusp g109_5 prime_109)
    one_pos (one_mem_strictPeriods_Gamma0_map 109)
  have ha3s := ModularFormClass.analyticAt_cuspFunction_zero
    ((2 : ℂ) • g109_3.halfDiffCusp g109_5 prime_109)
    one_pos (one_mem_strictPeriods_Gamma0_map 109)
  have hadd : qExpansion 1 cusp109 =
      (qExpansion 1 (g109_2.halfDiffCusp g109_5 prime_109) +
        qExpansion 1 (g109_8.halfDiffCusp g109_5 prime_109)) +
      (2 : ℂ) • qExpansion 1 (g109_3.halfDiffCusp g109_5 prime_109) := by
    change qExpansion 1 (⇑(g109_2.halfDiffCusp g109_5 prime_109 +
        g109_8.halfDiffCusp g109_5 prime_109) +
      ⇑((2 : ℂ) • g109_3.halfDiffCusp g109_5 prime_109)) = _
    rw [UpperHalfPlane.qExpansion_add ha12 ha3s]
    congr 1
    · change qExpansion 1 (⇑(g109_2.halfDiffCusp g109_5 prime_109) +
        ⇑(g109_8.halfDiffCusp g109_5 prime_109)) = _
      exact UpperHalfPlane.qExpansion_add ha1 ha2
    · change qExpansion 1 ((2 : ℂ) • ⇑(g109_3.halfDiffCusp g109_5 prime_109)) = _
      exact UpperHalfPlane.qExpansion_smul ha3 2
  rw [hadd, map_add, map_add, map_smul, smul_eq_mul, h1, h2, h3]
  ring

/-- **The coefficients `a₀, …, a₃₄₈` of `f₁₀₉`.** -/
theorem qExpansion_cusp109_coeff_eq (m : ℕ) (hm : m ≤ 348) :
    (qExpansion 1 cusp109).coeff m = (an109.getD m 0 : ℤ) := by
  have h2 := agree109_2 m hm
  have h3 := agree109_3 m hm
  have h5 := agree109_5 m hm
  have h8 := agree109_8 m hm
  rw [coeff_thetaZ, zN] at h2 h3 h5 h8
  have hs := sh109_comb m hm
  rw [← h2, ← h3, ← h5, ← h8] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp109_coeff]
  linear_combination hc / 2

/-- **`TableEigen 109` for `f₁₀₉`**: Sturm bound `⌊2·110/12⌋ = 18 < 19`, `M = 324 = (19 − 1)²`. -/
def table109 : TableEigen 109 where
  f := cusp109
  a := fun m ↦ an109.getD m 0
  S := 19
  M := 324
  prime := prime_109
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff m hm := qExpansion_cusp109_coeff_eq m (by omega)
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide)

/-- **`f₁₀₉` as a TauCeti `Newform 109 2` of trivial nebentypus.** -/
def newform109 : Newform 109 2 := table109.newform

theorem coe_newform109 : ⇑newform109.toCuspForm = ⇑cusp109 := table109.coe_newform

theorem newform109_χ : newform109.χ = 1 := table109.newform_χ

theorem qExpansion_newform109_coeff_eq (m : ℕ) (hm : m ≤ 348) :
    (qExpansion 1 newform109.toCuspForm).coeff m = (an109.getD m 0 : ℤ) := by
  rw [coe_newform109]
  exact qExpansion_cusp109_coeff_eq m hm

theorem coeff_cusp109_level : (qExpansion 1 cusp109).coeff 109 = 1 := by
  rw [qExpansion_cusp109_coeff_eq 109 (by norm_num)]
  norm_cast

/-- **The Fricke sign of `newform109` is `−1`**: `a₁₀₉ = −ε₁₀₉ = 1`. -/
theorem frickeSign_newform109 : newform109.frickeSign newform109_χ = -1 := by
  have hpsq : ¬ 109 ^ 2 ∣ 109 := by norm_num
  have h := newform109.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform109_χ
    prime_109 dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform109.atkinLehnerSign_self newform109_χ, coe_newform109,
    coeff_cusp109_level] at h
  linear_combination h

/-- **Fricke action on `cusp109`**: `f₁₀₉ ∣₂ W₁₀₉ = −f₁₀₉`. -/
theorem slash_fricke_cusp109 :
    (⇑cusp109 ∣[(2 : ℤ)] frickeGL ℝ 109) = -⇑cusp109 := by
  have h := coe_normalizedFrickeOperatorCusp (N := 109) 2 newform109.toCuspForm
  rw [newform109.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform109_χ,
    frickeSign_newform109, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h
  rw [← coe_newform109, ← h]
  ext τ
  simp

end TauTrack.Level109
