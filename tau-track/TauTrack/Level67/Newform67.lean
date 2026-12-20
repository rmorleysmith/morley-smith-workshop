/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level67.Theta67
public import TauTrack.BSDLadder.PrimeLevelNewform
public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# The rational newform `f₆₇` of level 67 and weight 2

Constructs the cusp form
  `f₆₇ = (1/2) · ((θ₃ − θ₁)/2 + (θ₅ − θ₁)/2) = (−2θ₁ + θ₃ + θ₅)/4`
  `= q + 2q² − 2q³ + 2q⁴ + 2q⁵ − 4q⁶ − 2q⁷ + ⋯`
on `Γ₀(67)` from the three quaternion lattices `g67_1, g67_3, g67_5`,
promotes it to a TauCeti `Newform 67 2` via `PrimeLevel.TableEigen 67` (`S = 12`, `M = 121`,
Sturm bound `⌊2·68/12⌋ = 11`), and proves its Fricke sign is `−1` (`a₆₇ = 1`, `f₆₇ ∣₂ W₆₇ = −f₆₇`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.Level67

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.PrimeLevel
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

/-- **`f₆₇ = (1/2) · ((θ₃ − θ₁)/2 + (θ₅ − θ₁)/2)`** as a weight-2 cusp form on `Γ₀(67)`. -/
def cusp67 : CuspForm ((Gamma0 67).map (mapGL ℝ)) 2 :=
  (1 / 2 : ℂ) • (g67_3.halfDiffCusp g67_1 prime_67 + g67_5.halfDiffCusp g67_1 prime_67)

theorem qExpansion_cusp67_coeff (m : ℕ) :
    (qExpansion 1 cusp67).coeff m =
      (-(2 * (g67_1.lattice.representationNumber (2 * m) : ℂ)) +
        (g67_3.lattice.representationNumber (2 * m) : ℂ) +
        (g67_5.lattice.representationNumber (2 * m) : ℂ)) / 4 := by
  have h3 := g67_3.qExpansion_halfDiffCusp_coeff g67_1 prime_67 m
  have h5 := g67_5.qExpansion_halfDiffCusp_coeff g67_1 prime_67 m
  have ha3 := ModularFormClass.analyticAt_cuspFunction_zero (g67_3.halfDiffCusp g67_1 prime_67)
    one_pos (one_mem_strictPeriods_Gamma0_map 67)
  have ha5 := ModularFormClass.analyticAt_cuspFunction_zero (g67_5.halfDiffCusp g67_1 prime_67)
    one_pos (one_mem_strictPeriods_Gamma0_map 67)
  have ha35 := ModularFormClass.analyticAt_cuspFunction_zero
    (g67_3.halfDiffCusp g67_1 prime_67 + g67_5.halfDiffCusp g67_1 prime_67)
    one_pos (one_mem_strictPeriods_Gamma0_map 67)
  have hadd : qExpansion 1 cusp67 =
      (1 / 2 : ℂ) • (qExpansion 1 (g67_3.halfDiffCusp g67_1 prime_67) +
        qExpansion 1 (g67_5.halfDiffCusp g67_1 prime_67)) := by
    change qExpansion 1 ((1 / 2 : ℂ) • ⇑(g67_3.halfDiffCusp g67_1 prime_67 +
      g67_5.halfDiffCusp g67_1 prime_67)) = _
    rw [UpperHalfPlane.qExpansion_smul ha35 (1 / 2 : ℂ)]
    congr 1
    change qExpansion 1 (⇑(g67_3.halfDiffCusp g67_1 prime_67) +
      ⇑(g67_5.halfDiffCusp g67_1 prime_67)) = _
    exact UpperHalfPlane.qExpansion_add ha3 ha5
  rw [hadd, map_smul, map_add, smul_eq_mul, h3, h5]
  ring

/-- **The coefficients `a₀, …, a₃₂₈` of `f₆₇`.** -/
theorem qExpansion_cusp67_coeff_eq (m : ℕ) (hm : m ≤ 328) :
    (qExpansion 1 cusp67).coeff m = (an67.getD m 0 : ℤ) := by
  have h1 := agree67_1 m hm
  have h3 := agree67_3 m hm
  have h5 := agree67_5 m hm
  rw [coeff_thetaZ, zN] at h1 h3 h5
  have hs := sh67_comb m hm
  rw [← h1, ← h3, ← h5] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp67_coeff]
  linear_combination hc / 4

/-- **`TableEigen 67` for `f₆₇`**: Sturm bound `⌊2·68/12⌋ = 11 < 12`, `M = 121 = (12 − 1)²`. -/
def table67 : TableEigen 67 where
  f := cusp67
  a := fun m ↦ an67.getD m 0
  S := 12
  M := 121
  prime := prime_67
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff m hm := qExpansion_cusp67_coeff_eq m (by omega)
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide)

/-- **`f₆₇` as a TauCeti `Newform 67 2` of trivial nebentypus.** -/
def newform67 : Newform 67 2 := table67.newform

theorem coe_newform67 : ⇑newform67.toCuspForm = ⇑cusp67 := table67.coe_newform

theorem newform67_χ : newform67.χ = 1 := table67.newform_χ

theorem qExpansion_newform67_coeff_eq (m : ℕ) (hm : m ≤ 328) :
    (qExpansion 1 newform67.toCuspForm).coeff m = (an67.getD m 0 : ℤ) := by
  rw [coe_newform67]
  exact qExpansion_cusp67_coeff_eq m hm

theorem coeff_cusp67_level : (qExpansion 1 cusp67).coeff 67 = 1 := by
  rw [qExpansion_cusp67_coeff_eq 67 (by norm_num)]
  norm_cast

/-- **The Fricke sign of `newform67` is `−1`**: `a₆₇ = −ε₆₇ = 1`. -/
theorem frickeSign_newform67 : newform67.frickeSign newform67_χ = -1 := by
  have hpsq : ¬ 67 ^ 2 ∣ 67 := by norm_num
  have h := newform67.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform67_χ
    prime_67 dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform67.atkinLehnerSign_self newform67_χ, coe_newform67,
    coeff_cusp67_level] at h
  linear_combination h

/-- **Fricke action on `cusp67`**: `f₆₇ ∣₂ W₆₇ = −f₆₇`. -/
theorem slash_fricke_cusp67 :
    (⇑cusp67 ∣[(2 : ℤ)] frickeGL ℝ 67) = -⇑cusp67 := by
  have h := coe_normalizedFrickeOperatorCusp (N := 67) 2 newform67.toCuspForm
  rw [newform67.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform67_χ,
    frickeSign_newform67, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h
  rw [← coe_newform67, ← h]
  ext τ
  simp

end TauTrack.Level67
