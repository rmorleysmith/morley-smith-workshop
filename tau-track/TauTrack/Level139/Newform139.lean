/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.Theta139
import TauTrack.BSDLadder.PrimeLevelNewform
import TauTrack.Siegel.EvenQuatGramCusp

/-!
# The rational newform `f_139` of level 139 and weight 2

Constructs `cusp139` as a `ℤ`-linear combination of `halfDiffCusp`s, promotes it to a
TauCeti `Newform 139 2` via `TableEigen 139` (`S = 24`, `M = 529`), and proves
`frickeSign = -1` (`a_139 = 1`, `f_139 ∣₂ W_139 = -f_139`).
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.Level139

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.PrimeLevel
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

private theorem qExp_cusp_add (f g : CuspForm ((Gamma0 139).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(f + g)) = qExpansion 1 (⇑f) + qExpansion 1 (⇑g) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 139)
  have hg := ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_Gamma0_map 139)
  exact UpperHalfPlane.qExpansion_add hf hg

private theorem qExp_cusp_smul (c : ℂ) (f : CuspForm ((Gamma0 139).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(c • f)) = c • qExpansion 1 (⇑f) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 139)
  exact UpperHalfPlane.qExpansion_smul hf c

/-- **`f_139`** as a weight-2 cusp form on `Γ₀(139)`. -/
def cusp139 : CuspForm ((Gamma0 139).map (mapGL ℝ)) 2 :=
  ((((g139_0.halfDiffCusp g139_5 prime_139) + ((-1) : ℂ) • g139_1.halfDiffCusp g139_5 prime_139) + g139_2.halfDiffCusp g139_5 prime_139) + ((-1) : ℂ) • g139_3.halfDiffCusp g139_5 prime_139) + ((-1) : ℂ) • g139_4.halfDiffCusp g139_5 prime_139

theorem qExpansion_cusp139_coeff (m : ℕ) :
    (qExpansion 1 cusp139).coeff m =
      ((g139_0.lattice.representationNumber (2 * m) : ℂ) - (g139_1.lattice.representationNumber (2 * m) : ℂ) + (g139_2.lattice.representationNumber (2 * m) : ℂ) - (g139_3.lattice.representationNumber (2 * m) : ℂ) - (g139_4.lattice.representationNumber (2 * m) : ℂ) + (g139_5.lattice.representationNumber (2 * m) : ℂ)) / 2 := by
  rw [cusp139]
  simp only [qExp_cusp_add, qExp_cusp_smul, map_add, map_smul, smul_eq_mul,
    EvenQuatGram.qExpansion_halfDiffCusp_coeff]
  ring

/-- **The coefficients `a₀, …, a_529` of `f_139`.** -/
theorem qExpansion_cusp139_coeff_eq (m : ℕ) (hm : m ≤ 529) :
    (qExpansion 1 cusp139).coeff m = (an139.getD m 0 : ℤ) := by
  have h0 := agree139_0 m hm
  have h1 := agree139_1 m hm
  have h2 := agree139_2 m hm
  have h3 := agree139_3 m hm
  have h4 := agree139_4 m hm
  have h5 := agree139_5 m hm
  rw [coeff_thetaZ, zN] at h0 h1 h2 h3 h4 h5
  have hs := sh139_comb m hm
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp139_coeff]
  linear_combination hc / 2

/-- **`TableEigen 139` for `f_139`**: `S = 24`, `M = 529 = (24 − 1)²`. -/
def table139 : TableEigen 139 where
  f := cusp139
  a := fun m ↦ an139.getD m 0
  S := 24
  M := 529
  prime := prime_139
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff m hm := qExpansion_cusp139_coeff_eq m (by omega)
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide +kernel)

/-- **`f_139` as a TauCeti `Newform 139 2` of trivial nebentypus.** -/
def newform139 : Newform 139 2 := table139.newform

theorem coe_newform139 : ⇑newform139.toCuspForm = ⇑cusp139 := table139.coe_newform

theorem newform139_χ : newform139.χ = 1 := table139.newform_χ

theorem qExpansion_newform139_coeff_eq (m : ℕ) (hm : m ≤ 529) :
    (qExpansion 1 newform139.toCuspForm).coeff m = (an139.getD m 0 : ℤ) := by
  rw [coe_newform139]
  exact qExpansion_cusp139_coeff_eq m hm

theorem coeff_cusp139_level : (qExpansion 1 cusp139).coeff 139 = 1 := by
  rw [qExpansion_cusp139_coeff_eq 139 (by norm_num)]
  norm_cast

/-- **The Fricke sign of `newform139` is `−1`**: `a_139 = −ε_139 = 1`. -/
theorem frickeSign_newform139 : newform139.frickeSign newform139_χ = -1 := by
  have hpsq : ¬ 139 ^ 2 ∣ 139 := by norm_num
  have h := newform139.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform139_χ
    prime_139 dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform139.atkinLehnerSign_self newform139_χ, coe_newform139,
    coeff_cusp139_level] at h
  linear_combination h

/-- **Fricke action on `cusp139`**: `f_139 ∣₂ W_139 = −f_139`. -/
theorem slash_fricke_cusp139 :
    (⇑cusp139 ∣[(2 : ℤ)] frickeGL ℝ 139) = -⇑cusp139 := by
  have h := coe_normalizedFrickeOperatorCusp (N := 139) 2 newform139.toCuspForm
  rw [newform139.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform139_χ,
    frickeSign_newform139, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h
  rw [← coe_newform139, ← h]
  ext τ
  simp

end TauTrack.Level139
