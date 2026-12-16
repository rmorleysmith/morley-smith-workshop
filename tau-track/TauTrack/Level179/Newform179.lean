/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Theta179
import TauTrack.BSDLadder.PrimeLevelNewform
import TauTrack.Siegel.EvenQuatGramCusp

/-!
# The rational newform `f_179` of level 179 and weight 2

Constructs `cusp179` as a `ℤ`-linear combination of `halfDiffCusp`s, promotes it to a
TauCeti `Newform 179 2` via `TableEigen 179` (`S = 31`, `M = 900`), and proves
`frickeSign = -1` (`a_179 = 1`, `f_179 ∣₂ W_179 = -f_179`).
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.Level179

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.PrimeLevel
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

private theorem qExp_cusp_add (f g : CuspForm ((Gamma0 179).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(f + g)) = qExpansion 1 (⇑f) + qExpansion 1 (⇑g) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 179)
  have hg := ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_Gamma0_map 179)
  exact UpperHalfPlane.qExpansion_add hf hg

private theorem qExp_cusp_smul (c : ℂ) (f : CuspForm ((Gamma0 179).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(c • f)) = c • qExpansion 1 (⇑f) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 179)
  exact UpperHalfPlane.qExpansion_smul hf c

/-- **`f_179`** as a weight-2 cusp form on `Γ₀(179)`. -/
def cusp179 : CuspForm ((Gamma0 179).map (mapGL ℝ)) 2 :=
  (((((g179_0.halfDiffCusp g179_6 prime_179) + g179_1.halfDiffCusp g179_6 prime_179) + ((-2) : ℂ) • g179_2.halfDiffCusp g179_6 prime_179) + ((-1) : ℂ) • g179_3.halfDiffCusp g179_6 prime_179) + ((-1) : ℂ) • g179_4.halfDiffCusp g179_6 prime_179) + g179_5.halfDiffCusp g179_6 prime_179

theorem qExpansion_cusp179_coeff (m : ℕ) :
    (qExpansion 1 cusp179).coeff m =
      ((g179_0.lattice.representationNumber (2 * m) : ℂ) + (g179_1.lattice.representationNumber (2 * m) : ℂ) - 2 * (g179_2.lattice.representationNumber (2 * m) : ℂ) - (g179_3.lattice.representationNumber (2 * m) : ℂ) - (g179_4.lattice.representationNumber (2 * m) : ℂ) + (g179_5.lattice.representationNumber (2 * m) : ℂ) + (g179_6.lattice.representationNumber (2 * m) : ℂ)) / 2 := by
  rw [cusp179]
  simp only [qExp_cusp_add, qExp_cusp_smul, map_add, map_smul, smul_eq_mul,
    EvenQuatGram.qExpansion_halfDiffCusp_coeff]
  ring

/-- **The coefficients `a₀, …, a_900` of `f_179`.** -/
theorem qExpansion_cusp179_coeff_eq (m : ℕ) (hm : m ≤ 900) :
    (qExpansion 1 cusp179).coeff m = (an179.getD m 0 : ℤ) := by
  have h0 := agree179_0 m hm
  have h1 := agree179_1 m hm
  have h2 := agree179_2 m hm
  have h3 := agree179_3 m hm
  have h4 := agree179_4 m hm
  have h5 := agree179_5 m hm
  have h6 := agree179_6 m hm
  rw [coeff_thetaZ, zN] at h0 h1 h2 h3 h4 h5 h6
  have hs := sh179_comb m hm
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp179_coeff]
  linear_combination hc / 2

/-- **`TableEigen 179` for `f_179`**: `S = 31`, `M = 900 = (31 − 1)²`. -/
def table179 : TableEigen 179 where
  f := cusp179
  a := fun m ↦ an179.getD m 0
  S := 31
  M := 900
  prime := prime_179
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff m hm := qExpansion_cusp179_coeff_eq m (by omega)
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide +kernel)

/-- **`f_179` as a TauCeti `Newform 179 2` of trivial nebentypus.** -/
def newform179 : Newform 179 2 := table179.newform

theorem coe_newform179 : ⇑newform179.toCuspForm = ⇑cusp179 := table179.coe_newform

theorem newform179_χ : newform179.χ = 1 := table179.newform_χ

theorem qExpansion_newform179_coeff_eq (m : ℕ) (hm : m ≤ 900) :
    (qExpansion 1 newform179.toCuspForm).coeff m = (an179.getD m 0 : ℤ) := by
  rw [coe_newform179]
  exact qExpansion_cusp179_coeff_eq m hm

theorem coeff_cusp179_level : (qExpansion 1 cusp179).coeff 179 = 1 := by
  rw [qExpansion_cusp179_coeff_eq 179 (by norm_num)]
  norm_cast

/-- **The Fricke sign of `newform179` is `−1`**: `a_179 = −ε_179 = 1`. -/
theorem frickeSign_newform179 : newform179.frickeSign newform179_χ = -1 := by
  have hpsq : ¬ 179 ^ 2 ∣ 179 := by norm_num
  have h := newform179.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform179_χ
    prime_179 dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform179.atkinLehnerSign_self newform179_χ, coe_newform179,
    coeff_cusp179_level] at h
  linear_combination h

/-- **Fricke action on `cusp179`**: `f_179 ∣₂ W_179 = −f_179`. -/
theorem slash_fricke_cusp179 :
    (⇑cusp179 ∣[(2 : ℤ)] frickeGL ℝ 179) = -⇑cusp179 := by
  have h := coe_normalizedFrickeOperatorCusp (N := 179) 2 newform179.toCuspForm
  rw [newform179.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform179_χ,
    frickeSign_newform179, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h
  rw [← coe_newform179, ← h]
  ext τ
  simp

end TauTrack.Level179
