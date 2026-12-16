/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233
import TauTrack.BSDLadder.PrimeLevelNewform
import TauTrack.Siegel.EvenQuatGramCusp

/-!
# The rational newform `f_233` of level 233 and weight 2

Constructs `cusp233` as a `ℤ`-linear combination of `halfDiffCusp`s, promotes it to a
TauCeti `Newform 233 2` via `TableEigen 233` (`S = 40`, `M = 1521`), and proves
`frickeSign = -1` (`a_233 = 1`, `f_233 ∣₂ W_233 = -f_233`).
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.Level233

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.PrimeLevel
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

private theorem qExp_cusp_add (f g : CuspForm ((Gamma0 233).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(f + g)) = qExpansion 1 (⇑f) + qExpansion 1 (⇑g) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 233)
  have hg := ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_Gamma0_map 233)
  exact UpperHalfPlane.qExpansion_add hf hg

private theorem qExp_cusp_smul (c : ℂ) (f : CuspForm ((Gamma0 233).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(c • f)) = c • qExpansion 1 (⇑f) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 233)
  exact UpperHalfPlane.qExpansion_smul hf c

/-- **`f_233`** as a weight-2 cusp form on `Γ₀(233)`. -/
def cusp233 : CuspForm ((Gamma0 233).map (mapGL ℝ)) 2 :=
  (((((((((((g233_0.halfDiffCusp g233_12 prime_233) + g233_1.halfDiffCusp g233_12 prime_233) + ((-2) : ℂ) • g233_2.halfDiffCusp g233_12 prime_233) + (2 : ℂ) • g233_3.halfDiffCusp g233_12 prime_233) + ((-6) : ℂ) • g233_4.halfDiffCusp g233_12 prime_233) + (2 : ℂ) • g233_5.halfDiffCusp g233_12 prime_233) + (2 : ℂ) • g233_6.halfDiffCusp g233_12 prime_233) + (2 : ℂ) • g233_7.halfDiffCusp g233_12 prime_233) + ((-1) : ℂ) • g233_8.halfDiffCusp g233_12 prime_233) + ((-2) : ℂ) • g233_9.halfDiffCusp g233_12 prime_233) + (3 : ℂ) • g233_10.halfDiffCusp g233_12 prime_233) + ((-3) : ℂ) • g233_11.halfDiffCusp g233_12 prime_233

theorem qExpansion_cusp233_coeff (m : ℕ) :
    (qExpansion 1 cusp233).coeff m =
      ((g233_0.lattice.representationNumber (2 * m) : ℂ) + (g233_1.lattice.representationNumber (2 * m) : ℂ) - 2 * (g233_2.lattice.representationNumber (2 * m) : ℂ) + 2 * (g233_3.lattice.representationNumber (2 * m) : ℂ) - 6 * (g233_4.lattice.representationNumber (2 * m) : ℂ) + 2 * (g233_5.lattice.representationNumber (2 * m) : ℂ) + 2 * (g233_6.lattice.representationNumber (2 * m) : ℂ) + 2 * (g233_7.lattice.representationNumber (2 * m) : ℂ) - (g233_8.lattice.representationNumber (2 * m) : ℂ) - 2 * (g233_9.lattice.representationNumber (2 * m) : ℂ) + 3 * (g233_10.lattice.representationNumber (2 * m) : ℂ) - 3 * (g233_11.lattice.representationNumber (2 * m) : ℂ) + (g233_12.lattice.representationNumber (2 * m) : ℂ)) / 2 := by
  rw [cusp233]
  simp only [qExp_cusp_add, qExp_cusp_smul, map_add, map_smul, smul_eq_mul,
    EvenQuatGram.qExpansion_halfDiffCusp_coeff]
  ring

/-- **The coefficients `a₀, …, a_1521` of `f_233`.** -/
theorem qExpansion_cusp233_coeff_eq (m : ℕ) (hm : m ≤ 1521) :
    (qExpansion 1 cusp233).coeff m = (an233.getD m 0 : ℤ) := by
  have h0 := agree233_0 m hm
  have h1 := agree233_1 m hm
  have h2 := agree233_2 m hm
  have h3 := agree233_3 m hm
  have h4 := agree233_4 m hm
  have h5 := agree233_5 m hm
  have h6 := agree233_6 m hm
  have h7 := agree233_7 m hm
  have h8 := agree233_8 m hm
  have h9 := agree233_9 m hm
  have h10 := agree233_10 m hm
  have h11 := agree233_11 m hm
  have h12 := agree233_12 m hm
  rw [coeff_thetaZ, zN] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hs := sh233_comb m hm
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp233_coeff]
  linear_combination hc / 2

/-- **`TableEigen 233` for `f_233`**: `S = 40`, `M = 1521 = (40 − 1)²`. -/
def table233 : TableEigen 233 where
  f := cusp233
  a := fun m ↦ an233.getD m 0
  S := 40
  M := 1521
  prime := prime_233
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff m hm := qExpansion_cusp233_coeff_eq m (by omega)
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide +kernel)

/-- **`f_233` as a TauCeti `Newform 233 2` of trivial nebentypus.** -/
def newform233 : Newform 233 2 := table233.newform

theorem coe_newform233 : ⇑newform233.toCuspForm = ⇑cusp233 := table233.coe_newform

theorem newform233_χ : newform233.χ = 1 := table233.newform_χ

theorem qExpansion_newform233_coeff_eq (m : ℕ) (hm : m ≤ 1521) :
    (qExpansion 1 newform233.toCuspForm).coeff m = (an233.getD m 0 : ℤ) := by
  rw [coe_newform233]
  exact qExpansion_cusp233_coeff_eq m hm

theorem coeff_cusp233_level : (qExpansion 1 cusp233).coeff 233 = 1 := by
  rw [qExpansion_cusp233_coeff_eq 233 (by norm_num)]
  norm_cast

/-- **The Fricke sign of `newform233` is `−1`**: `a_233 = −ε_233 = 1`. -/
theorem frickeSign_newform233 : newform233.frickeSign newform233_χ = -1 := by
  have hpsq : ¬ 233 ^ 2 ∣ 233 := by norm_num
  have h := newform233.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform233_χ
    prime_233 dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform233.atkinLehnerSign_self newform233_χ, coe_newform233,
    coeff_cusp233_level] at h
  linear_combination h

/-- **Fricke action on `cusp233`**: `f_233 ∣₂ W_233 = −f_233`. -/
theorem slash_fricke_cusp233 :
    (⇑cusp233 ∣[(2 : ℤ)] frickeGL ℝ 233) = -⇑cusp233 := by
  have h := coe_normalizedFrickeOperatorCusp (N := 233) 2 newform233.toCuspForm
  rw [newform233.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform233_χ,
    frickeSign_newform233, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h
  rw [← coe_newform233, ← h]
  ext τ
  simp

end TauTrack.Level233
