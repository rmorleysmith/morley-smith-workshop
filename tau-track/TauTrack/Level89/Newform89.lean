/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.Theta89
public import TauTrack.BSDLadder.PrimeLevelNewform
public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# The rational newform `f_89` of level 89 and weight 2

Constructs `cusp89` as a `ℤ`-linear combination of `halfDiffCusp`s, promotes it to a
TauCeti `Newform 89 2` via `TableEigen 89` (`S = 16`, `M = 225`), and proves
`frickeSign = -1` (`a_89 = 1`, `f_89 ∣₂ W_89 = -f_89`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.Level89

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.PrimeLevel
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

private theorem qExp_cusp_add (f g : CuspForm ((Gamma0 89).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(f + g)) = qExpansion 1 (⇑f) + qExpansion 1 (⇑g) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 89)
  have hg := ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_Gamma0_map 89)
  exact UpperHalfPlane.qExpansion_add hf hg

private theorem qExp_cusp_smul (c : ℂ) (f : CuspForm ((Gamma0 89).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(c • f)) = c • qExpansion 1 (⇑f) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 89)
  exact UpperHalfPlane.qExpansion_smul hf c

/-- **`f_89`** as a weight-2 cusp form on `Γ₀(89)`. -/
def cusp89 : CuspForm ((Gamma0 89).map (mapGL ℝ)) 2 :=
  ((((((g89_0.halfDiffCusp g89_7 prime_89) + g89_1.halfDiffCusp g89_7 prime_89) + ((-1) : ℂ) • g89_2.halfDiffCusp g89_7 prime_89) + ((-1) : ℂ) • g89_3.halfDiffCusp g89_7 prime_89) + ((-1) : ℂ) • g89_4.halfDiffCusp g89_7 prime_89) + g89_5.halfDiffCusp g89_7 prime_89) + g89_6.halfDiffCusp g89_7 prime_89

theorem qExpansion_cusp89_coeff (m : ℕ) :
    (qExpansion 1 cusp89).coeff m =
      ((g89_0.lattice.representationNumber (2 * m) : ℂ) + (g89_1.lattice.representationNumber (2 * m) : ℂ) - (g89_2.lattice.representationNumber (2 * m) : ℂ) - (g89_3.lattice.representationNumber (2 * m) : ℂ) - (g89_4.lattice.representationNumber (2 * m) : ℂ) + (g89_5.lattice.representationNumber (2 * m) : ℂ) + (g89_6.lattice.representationNumber (2 * m) : ℂ) - (g89_7.lattice.representationNumber (2 * m) : ℂ)) / 2 := by
  rw [cusp89]
  simp only [qExp_cusp_add, qExp_cusp_smul, map_add, map_smul, smul_eq_mul,
    EvenQuatGram.qExpansion_halfDiffCusp_coeff]
  ring

/-- **The coefficients `a₀, …, a_225` of `f_89`.** -/
theorem qExpansion_cusp89_coeff_eq (m : ℕ) (hm : m ≤ 225) :
    (qExpansion 1 cusp89).coeff m = (an89.getD m 0 : ℤ) := by
  have h0 := agree89_0 m hm
  have h1 := agree89_1 m hm
  have h2 := agree89_2 m hm
  have h3 := agree89_3 m hm
  have h4 := agree89_4 m hm
  have h5 := agree89_5 m hm
  have h6 := agree89_6 m hm
  have h7 := agree89_7 m hm
  rw [coeff_thetaZ, zN] at h0 h1 h2 h3 h4 h5 h6 h7
  have hs := sh89_comb m hm
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp89_coeff]
  linear_combination hc / 2

/-- **`TableEigen 89` for `f_89`**: `S = 16`, `M = 225 = (16 − 1)²`. -/
def table89 : TableEigen 89 where
  f := cusp89
  a := fun m ↦ an89.getD m 0
  S := 16
  M := 225
  prime := prime_89
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff m hm := qExpansion_cusp89_coeff_eq m (by omega)
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide +kernel)

/-- **`f_89` as a TauCeti `Newform 89 2` of trivial nebentypus.** -/
def newform89 : Newform 89 2 := table89.newform

theorem coe_newform89 : ⇑newform89.toCuspForm = ⇑cusp89 := table89.coe_newform

theorem newform89_χ : newform89.χ = 1 := table89.newform_χ

theorem qExpansion_newform89_coeff_eq (m : ℕ) (hm : m ≤ 225) :
    (qExpansion 1 newform89.toCuspForm).coeff m = (an89.getD m 0 : ℤ) := by
  rw [coe_newform89]
  exact qExpansion_cusp89_coeff_eq m hm

theorem coeff_cusp89_level : (qExpansion 1 cusp89).coeff 89 = 1 := by
  rw [qExpansion_cusp89_coeff_eq 89 (by norm_num)]
  norm_cast

/-- **The Fricke sign of `newform89` is `−1`**: `a_89 = −ε_89 = 1`. -/
theorem frickeSign_newform89 : newform89.frickeSign newform89_χ = -1 := by
  have hpsq : ¬ 89 ^ 2 ∣ 89 := by norm_num
  have h := newform89.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform89_χ
    prime_89 dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform89.atkinLehnerSign_self newform89_χ, coe_newform89,
    coeff_cusp89_level] at h
  linear_combination h

/-- **Fricke action on `cusp89`**: `f_89 ∣₂ W_89 = −f_89`. -/
theorem slash_fricke_cusp89 :
    (⇑cusp89 ∣[(2 : ℤ)] frickeGL ℝ 89) = -⇑cusp89 := by
  have h := coe_normalizedFrickeOperatorCusp (N := 89) 2 newform89.toCuspForm
  rw [newform89.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform89_χ,
    frickeSign_newform89, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h
  rw [← coe_newform89, ← h]
  ext τ
  simp

end TauTrack.Level89
