/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.Theta113
public import TauTrack.BSDLadder.PrimeLevelNewform
public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# The rational newform `f_113` of level 113 and weight 2

Constructs `cusp113` as a `ℤ`-linear combination of `halfDiffCusp`s, promotes it to a
TauCeti `Newform 113 2` via `TableEigen 113` (`S = 20`, `M = 361`), and proves
`frickeSign = -1` (`a_113 = 1`, `f_113 ∣₂ W_113 = -f_113`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.Level113

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.PrimeLevel
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

private theorem qExp_cusp_add (f g : CuspForm ((Gamma0 113).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(f + g)) = qExpansion 1 (⇑f) + qExpansion 1 (⇑g) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 113)
  have hg := ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_Gamma0_map 113)
  exact UpperHalfPlane.qExpansion_add hf hg

private theorem qExp_cusp_smul (c : ℂ) (f : CuspForm ((Gamma0 113).map (mapGL ℝ)) 2) :
    qExpansion 1 (⇑(c • f)) = c • qExpansion 1 (⇑f) := by
  have hf := ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma0_map 113)
  exact UpperHalfPlane.qExpansion_smul hf c

/-- **`f_113`** as a weight-2 cusp form on `Γ₀(113)`. -/
def cusp113 : CuspForm ((Gamma0 113).map (mapGL ℝ)) 2 :=
  ((((((((((-1) : ℂ) • g113_0.halfDiffCusp g113_9 prime_113) + g113_1.halfDiffCusp g113_9 prime_113) + g113_2.halfDiffCusp g113_9 prime_113) + g113_3.halfDiffCusp g113_9 prime_113) + ((-1) : ℂ) • g113_4.halfDiffCusp g113_9 prime_113) + ((-1) : ℂ) • g113_5.halfDiffCusp g113_9 prime_113) + ((-1) : ℂ) • g113_6.halfDiffCusp g113_9 prime_113) + ((-1) : ℂ) • g113_7.halfDiffCusp g113_9 prime_113) + g113_8.halfDiffCusp g113_9 prime_113

theorem qExpansion_cusp113_coeff (m : ℕ) :
    (qExpansion 1 cusp113).coeff m =
      (-(g113_0.lattice.representationNumber (2 * m) : ℂ) + (g113_1.lattice.representationNumber (2 * m) : ℂ) + (g113_2.lattice.representationNumber (2 * m) : ℂ) + (g113_3.lattice.representationNumber (2 * m) : ℂ) - (g113_4.lattice.representationNumber (2 * m) : ℂ) - (g113_5.lattice.representationNumber (2 * m) : ℂ) - (g113_6.lattice.representationNumber (2 * m) : ℂ) - (g113_7.lattice.representationNumber (2 * m) : ℂ) + (g113_8.lattice.representationNumber (2 * m) : ℂ) + (g113_9.lattice.representationNumber (2 * m) : ℂ)) / 2 := by
  rw [cusp113]
  simp only [qExp_cusp_add, qExp_cusp_smul, map_add, map_smul, smul_eq_mul,
    EvenQuatGram.qExpansion_halfDiffCusp_coeff]
  ring

/-- **The coefficients `a₀, …, a_361` of `f_113`.** -/
theorem qExpansion_cusp113_coeff_eq (m : ℕ) (hm : m ≤ 361) :
    (qExpansion 1 cusp113).coeff m = (an113.getD m 0 : ℤ) := by
  have h0 := agree113_0 m hm
  have h1 := agree113_1 m hm
  have h2 := agree113_2 m hm
  have h3 := agree113_3 m hm
  have h4 := agree113_4 m hm
  have h5 := agree113_5 m hm
  have h6 := agree113_6 m hm
  have h7 := agree113_7 m hm
  have h8 := agree113_8 m hm
  have h9 := agree113_9 m hm
  rw [coeff_thetaZ, zN] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hs := sh113_comb m hm
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp113_coeff]
  linear_combination hc / 2

/-- **`TableEigen 113` for `f_113`**: `S = 20`, `M = 361 = (20 − 1)²`. -/
def table113 : TableEigen 113 where
  f := cusp113
  a := fun m ↦ an113.getD m 0
  S := 20
  M := 361
  prime := prime_113
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff m hm := qExpansion_cusp113_coeff_eq m (by omega)
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide +kernel)

/-- **`f_113` as a TauCeti `Newform 113 2` of trivial nebentypus.** -/
def newform113 : Newform 113 2 := table113.newform

theorem coe_newform113 : ⇑newform113.toCuspForm = ⇑cusp113 := table113.coe_newform

theorem newform113_χ : newform113.χ = 1 := table113.newform_χ

theorem qExpansion_newform113_coeff_eq (m : ℕ) (hm : m ≤ 361) :
    (qExpansion 1 newform113.toCuspForm).coeff m = (an113.getD m 0 : ℤ) := by
  rw [coe_newform113]
  exact qExpansion_cusp113_coeff_eq m hm

theorem coeff_cusp113_level : (qExpansion 1 cusp113).coeff 113 = 1 := by
  rw [qExpansion_cusp113_coeff_eq 113 (by norm_num)]
  norm_cast

/-- **The Fricke sign of `newform113` is `−1`**: `a_113 = −ε_113 = 1`. -/
theorem frickeSign_newform113 : newform113.frickeSign newform113_χ = -1 := by
  have hpsq : ¬ 113 ^ 2 ∣ 113 := by norm_num
  have h := newform113.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform113_χ
    prime_113 dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform113.atkinLehnerSign_self newform113_χ, coe_newform113,
    coeff_cusp113_level] at h
  linear_combination h

/-- **Fricke action on `cusp113`**: `f_113 ∣₂ W_113 = −f_113`. -/
theorem slash_fricke_cusp113 :
    (⇑cusp113 ∣[(2 : ℤ)] frickeGL ℝ 113) = -⇑cusp113 := by
  have h := coe_normalizedFrickeOperatorCusp (N := 113) 2 newform113.toCuspForm
  rw [newform113.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform113_χ,
    frickeSign_newform113, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h
  rw [← coe_newform113, ← h]
  ext τ
  simp

end TauTrack.Level113
