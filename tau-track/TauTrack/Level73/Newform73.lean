/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level73.Theta73
public import TauTrack.BSDLadder.PrimeLevelNewform
public import TauTrack.Siegel.EvenQuatGramCusp

/-!
# The rational newform `f₇₃` of level 73 and weight 2

Constructs the cusp form
  `f₇₃ = (θ₀ − θ₁)/2 + (θ₂ − θ₃) = q + q² − q⁴ + 2q⁵ + 2q⁷ − 3q⁸ − 3q⁹ + ⋯`
on `Γ₀(73)` from the four quaternion lattices `g73_0, …, g73_3` (`Lattices.lean`, `Theta73.lean`),
promotes it to a TauCeti `Newform 73 2` via `PrimeLevel.TableEigen 73` (`S = 13`, `M = 144`,
Sturm bound `⌊2·74/12⌋ = 12`), and proves its Fricke sign is `−1` (`a₇₃ = 1`, `f₇₃ ∣₂ W₇₃ = −f₇₃`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.Level73

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.PrimeLevel
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThreeEightyNine

/-- **`f₇₃ = (θ₀ − θ₁)/2 + (θ₂ − θ₃)`** as a weight-2 cusp form on `Γ₀(73)`. -/
def cusp73 : CuspForm ((Gamma0 73).map (mapGL ℝ)) 2 :=
  g73_0.halfDiffCusp g73_1 prime_73 + (2 : ℂ) • g73_2.halfDiffCusp g73_3 prime_73

theorem qExpansion_cusp73_coeff (m : ℕ) :
    (qExpansion 1 cusp73).coeff m =
      ((g73_0.lattice.representationNumber (2 * m) : ℂ) -
        g73_1.lattice.representationNumber (2 * m)) / 2 +
      ((g73_2.lattice.representationNumber (2 * m) : ℂ) -
        g73_3.lattice.representationNumber (2 * m)) := by
  have h1 := g73_0.qExpansion_halfDiffCusp_coeff g73_1 prime_73 m
  have h2 := g73_2.qExpansion_halfDiffCusp_coeff g73_3 prime_73 m
  have ha1 := ModularFormClass.analyticAt_cuspFunction_zero (g73_0.halfDiffCusp g73_1 prime_73)
    one_pos (one_mem_strictPeriods_Gamma0_map 73)
  have ha2 := ModularFormClass.analyticAt_cuspFunction_zero (g73_2.halfDiffCusp g73_3 prime_73)
    one_pos (one_mem_strictPeriods_Gamma0_map 73)
  have ha2s := ModularFormClass.analyticAt_cuspFunction_zero
    ((2 : ℂ) • g73_2.halfDiffCusp g73_3 prime_73) one_pos (one_mem_strictPeriods_Gamma0_map 73)
  have hadd : qExpansion 1 cusp73 =
      qExpansion 1 (g73_0.halfDiffCusp g73_1 prime_73) +
      (2 : ℂ) • qExpansion 1 (g73_2.halfDiffCusp g73_3 prime_73) := by
    change qExpansion 1 (⇑(g73_0.halfDiffCusp g73_1 prime_73) +
      ⇑((2 : ℂ) • g73_2.halfDiffCusp g73_3 prime_73)) = _
    rw [UpperHalfPlane.qExpansion_add ha1 ha2s]
    congr 1
    change qExpansion 1 ((2 : ℂ) • ⇑(g73_2.halfDiffCusp g73_3 prime_73)) = _
    exact UpperHalfPlane.qExpansion_smul ha2 2
  rw [hadd, map_add, map_smul, smul_eq_mul, h1, h2]
  ring

/-- **The coefficients `a₀, …, a₂₂₂` of `f₇₃`.** -/
theorem qExpansion_cusp73_coeff_eq (m : ℕ) (hm : m ≤ 222) :
    (qExpansion 1 cusp73).coeff m = (an73.getD m 0 : ℤ) := by
  have h0 := agree73_0 m hm
  have h1 := agree73_1 m hm
  have h2 := agree73_2 m hm
  have h3 := agree73_3 m hm
  rw [coeff_thetaZ] at h0 h1 h2 h3
  have hs := sh73_comb m hm
  rw [← h0, ← h1, ← h2, ← h3, zT] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp73_coeff]
  linear_combination hc / 2

/-- **`TableEigen 73` for `f₇₃`**: Sturm bound `⌊2·74/12⌋ = 12 < 13`, `M = 144 = (13 − 1)²`. -/
def table73 : TableEigen 73 where
  f := cusp73
  a := fun m ↦ an73.getD m 0
  S := 13
  M := 144
  prime := prime_73
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  sq_le := by norm_num
  coeff m hm := qExpansion_cusp73_coeff_eq m (by omega)
  one := by decide
  hecke := by
    intro p hpS hp i hi
    interval_cases p <;> first
      | (exfalso; revert hp; decide)
      | (revert i; decide)

/-- **`f₇₃` as a TauCeti `Newform 73 2` of trivial nebentypus.** -/
def newform73 : Newform 73 2 := table73.newform

theorem coe_newform73 : ⇑newform73.toCuspForm = ⇑cusp73 := table73.coe_newform

theorem newform73_χ : newform73.χ = 1 := table73.newform_χ

theorem qExpansion_newform73_coeff_eq (m : ℕ) (hm : m ≤ 222) :
    (qExpansion 1 newform73.toCuspForm).coeff m = (an73.getD m 0 : ℤ) := by
  rw [coe_newform73]
  exact qExpansion_cusp73_coeff_eq m hm

theorem coeff_cusp73_seventythree : (qExpansion 1 cusp73).coeff 73 = 1 := by
  rw [qExpansion_cusp73_coeff_eq 73 (by norm_num)]
  norm_cast

/-- **The Fricke sign of `newform73` is `−1`**: `a₇₃ = −ε₇₃ = 1`. -/
theorem frickeSign_newform73 : newform73.frickeSign newform73_χ = -1 := by
  have hpsq : ¬ 73 ^ 2 ∣ 73 := by norm_num
  have h := newform73.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform73_χ
    prime_73 dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform73.atkinLehnerSign_self newform73_χ, coe_newform73,
    coeff_cusp73_seventythree] at h
  linear_combination h

/-- **Fricke action on `cusp73`**: `f₇₃ ∣₂ W₇₃ = −f₇₃`. -/
theorem slash_fricke_cusp73 :
    (⇑cusp73 ∣[(2 : ℤ)] frickeGL ℝ 73) = -⇑cusp73 := by
  have h := coe_normalizedFrickeOperatorCusp (N := 73) 2 newform73.toCuspForm
  rw [newform73.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform73_χ,
    frickeSign_newform73, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h
  rw [← coe_newform73, ← h]
  ext τ
  simp

end TauTrack.Level73
