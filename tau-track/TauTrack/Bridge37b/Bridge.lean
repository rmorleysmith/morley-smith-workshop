/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Bridge37b.Lattice
import TauTrack.PeriodBridge.Manin
import TauTrack.GrossZagier.Gross37Twists
import TauTrack.BSDLadder.Rank37bValue

/-!
# The period bridge `X₀(37) → 37b1` and its Fricke relation

Let `f_b` be the newform of 37b1 = `y² + y = x³ + x² − 23x − 50` (`cusp37b`, `E37bQ`).

* `bridge37b`: **the period bridge `X₀(37) → 37b1`**, `τ ↦ exp_W(𝓔_f(τ))`, from the inclusion
  `2πi·Λ_f ⊆ Λ_W` of `Lattice.lean` (`PeriodBridge.ofLattice`).
* `three_mul_L_one_mem`: `3·L(f_b, 1) ∈ Λ_W` (Manin's relation at `p = 2`, `a₂ = 0`).
* `three_nsmul_expCurve_L_one`: so `P = exp_W(L(f_b, 1))` satisfies `3P = 0`. `L(f_b, 1)` is real,
  so the coordinates of `P` are real (`℘` and `℘′` are real on `ℝ`).
* `eq_eight_of_psi3`: a real point of order three of 37b1 has `x = 8`: `2P = −P` gives
  `ψ₃(x) = 3x⁴ + 4x³ − 138x² − 597x − 728 = (x − 8)(3x³ + 28x² + 86x + 91) = 0`, the cubic factor
  is positive for `x ≥ −4`, and `(2y + 1)² = 4x³ + 4x² − 92x − 199 < 0` for `x < −4`.
* `expCurve_L_one_eq`: **`exp_W(L(f_b, 1)) ∈ {O, (8, 18), (8, −19)}`**, the images of rational
  points.
* `fricke37b`: **the Fricke relation `param(w₃₇τ) = −param(τ) + T₀` with `T₀ ∈ {O, ±(8, 18)}`**.
  That `T₀ ≠ O` (so `T₀ = ±(8, 18)` has order three) needs `L(f_b, 1) < ω` and is proved in
  `CentralValue.lean`.
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open PowerSeries TauCeti
open scoped MatrixGroups PeriodPair

noncomputable section

namespace TauTrack.Bridge37b

open TauTrack.S52 TauTrack.BSDLadder.EichlerShimura37b TauTrack.EichlerFricke
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerBridge TauTrack.PeriodBridge

/-! ### The bridge -/

/-- **The period bridge `X₀(37) → 37b1`**: `τ ↦ exp_W(𝓔_f(τ))`, `f = f_b`. -/
def bridge37b : PeriodBridge 37 E37bQ :=
  PeriodBridge.ofLattice cusp37b modularity_37b1 fun _ hγ ↦ period_mem_periodLattice37b hγ

theorem bridge37b_f : bridge37b.f = cusp37b := rfl

/-- `f_b ∣₂ W₃₇ = −f_b`. -/
theorem frickeEigen_cusp37b : FrickeEigen cusp37b (-1) :=
  frickeEigen_neg_one_of_slash cusp37b BSDLadder.Rank37b.slash_fricke_cusp37b

/-- `L(f_b, 1)`. -/
abbrev L37b : ℂ := ModularForm.L two_pos cusp37b 1

theorem L37b_eq_re : L37b = ((L37b.re : ℝ) : ℂ) := BSDLadder.Rank37b.L_cusp37b_one_eq_re

/-- **`3·L(f_b, 1) ∈ Λ_W`**: Manin's relation `(1 + p − a_p)·L(f, 1) ∈ 2πi·Λ_f` at `p = 2`. -/
theorem three_mul_L_one_mem : 3 * L37b ∈ (E37bQ.baseChange ℂ).periodLattice := by
  have h := manin_L_one_mem_omegaLattice cusp37b Nat.prime_two (by norm_num)
    GrossZagier.Gross37Twists.heckeT_two_cusp37b
  have h' := bridge37b.omegaLattice_le h
  have e : (1 + ((2 : ℕ) : ℂ) - ((0 : ℤ) : ℂ)) * ModularForm.L two_pos cusp37b 1 = 3 * L37b := by
    push_cast
    ring
  rw [e] at h'
  exact h'

theorem three_nsmul_expCurve_L_one : 3 • expCurve E37bQ L37b = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, GenusOneBSD.expCurve_eq_zero_iff]
  exact three_mul_L_one_mem

/-! ### Points of order three -/

/-- A point `P = (x, y)` with `3P = 0` has `y ≠ −y − a₁x − a₃` and `x(2P) = x`. -/
theorem addX_eq_of_three_nsmul {F : Type*} [Field F] [DecidableEq F] {W : Affine F} {x y : F}
    {h : W.Nonsingular x y} (h3 : 3 • (Affine.Point.some x y h) = 0) :
    y ≠ W.negY x y ∧ W.addX x x (W.slope x x y y) = x := by
  have h2 : Affine.Point.some x y h + Affine.Point.some x y h = -Affine.Point.some x y h := by
    have e : (3 : ℕ) • (Affine.Point.some x y h : W.Point) =
        Affine.Point.some x y h + Affine.Point.some x y h + Affine.Point.some x y h := by
      rw [succ_nsmul, two_nsmul]
    rw [e] at h3
    exact eq_neg_of_add_eq_zero_left h3
  by_cases hy : y = W.negY x y
  · rw [Affine.Point.add_self_of_Y_eq hy] at h2
    exact absurd (neg_eq_zero.mp h2.symm) (Affine.Point.some_ne_zero h)
  · refine ⟨hy, ?_⟩
    rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some, Affine.Point.some.injEq] at h2
    exact h2.1

/-- The coefficients of `37b1` over `ℂ`. -/
theorem E37bC_coeffs : (E37bQ.baseChange ℂ).a₁ = 0 ∧ (E37bQ.baseChange ℂ).a₂ = 1 ∧
    (E37bQ.baseChange ℂ).a₃ = 1 ∧ (E37bQ.baseChange ℂ).a₄ = -23 ∧
    (E37bQ.baseChange ℂ).a₆ = -50 := by
  simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]

/-- **The `3`-division polynomial of 37b1**: a point `(x, y)` of order dividing three over `ℂ`
other than `O` has `3x⁴ + 4x³ − 138x² − 597x − 728 = 0` and
`(2y + 1)² = 4x³ + 4x² − 92x − 199`. -/
theorem psi3_of_three_nsmul {x y : ℂ} {h : (E37bQ.baseChange ℂ).toAffine.Nonsingular x y}
    (h3 : 3 • (Affine.Point.some x y h) = 0) :
    3 * x ^ 4 + 4 * x ^ 3 - 138 * x ^ 2 - 597 * x - 728 = 0 ∧
      (2 * y + 1) ^ 2 = 4 * x ^ 3 + 4 * x ^ 2 - 92 * x - 199 := by
  classical
  obtain ⟨hy, hX⟩ := addX_eq_of_three_nsmul h3
  obtain ⟨a1, a2, a3, a4, a6⟩ := E37bC_coeffs
  have heq := h.1
  rw [Affine.equation_iff] at heq
  have hy' : 2 * y + 1 ≠ 0 := by
    intro h0
    apply hy
    simp only [Affine.negY, a1, a3]
    linear_combination h0
  rw [Affine.slope_of_Y_ne rfl hy, Affine.addX] at hX
  simp only [Affine.negY, a1, a2, a3, a4] at hX
  simp only [a1, a2, a3, a4, a6] at heq
  have hd : y - (-y - 0 * x - 1) = 2 * y + 1 := by ring
  rw [hd] at hX
  field_simp at hX
  refine ⟨?_, by linear_combination 4 * heq⟩
  linear_combination -hX - (3 * x + 1) * 4 * heq

/-- **A real point of order three of 37b1 has `x = 8`.** -/
theorem eq_eight_of_psi3 {x y : ℝ} (h1 : 3 * x ^ 4 + 4 * x ^ 3 - 138 * x ^ 2 - 597 * x - 728 = 0)
    (h2 : (2 * y + 1) ^ 2 = 4 * x ^ 3 + 4 * x ^ 2 - 92 * x - 199) : x = 8 := by
  have hfac : (x - 8) * (3 * x ^ 3 + 28 * x ^ 2 + 86 * x + 91) = 0 := by
    linear_combination h1
  rcases lt_or_ge x (-4) with hx | hx
  · exfalso
    have ht : 0 < -4 - x := by linarith
    have hid : 4 * x ^ 3 + 4 * x ^ 2 - 92 * x - 199 =
        -23 - 68 * (-4 - x) - 44 * (-4 - x) ^ 2 - 4 * (-4 - x) ^ 3 := by ring
    have : 4 * x ^ 3 + 4 * x ^ 2 - 92 * x - 199 < 0 := by
      rw [hid]
      nlinarith [pow_pos ht 2, pow_pos ht 3]
    nlinarith [sq_nonneg (2 * y + 1)]
  · have ht : 0 ≤ x + 4 := by linarith
    have hid : 3 * x ^ 3 + 28 * x ^ 2 + 86 * x + 91 =
        (x + 4) * (3 * (x + 4) ^ 2 - 8 * (x + 4) + 6) + 3 := by ring
    have hq : 0 < 3 * (x + 4) ^ 2 - 8 * (x + 4) + 6 := by nlinarith [sq_nonneg (3 * (x + 4) - 4)]
    have hc : 3 * x ^ 3 + 28 * x ^ 2 + 86 * x + 91 ≠ 0 := by
      rw [hid]
      nlinarith [mul_nonneg ht hq.le]
    have := (mul_eq_zero.mp hfac).resolve_right hc
    linarith

/-! ### The image of the cusp `0` -/

theorem nonsingular_eight_eighteen : E37bQ.toAffine.Nonsingular 8 18 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
  norm_num

/-- **The rational point `(8, 18)` of 37b1.** -/
def P8 : E37bQ.toAffine.Point := .some 8 18 nonsingular_eight_eighteen

theorem nonsingular_eight_neg : E37bQ.toAffine.Nonsingular 8 (-19) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
  norm_num

/-- `−(8, 18) = (8, −19)`. -/
theorem neg_P8 : -P8 = .some 8 (-19) nonsingular_eight_neg := by
  rw [P8, Affine.Point.neg_some, Affine.Point.some.injEq]
  refine ⟨rfl, ?_⟩
  simp [Affine.negY, E37bQ, curve37b1, WeierstrassCurve.baseChange]
  norm_num

theorem ratPointC_some {x y : ℚ} (h : E37bQ.toAffine.Nonsingular x y) {x' y' : ℂ}
    (h' : (E37bQ.baseChange ℂ).toAffine.Nonsingular x' y') (hx : x' = x) (hy : y' = y) :
    Affine.Point.some x' y' h' = ratPointC E37bQ (.some x y h) := by
  subst hx hy
  rfl

theorem g₂_E37bQ : (periodPair E37bQ).g₂ = ((1120 / 12 : ℝ) : ℂ) := by
  rw [periodPair_g₂, c₄_E37bQ]
  push_cast
  rfl

theorem g₃_E37bQ : (periodPair E37bQ).g₃ = ((36296 / 216 : ℝ) : ℂ) := by
  rw [periodPair_g₃, c₆_E37bQ]
  push_cast
  rfl

/-- **`exp_W(L(f_b, 1))` is the image of `O`, `(8, 18)` or `(8, −19)`.** -/
theorem exists_expCurve_L_one_eq : ∃ T₀ : E37bQ.toAffine.Point, (T₀ = 0 ∨ T₀ = P8 ∨ T₀ = -P8) ∧
    expCurve E37bQ L37b = ratPointC E37bQ T₀ := by
  classical
  have h3 := three_nsmul_expCurve_L_one
  generalize hP : expCurve E37bQ L37b = P at h3
  cases P with
  | zero => exact ⟨0, Or.inl rfl, rfl⟩
  | some x y hns =>
    obtain ⟨-, hp, hp'⟩ := (expCurve_eq_some_iff E37bQ hns).mp hP
    obtain ⟨a1, -, a3, -, -⟩ := E37bC_coeffs
    have hb₂ : ((E37bQ.b₂ : ℚ) : ℂ) = 4 := by
      simp [E37bQ, curve37b1, WeierstrassCurve.baseChange, WeierstrassCurve.b₂]
    have ha₁ : ((E37bQ.a₁ : ℚ) : ℂ) = 0 := by
      simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
    have ha₃ : ((E37bQ.a₃ : ℚ) : ℂ) = 1 := by
      simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
    rw [hb₂] at hp
    rw [ha₁, ha₃] at hp'
    set ℓ := L37b.re
    rw [L37b_eq_re] at hp hp'
    rw [Szpiro.RealPeriod.weierstrassP_ofReal _ g₂_E37bQ g₃_E37bQ] at hp
    rw [Szpiro.RealPeriod.derivWeierstrassP_ofReal _ g₂_E37bQ g₃_E37bQ] at hp'
    set X := (℘[periodPair E37bQ] (ℓ : ℂ)).re - 1 / 3
    set Y := ((℘'[periodPair E37bQ] (ℓ : ℂ)).re - 1) / 2
    have hx : x = (X : ℂ) := by
      simp only [X]
      push_cast
      linear_combination -hp
    have hy : y = (Y : ℂ) := by
      simp only [Y]
      push_cast
      linear_combination -hp' / 2
    obtain ⟨e1, e2⟩ := psi3_of_three_nsmul h3
    rw [hx] at e1 e2
    rw [hy] at e2
    have e1' : 3 * X ^ 4 + 4 * X ^ 3 - 138 * X ^ 2 - 597 * X - 728 = 0 := by exact_mod_cast e1
    have e2' : (2 * Y + 1) ^ 2 = 4 * X ^ 3 + 4 * X ^ 2 - 92 * X - 199 := by exact_mod_cast e2
    have hX8 := eq_eight_of_psi3 e1' e2'
    rw [hX8] at e2'
    have hY : (2 * Y + 1 - 37) * (2 * Y + 1 + 37) = 0 := by linear_combination e2'
    rcases mul_eq_zero.mp hY with hY | hY
    · refine ⟨P8, Or.inr (Or.inl rfl), ?_⟩
      refine ratPointC_some _ _ ?_ ?_
      · rw [hx, hX8]; push_cast; rfl
      · rw [hy, show Y = 18 by linarith]; push_cast; rfl
    · refine ⟨-P8, Or.inr (Or.inr rfl), ?_⟩
      rw [neg_P8]
      refine ratPointC_some _ _ ?_ ?_
      · rw [hx, hX8]; push_cast; rfl
      · rw [hy, show Y = -19 by linarith]; push_cast; rfl

/-- The point `T₀ = exp_W(L(f_b, 1))` of `37b1(ℚ)`. -/
def T₀37b : E37bQ.toAffine.Point := exists_expCurve_L_one_eq.choose

theorem T₀37b_cases : T₀37b = 0 ∨ T₀37b = P8 ∨ T₀37b = -P8 :=
  exists_expCurve_L_one_eq.choose_spec.1

theorem expCurve_L_one : expCurve E37bQ L37b = ratPointC E37bQ T₀37b :=
  exists_expCurve_L_one_eq.choose_spec.2

theorem three_nsmul_T₀37b : 3 • T₀37b = 0 := by
  apply ratPointCHom_injective E37bQ
  rw [map_nsmul, ratPointCHom_apply, ← expCurve_L_one, three_nsmul_expCurve_L_one, map_zero]

/-- **The Fricke relation of `X₀(37) → 37b1`**: `param(w₃₇τ) = −param(τ) + T₀`, with
`T₀ = exp_W(L(f_b, 1)) ∈ {O, ±(8, 18)}`. -/
def fricke37b : bridge37b.FrickeRelation (-1) :=
  PeriodBridge.FrickeRelation.ofFrickeEigen bridge37b frickeEigen_cusp37b T₀37b
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by norm_num, three_nsmul_T₀37b⟩) expCurve_L_one

theorem fricke37b_T₀ : fricke37b.T₀ = T₀37b := rfl

end TauTrack.Bridge37b
