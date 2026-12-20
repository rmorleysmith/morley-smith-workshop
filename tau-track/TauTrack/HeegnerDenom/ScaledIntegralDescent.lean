/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Index11.IntegralDescent
public import TauTrack.Index11.HeightBoundFields
public import TauTrack.Index11.IntegralPoints

/-!
# Denominator-`q²` descent along multiplication by `n` on short Weierstrass models

Generalises `Index11.exists_intCast_eq_of_nsmul_eq_some` (`IntegralDescent.lean`) to rational
points `P = (u / q², v / q³)` whose `x`-denominator is the square of a prime `q` (such as
`G₈₉ = (2563 / 9, 129700 / 27)` on the `(−2)`-twist `M89 : y² = x³ − x² + 223x − 1855` of `89b1`,
with `q = 3`):

* `exists_int_or_div_sq_of_nsmul_eq`: for any short integral model `W = ⟨0, a₂, 0, a₄, a₆⟩`, prime
  `q`, and point `P = (u / q², y_P)` (`u ∈ ℤ`), if `n • R = P` in `(W⁄ℚ)(ℚ)`, then either
  1. `R = (X, y)` is integral with `X.natAbs ≤ ptHeight R` and `IsSquare (cubic a₂ a₄ a₆ X)`, or
  2. `R = (X' / q², y)` with `X' ∈ ℤ`, `¬ q ∣ X'`, `X'.natAbs ≤ ptHeight R`, and
     `IsSquare (cubic (q² a₂) (q⁴ a₄) (q⁶ a₆) X')`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine
open TauTrack.Index11 TauTrack.S48

namespace TauTrack.HeegnerDenom

/-- The `q`-scaled short integral model `y² = x³ + q² a₂ x² + q⁴ a₄ x + q⁶ a₆`. -/
abbrev scaledShortModel (a₂ a₄ a₆ : ℤ) (q : ℕ) : WeierstrassCurve ℤ :=
  ⟨0, (q : ℤ) ^ 2 * a₂, 0, (q : ℤ) ^ 4 * a₄, (q : ℤ) ^ 6 * a₆⟩

private theorem scaledShortModel_Δ (a₂ a₄ a₆ : ℤ) (q : ℕ) :
    (scaledShortModel a₂ a₄ a₆ q).Δ = (q : ℤ) ^ 12 * (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private theorem isElliptic_scaledShortModel {a₂ a₄ a₆ : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hE : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).IsElliptic) :
    ((scaledShortModel a₂ a₄ a₆ q).baseChange ℚ).IsElliptic := by
  have hΔ0 : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).Δ : ℚ) ≠ 0 := by
    have hu : IsUnit (((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).Δ) :=
      (isElliptic_iff _).mp hE
    rw [WeierstrassCurve.baseChange, map_Δ, isUnit_iff_ne_zero] at hu
    simpa using hu
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, scaledShortModel_Δ]
  push_cast
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 12 (Nat.cast_ne_zero.mpr hq)) hΔ0)

private def scaleChange (q : ℕ) (hq : q ≠ 0) : VariableChange ℚ :=
  ⟨Units.mk0 ((q : ℚ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.mpr hq)), 0, 0, 0⟩

private theorem scaleChange_smul (a₂ a₄ a₆ : ℤ) {q : ℕ} (hq : q ≠ 0) :
    scaleChange q hq • ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ) =
      (scaledShortModel a₂ a₄ a₆ q).baseChange ℚ := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  ext <;>
    simp only [scaleChange, scaledShortModel, WeierstrassCurve.baseChange, variableChange_a₁,
      variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆, map_a₁, map_a₂,
      map_a₃, map_a₄, map_a₆, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, map_zero, map_mul,
      map_pow, algebraMap_int_eq, eq_intCast, Int.cast_natCast] <;>
    ring

private theorem isSquare_cubic_of_nonsingular {a₂ a₄ a₆ X : ℤ} {y : ℚ}
    (h : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Nonsingular
      (X : ℚ) y) :
    IsSquare (cubic a₂ a₄ a₆ X) := by
  refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩
  have heq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    algebraMap_int_eq, eq_intCast] at heq
  rw [cubic]
  push_cast at heq ⊢
  linear_combination -heq

private theorem dvd_sq_of_dvd_and_isSquare_scaled_cubic {a₂ a₄ a₆ X' : ℤ} {q : ℕ}
    (hq : q.Prime) (hd : (q : ℤ) ∣ X')
    (hsq : IsSquare (cubic ((q : ℤ) ^ 2 * a₂) ((q : ℤ) ^ 4 * a₄) ((q : ℤ) ^ 6 * a₆) X')) :
    (q : ℤ) ^ 2 ∣ X' := by
  obtain ⟨m, rfl⟩ := hd
  obtain ⟨w, hw⟩ := hsq
  have hfac : cubic ((q : ℤ) ^ 2 * a₂) ((q : ℤ) ^ 4 * a₄) ((q : ℤ) ^ 6 * a₆) ((q : ℤ) * m) =
      (q : ℤ) ^ 3 * (m ^ 3 + (q : ℤ) * a₂ * m ^ 2 + (q : ℤ) ^ 2 * a₄ * m + (q : ℤ) ^ 3 * a₆) := by
    rw [cubic]; ring
  rw [hfac] at hw
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_dvd_w : (q : ℤ) ∣ w :=
    hqp.dvd_or_dvd ⟨(q : ℤ) ^ 2 * (m ^ 3 + (q : ℤ) * a₂ * m ^ 2 + (q : ℤ) ^ 2 * a₄ * m +
      (q : ℤ) ^ 3 * a₆), by linear_combination -hw⟩ |>.elim id id
  obtain ⟨w₁, rfl⟩ := hq_dvd_w
  have hq2_ne : (q : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hw1 : (q : ℤ) * (m ^ 3 + (q : ℤ) * a₂ * m ^ 2 + (q : ℤ) ^ 2 * a₄ * m + (q : ℤ) ^ 3 * a₆) =
      w₁ * w₁ := by
    apply mul_left_cancel₀ hq2_ne
    linear_combination hw
  have hq_dvd_w1 : (q : ℤ) ∣ w₁ :=
    hqp.dvd_or_dvd ⟨m ^ 3 + (q : ℤ) * a₂ * m ^ 2 + (q : ℤ) ^ 2 * a₄ * m + (q : ℤ) ^ 3 * a₆,
      by linear_combination -hw1⟩ |>.elim id id
  obtain ⟨w₂, rfl⟩ := hq_dvd_w1
  have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hw2 : m ^ 3 + (q : ℤ) * a₂ * m ^ 2 + (q : ℤ) ^ 2 * a₄ * m + (q : ℤ) ^ 3 * a₆ =
      (q : ℤ) * (w₂ * w₂) := by
    apply mul_left_cancel₀ hq_ne
    linear_combination hw1
  have hq_dvd_m3 : (q : ℤ) ∣ m ^ 3 :=
    ⟨w₂ * w₂ - a₂ * m ^ 2 - (q : ℤ) * a₄ * m - (q : ℤ) ^ 2 * a₆, by linear_combination hw2⟩
  have hq_dvd_m : (q : ℤ) ∣ m := hqp.dvd_of_dvd_pow hq_dvd_m3
  obtain ⟨k, rfl⟩ := hq_dvd_m
  exact ⟨k, by ring⟩

private theorem some_eq_of_coords {F : Type*} [Field F] {E : WeierstrassCurve F}
    {x₁ y₁ x₂ y₂ : F} {h₁ : E.toAffine.Nonsingular x₁ y₁} {h₂ : E.toAffine.Nonsingular x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (Affine.Point.some x₁ y₁ h₁ : E.toAffine.Point) = Affine.Point.some x₂ y₂ h₂ := by
  subst hx hy; rfl

private theorem scaled_coords_of_nsmul_eq
    (W M : WeierstrassCurve ℤ) [(M.baseChange ℚ).IsElliptic]
    (C : VariableChange ℚ) (hC : C • (W.baseChange ℚ) = M.baseChange ℚ)
    {n : ℕ} {u : ℤ} {xP yP : ℚ}
    (hP : (W.baseChange ℚ).toAffine.Nonsingular xP yP)
    (hx_rel : (C.u : ℚ) ^ 2 * (u : ℚ) + C.r = xP)
    (R : (W.baseChange ℚ).toAffine.Point)
    (hR : n • R = .some xP yP hP) :
    ∃ (X' : ℤ) (Y' : ℚ) (_ : (M.baseChange ℚ).toAffine.Nonsingular (X' : ℚ) Y')
      (yR : ℚ)
      (hR_ns : (W.baseChange ℚ).toAffine.Nonsingular ((C.u : ℚ) ^ 2 * (X' : ℚ) + C.r) yR),
      R = .some ((C.u : ℚ) ^ 2 * (X' : ℚ) + C.r) yR hR_ns := by
  have hP_map : modelEquiv C hC ((modelEquiv C hC).symm (.some xP yP hP)) = .some xP yP hP :=
    (modelEquiv C hC).apply_symm_apply _
  obtain ⟨xP', yP', hP', hP'_eq, hxP', -⟩ := exists_of_modelEquiv_eq_some C hC hP_map
  have hP'_x : xP' = (u : ℚ) := by
    have hcu : (C.u : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Units.ne_zero C.u)
    apply mul_left_cancel₀ hcu
    linarith
  have hP'_ns : (M.baseChange ℚ).toAffine.Nonsingular (u : ℚ) yP' := by
    rwa [hP'_x] at hP'
  have hn' : n • (modelEquiv C hC).symm R = .some (u : ℚ) yP' hP'_ns := by
    rw [← map_nsmul, hR, hP'_eq]
    exact some_eq_of_coords hP'_x rfl
  obtain ⟨X', Y', h', hR'_eq⟩ :=
    exists_intCast_eq_of_nsmul_eq_some M ((modelEquiv C hC).symm R) hP'_ns hn'
  obtain ⟨hR_ns, hR_map⟩ := exists_modelEquiv_some C hC h'
  have h1 : R = modelEquiv C hC ((modelEquiv C hC).symm R) :=
    ((modelEquiv C hC).apply_symm_apply R).symm
  rw [hR'_eq, hR_map] at h1
  exact ⟨X', Y', h', _, hR_ns, h1⟩

/-- **Denominator-`q²` descent along `n • R = P`**: on a short integral model `W = ⟨0, a₂, 0, a₄, a₆⟩`,
if `n • R = (u / q², y_P)` with `q` prime and `u ∈ ℤ`, then either `R` is integral with
`|X| ≤ ptHeight R` and `IsSquare (cubic a₂ a₄ a₆ X)`, or `x(R) = X' / q²` with `¬ q ∣ X'`,
`|X'| ≤ ptHeight R`, and `IsSquare (cubic (q² a₂) (q⁴ a₄) (q⁶ a₆) X')`. -/
theorem exists_int_or_div_sq_of_nsmul_eq
    (a₂ a₄ a₆ : ℤ) [hE : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).IsElliptic]
    {q : ℕ} (hq : q.Prime) {n : ℕ} {u : ℤ} {yP : ℚ}
    (hP : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Nonsingular
      ((u : ℚ) / ((q : ℚ) ^ 2)) yP)
    (R : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Point)
    (hR : n • R = .some ((u : ℚ) / ((q : ℚ) ^ 2)) yP hP) :
    (∃ (X : ℤ) (y : ℚ)
        (h : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Nonsingular
          (X : ℚ) y),
        R = .some (X : ℚ) y h ∧ X.natAbs ≤ ptHeight R ∧ IsSquare (cubic a₂ a₄ a₆ X)) ∨
    (∃ (X' : ℤ) (y : ℚ)
        (h : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Nonsingular
          ((X' : ℚ) / ((q : ℚ) ^ 2)) y),
        R = .some ((X' : ℚ) / ((q : ℚ) ^ 2)) y h ∧ ¬ (q : ℤ) ∣ X' ∧
          X'.natAbs ≤ ptHeight R ∧
          IsSquare (cubic ((q : ℤ) ^ 2 * a₂) ((q : ℤ) ^ 4 * a₄) ((q : ℤ) ^ 6 * a₆) X')) := by
  have : ((scaledShortModel a₂ a₄ a₆ q).baseChange ℚ).IsElliptic :=
    isElliptic_scaledShortModel hq.ne_zero hE
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hx_rel : ((scaleChange q hq.ne_zero).u : ℚ) ^ 2 * (u : ℚ) +
      (scaleChange q hq.ne_zero).r = (u : ℚ) / ((q : ℚ) ^ 2) := by
    simp only [scaleChange, Units.val_mk0, add_zero, inv_pow, div_eq_inv_mul]
  obtain ⟨X', Y', h', yR, hR_ns, hR_val⟩ :=
    scaled_coords_of_nsmul_eq ⟨0, a₂, 0, a₄, a₆⟩ (scaledShortModel a₂ a₄ a₆ q)
      (scaleChange q hq.ne_zero) (scaleChange_smul a₂ a₄ a₆ hq.ne_zero) hP hx_rel R hR
  have hsq' : IsSquare (cubic ((q : ℤ) ^ 2 * a₂) ((q : ℤ) ^ 4 * a₄) ((q : ℤ) ^ 6 * a₆) X') :=
    isSquare_cubic_of_nonsingular h'
  have hRx : ((scaleChange q hq.ne_zero).u : ℚ) ^ 2 * (X' : ℚ) +
      (scaleChange q hq.ne_zero).r = (X' : ℚ) / (q : ℚ) ^ 2 := by
    simp only [scaleChange, Units.val_mk0, add_zero, inv_pow, div_eq_inv_mul]
  by_cases hd : (q : ℤ) ∣ X'
  · left
    obtain ⟨X, hX⟩ := dvd_sq_of_dvd_and_isSquare_scaled_cubic hq hd hsq'
    have hX_eq : ((scaleChange q hq.ne_zero).u : ℚ) ^ 2 * (X' : ℚ) +
        (scaleChange q hq.ne_zero).r = (X : ℚ) := by
      rw [hRx, hX]; push_cast; field_simp [hqQ]
    have hnsX : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Nonsingular
        (X : ℚ) yR := by rwa [hX_eq] at hR_ns
    have hR_some : R = .some (X : ℚ) yR hnsX := hR_val.trans (some_eq_of_coords hX_eq rfl)
    refine ⟨X, yR, hnsX, hR_some, ?_, isSquare_cubic_of_nonsingular hnsX⟩
    rw [hR_some, ptHeight, ratHeight_intCast]
    exact le_max_left _ _
  · right
    have hnsQ : ((⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℤ).baseChange ℚ).toAffine.Nonsingular
        ((X' : ℚ) / (q : ℚ) ^ 2) yR := by rwa [hRx] at hR_ns
    have hR_some : R = .some ((X' : ℚ) / (q : ℚ) ^ 2) yR hnsQ :=
      hR_val.trans (some_eq_of_coords hRx rfl)
    refine ⟨X', yR, hnsQ, hR_some, hd, ?_, hsq'⟩
    rw [hR_some, ptHeight]
    have hcop : IsCoprime X' ((q : ℤ) ^ 2) :=
      ((Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd.mpr hd).symm.pow_right
    have hgcd : Int.gcd X' ((q : ℤ) ^ 2) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hrat := natAbs_le_ratHeight_mul_gcd X' ((q : ℤ) ^ 2)
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hq.ne_zero))
    rw [hgcd, mul_one] at hrat
    simpa [Int.cast_pow, Int.cast_natCast] using hrat

end TauTrack.HeegnerDenom
