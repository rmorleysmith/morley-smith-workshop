/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.DescentModel

/-!
# The 2-descent for `E = 19a1 ⊗ χ₋₂₃`: the local condition at 23

`E` has additive, potentially good reduction at 23 (`23² ∥ N`), and `f ≡ X³ (mod 23)`: with
`X = 23 U`, `f(23U) = 23³ g(U)`, `g = U³ − 4U² − 144U + 944 ≡ (U − 4)(U − 11)(U − 12)`. Hensel's
lemma gives the root `θ₂₃ ≡ 19 (mod 23)` of `X³ + 2X² + 4X + 2` in `ℤ₂₃` (`theta23`), hence the
root `e = 23 u` of `f` with `u = −2(4θ₂₃² + 5θ₂₃ + 8) ≡ 11` (`u23`), and the embedding
`ev₂₃ : K → ℚ₂₃`, `T ↦ e`, `θ ↦ θ₂₃`: the completion at the prime `(2θ² + 3θ + 3)` above 23.

Call `z ∈ ℚ₂₃ˣ` *good* (`GoodAt23`) if `v(z)` is odd or `z = s² t` with `t ∈ ℤ₂₃`,
`t ≡ 1` or `16 (mod 23)` (a nonzero square residue). Good elements are stable under nonzero
squares (`goodAt23_mul_sq`).

* `goodAt23_sub_e23`: for every `(x, y) ∈ W(ℚ₂₃)` with `x ≠ e`, `x − e` is good. If
  `v(x) ≤ 0`, `h(x) = x² t₀` with `t₀ ≡ 1`, and `x − e = (y / x t₀)² t₀`; if `x = 23U` with
  `U ≡ 11`, `h(x) = 23² k` with `k ≡ g'(11) ≡ 16`, and `x − e = (y / 23k)² k`; otherwise `x − e`
  has valuation 1.
* `goodAt23_ev23_of_localCondition`: the `ev₂₃`-component of every class in the local image at
  23 is good (at `x = e` the Kummer image is `f'(e) = 23² g'(u)`, `g'(u) ≡ 16`).
* `not_goodAt23_theta23_add_one`: `θ₂₃ + 1 ≡ 20` is a unit and a non-square modulo 23, so it is
  not good. Hence `false_of_localCondition_of_projFactor_eq`: **the class of the fundamental unit
  `θ + 1` does not satisfy the local condition at 23**.

The pattern of the local computation is that of `TwistFamily.ShaTwo19`, § 7.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open scoped NumberField

namespace TauTrack.RankTwoTwist.Descent

/-! ### 1. The 23-adic root `θ₂₃ ≡ 19` and the embedding `ev₂₃ : K → ℚ₂₃` -/

section TwentyThree

local instance factPrime23_1 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

theorem toZMod_eq_zero_iff_norm_lt_one23 (x : ℤ_[23]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one23 (x : ℤ_[23]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one23]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

theorem valuation_eq_zero_of_norm_eq_one23 {a : ℚ_[23]} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  rw [Padic.norm_eq_zpow_neg_valuation ha] at h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((23 : ℕ) : ℝ)) (by norm_num)
    (h.trans (zpow_zero _).symm)
  simpa using this

/-- A 23-adic integer with nonzero residue has valuation 0. -/
theorem valuation_coe_eq_zero_of_toZMod_ne_zero23 {x : ℤ_[23]} (h : PadicInt.toZMod x ≠ 0) :
    Padic.valuation (x : ℚ_[23]) = 0 :=
  valuation_eq_zero_of_norm_eq_one23 ((toZMod_ne_zero_iff_norm_eq_one23 x).mp h)

theorem coe_ne_zero_of_toZMod_ne_zero23 {x : ℤ_[23]} (h : PadicInt.toZMod x ≠ 0) :
    (x : ℚ_[23]) ≠ 0 := by
  have hn := (toZMod_ne_zero_iff_norm_eq_one23 x).mp h
  intro h0
  rw [PadicInt.norm_def, h0, norm_zero] at hn
  norm_num at hn

theorem valuation_twentythree : Padic.valuation (23 : ℚ_[23]) = 1 := by
  have h := Padic.valuation_p (p := 23)
  rwa [Nat.cast_ofNat] at h

theorem norm_twentythree : ‖(23 : ℚ_[23])‖ = 23⁻¹ := by
  have h := Padic.norm_p (p := 23)
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- `θ₂₃ ∈ ℤ₂₃`: the simple root of `X³ + 2X² + 4X + 2` congruent to 19 (Hensel). -/
theorem exists_theta23 :
    ∃ z : ℤ_[23], z ^ 3 + 2 * z ^ 2 + 4 * z + 2 = 0 ∧ PadicInt.toZMod z = 19 := by
  let F : Polynomial ℤ_[23] := X ^ 3 + 2 * X ^ 2 + 4 * X + 2
  have hFa : ‖F.aeval (19 : ℤ_[23])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one23 _).mp ?_
    simp only [F, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (19 : ℤ_[23]) = 1163 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (19 : ℤ_[23])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one23 _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (19 : ℤ_[23])‖ < ‖F.derivative.aeval (19 : ℤ_[23])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_mul, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 19) = 0 := (toZMod_eq_zero_iff_norm_lt_one23 _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The root `θ₂₃ ∈ ℤ₂₃` of `X³ + 2X² + 4X + 2` with `θ₂₃ ≡ 19 (mod 23)`. -/
noncomputable def theta23 : ℤ_[23] := exists_theta23.choose

theorem theta23_eq : theta23 ^ 3 + 2 * theta23 ^ 2 + 4 * theta23 + 2 = 0 :=
  exists_theta23.choose_spec.1

theorem toZMod_theta23 : PadicInt.toZMod theta23 = 19 := exists_theta23.choose_spec.2

theorem coe_theta23_eq :
    (theta23 : ℚ_[23]) ^ 3 + 2 * (theta23 : ℚ_[23]) ^ 2 + 4 * (theta23 : ℚ_[23]) + 2 = 0 := by
  have h := congrArg ((↑) : ℤ_[23] → ℚ_[23]) theta23_eq
  push_cast at h
  exact h

/-- `u = −2(4θ₂₃² + 5θ₂₃ + 8) ≡ 11`, the root of `g = U³ − 4U² − 144U + 944`; `e = 23u`. -/
noncomputable def u23 : ℤ_[23] := -2 * (4 * theta23 ^ 2 + 5 * theta23 + 8)

theorem u23_eq : u23 ^ 3 - 4 * u23 ^ 2 - 144 * u23 + 944 = 0 := by
  unfold u23
  linear_combination (-512 * theta23 ^ 3 - 896 * theta23 ^ 2 - 1888 * theta23 - 936) * theta23_eq

theorem toZMod_u23 : PadicInt.toZMod u23 = 11 := by
  unfold u23
  simp only [map_mul, map_neg, map_add, map_pow, map_ofNat, toZMod_theta23]
  decide

theorem coe_u23 : (u23 : ℚ_[23]) =
    -2 * (4 * (theta23 : ℚ_[23]) ^ 2 + 5 * (theta23 : ℚ_[23]) + 8) := by
  unfold u23
  push_cast
  rfl

theorem coe_u23_eq :
    (u23 : ℚ_[23]) ^ 3 - 4 * (u23 : ℚ_[23]) ^ 2 - 144 * (u23 : ℚ_[23]) + 944 = 0 := by
  have h := congrArg ((↑) : ℤ_[23] → ℚ_[23]) u23_eq
  push_cast at h
  exact h

/-- The root `e = 23u` of `f` in `ℚ₂₃`. -/
noncomputable def e23 : ℚ_[23] := 23 * (u23 : ℚ_[23])

theorem e23_eq : e23 ^ 3 - 92 * e23 ^ 2 - 76176 * e23 + 11485648 = 0 := by
  unfold e23
  linear_combination 12167 * coe_u23_eq

/-- The embedding `ev₂₃ : K → ℚ₂₃`, `T ↦ e`, of the field factor. -/
noncomputable def ev23 (p : modelW.toAffine.f.Factors) : AdjoinRoot (p : ℚ[X]) →+* ℚ_[23] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[23]) e23 (by
    rw [coe_factor_modelW p]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_neg, map_ofNat]
    linear_combination e23_eq)

theorem ev23_root (p : modelW.toAffine.f.Factors) :
    ev23 p (AdjoinRoot.root (p : ℚ[X])) = e23 :=
  AdjoinRoot.lift_root _

/-- `ev₂₃ θ = θ₂₃`. -/
theorem ev23_thetaW (p : modelW.toAffine.f.Factors) :
    ev23 p (thetaW p : AdjoinRoot (p : ℚ[X])) = (theta23 : ℚ_[23]) := by
  rw [coe_thetaW, map_div₀, map_sub, map_add, map_mul, map_mul, map_pow, ev23_root]
  simp only [map_ofNat]
  rw [div_eq_iff (by norm_num), e23, coe_u23]
  linear_combination (67712 * (theta23 : ℚ_[23]) + 33856) * coe_theta23_eq

/-! ### 2. Good elements of `ℚ₂₃ˣ` -/

/-- `z` is *good* if its valuation is odd or it is `s² t` with `t ≡ 1` or `16 (mod 23)`. The
`ev₂₃`-components of the local image at 23 are good; `θ₂₃ + 1 ≡ 20` is not. -/
def GoodAt23 (z : ℚ_[23]) : Prop :=
  Odd (Padic.valuation z) ∨ ∃ s : ℚ_[23], ∃ t : ℤ_[23], z = s ^ 2 * t ∧
    (PadicInt.toZMod t = 1 ∨ PadicInt.toZMod t = 16)

theorem goodAt23_mul_sq {z w : ℚ_[23]} (hz : GoodAt23 z) (hw : w ≠ 0) :
    GoodAt23 (z * w ^ 2) := by
  rcases hz with h | ⟨s, t, rfl, ht⟩
  · left
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Padic.valuation_zero] at h
      exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
    rw [Padic.valuation_mul hz0 (pow_ne_zero 2 hw), Padic.valuation_pow]
    exact h.add_even ⟨Padic.valuation w, by push_cast; ring⟩
  · exact Or.inr ⟨s * w, t, by ring, ht⟩

theorem goodAt23_one : GoodAt23 1 :=
  Or.inr ⟨1, 1, by simp, Or.inl (map_one _)⟩

/-- **`θ₂₃ + 1 ≡ 20` is not good**: it is a unit, and 20 is not a square modulo 23. -/
theorem not_goodAt23_theta23_add_one : ¬ GoodAt23 ((theta23 : ℚ_[23]) + 1) := by
  have hres : PadicInt.toZMod (theta23 + 1) = 20 := by
    simp only [map_add, map_one, toZMod_theta23]
    decide
  have hv := valuation_coe_eq_zero_of_toZMod_ne_zero23 (x := theta23 + 1) (by rw [hres]; decide)
  have hn := (toZMod_ne_zero_iff_norm_eq_one23 (theta23 + 1)).mp (by rw [hres]; decide)
  rw [PadicInt.coe_add, PadicInt.coe_one] at hv
  rw [PadicInt.norm_def, PadicInt.coe_add, PadicInt.coe_one] at hn
  rintro (h | ⟨s, t, hst, ht⟩)
  · rw [hv] at h
    exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
  · have ht0 : PadicInt.toZMod t ≠ 0 := by rcases ht with h | h <;> rw [h] <;> decide
    have htn := (toZMod_ne_zero_iff_norm_eq_one23 t).mp ht0
    rw [PadicInt.norm_def] at htn
    have hs : ‖s‖ = 1 := by
      have h := congrArg norm hst
      rw [hn, norm_mul, norm_pow, htn, mul_one] at h
      nlinarith [norm_nonneg s]
    let sZ : ℤ_[23] := ⟨s, hs.le⟩
    have hZ : theta23 + 1 = sZ ^ 2 * t := by
      apply Subtype.ext
      simp only [PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_pow]
      exact hst
    have h := congrArg PadicInt.toZMod hZ
    rw [hres, map_mul, map_pow] at h
    have key : ∀ a : ZMod 23, a ^ 2 * 1 ≠ 20 ∧ a ^ 2 * 16 ≠ 20 := by decide
    rcases ht with h' | h'
    · rw [h'] at h
      exact (key _).1 h.symm
    · rw [h'] at h
      exact (key _).2 h.symm

/-- **The local claim, on coordinates.** For `(x, y) ∈ W(ℚ₂₃)` with `x ≠ e`, `x − e` is good. -/
theorem goodAt23_sub_e23 {x y : ℚ_[23]}
    (hxy : y ^ 2 = x ^ 3 - 92 * x ^ 2 - 76176 * x + 11485648) (hx : x ≠ e23) :
    GoodAt23 (x - e23) := by
  set u : ℚ_[23] := (u23 : ℚ_[23]) with hu_def
  have he : e23 = 23 * u := rfl
  have hfact : y ^ 2 = (x - e23) *
      (x ^ 2 + (e23 - 92) * x + (e23 ^ 2 - 92 * e23 - 76176)) := by
    rw [hxy]
    linear_combination e23_eq
  have hxe0 : x - e23 ≠ 0 := sub_ne_zero.mpr hx
  have h23 : (23 : ℚ_[23]) ≠ 0 := by norm_num
  by_cases hxn : ‖x / 23‖ ≤ 1
  · let xZ : ℤ_[23] := ⟨x / 23, hxn⟩
    have hxZ : (xZ : ℚ_[23]) = x / 23 := rfl
    have hx23 : x = 23 * (xZ : ℚ_[23]) := by rw [hxZ]; field_simp
    by_cases hres : PadicInt.toZMod xZ = 11
    · -- `x ≡ e (mod 23²)`: `h(x) = 23² k` with `k ≡ 16`
      set k : ℤ_[23] := xZ ^ 2 + (u23 - 4) * xZ + (u23 ^ 2 - 4 * u23 - 144) with hk_def
      have hkres : PadicInt.toZMod k = 16 := by
        rw [hk_def]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hres, toZMod_u23]
        decide
      have hk0 : (k : ℚ_[23]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero23 (by rw [hkres]; decide)
      have hkcoe : (k : ℚ_[23]) = (xZ : ℚ_[23]) ^ 2 + (u - 4) * (xZ : ℚ_[23]) +
          (u ^ 2 - 4 * u - 144) := by
        rw [hk_def]
        push_cast
        rfl
      have hh : x ^ 2 + (e23 - 92) * x + (e23 ^ 2 - 92 * e23 - 76176) = 529 * (k : ℚ_[23]) := by
        rw [hkcoe, hx23, he]
        ring
      rw [hh] at hfact
      refine Or.inr ⟨y / (23 * (k : ℚ_[23])), k, ?_, Or.inr hkres⟩
      field_simp
      linear_combination -hfact
    · -- `x ≢ e (mod 23²)`: `v(x − e) = 1`
      left
      have hres' : PadicInt.toZMod (xZ - u23) ≠ 0 := by
        rw [map_sub, toZMod_u23, sub_ne_zero]
        exact hres
      have h := valuation_coe_eq_zero_of_toZMod_ne_zero23 hres'
      have h0 := coe_ne_zero_of_toZMod_ne_zero23 hres'
      rw [PadicInt.coe_sub] at h h0
      rw [show x - e23 = 23 * ((xZ : ℚ_[23]) - u) by rw [hx23, he]; ring,
        Padic.valuation_mul h23 h0, h, valuation_twentythree]
      exact odd_one
  · -- `v(x) ≤ 0`: `h(x) = x² t₀` with `t₀ ≡ 1`
    have hx1 : 23⁻¹ < ‖x‖ := by
      rw [not_le, norm_div, norm_twentythree, div_inv_eq_mul] at hxn
      rw [inv_lt_iff_one_lt_mul₀' (by norm_num)]
      linarith
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx1
      norm_num at hx1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu1 : ‖u‖ ≤ 1 := PadicInt.norm_le_one u23
    have ha : ‖e23 - 92‖ ≤ 23⁻¹ := by
      have hc : ‖u - 4‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u23 - 4)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_sub]
        rfl
      rw [show e23 - 92 = 23 * (u - 4) by rw [he]; ring, norm_mul, norm_twentythree]
      calc 23⁻¹ * ‖u - 4‖ ≤ 23⁻¹ * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 23⁻¹ := mul_one _
    have hb : ‖e23 ^ 2 - 92 * e23 - 76176‖ ≤ 23⁻¹ ^ 2 := by
      have hc : ‖u ^ 2 - 4 * u - 144‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u23 ^ 2 - 4 * u23 - 144)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
        rfl
      rw [show e23 ^ 2 - 92 * e23 - 76176 = 23 ^ 2 * (u ^ 2 - 4 * u - 144) by rw [he]; ring,
        norm_mul, norm_pow, norm_twentythree]
      calc 23⁻¹ ^ 2 * ‖u ^ 2 - 4 * u - 144‖ ≤ 23⁻¹ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 23⁻¹ ^ 2 := mul_one _
    set δ : ℚ_[23] := (e23 - 92) / x + (e23 ^ 2 - 92 * e23 - 76176) / x ^ 2 with hδ
    have hδ1 : ‖δ‖ < 1 := by
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ ?_)
      · rw [norm_div, div_lt_one hxpos]
        linarith
      · rw [norm_div, norm_pow, div_lt_one (by positivity)]
        calc ‖e23 ^ 2 - 92 * e23 - 76176‖ ≤ 23⁻¹ ^ 2 := hb
          _ < ‖x‖ ^ 2 := by gcongr
    have ht1 : ‖1 + δ‖ ≤ 1 := by
      refine (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_one]) hδ1.le)
    let t₀ : ℤ_[23] := ⟨1 + δ, ht1⟩
    have ht₀ : (t₀ : ℚ_[23]) = 1 + δ := rfl
    have ht₀res : PadicInt.toZMod t₀ = 1 := by
      have h0 : PadicInt.toZMod (t₀ - 1) = 0 := by
        rw [toZMod_eq_zero_iff_norm_lt_one23, PadicInt.norm_def, PadicInt.coe_sub, ht₀,
          PadicInt.coe_one, add_sub_cancel_left]
        exact hδ1
      rwa [map_sub, map_one, sub_eq_zero] at h0
    have ht0 : (t₀ : ℚ_[23]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero23 (by rw [ht₀res]; decide)
    have hh : x ^ 2 + (e23 - 92) * x + (e23 ^ 2 - 92 * e23 - 76176) = x ^ 2 * (t₀ : ℚ_[23]) := by
      rw [ht₀, hδ]
      field_simp
      ring
    rw [hh] at hfact
    refine Or.inr ⟨y / (x * (t₀ : ℚ_[23])), t₀, ?_, Or.inl ht₀res⟩
    field_simp
    linear_combination -hfact

/-- At the 2-torsion point `x = e`, the Kummer image `f'(e) = 23² g'(u)`, `g'(u) ≡ 16`, is good. -/
theorem goodAt23_deriv_e23 : GoodAt23 (3 * e23 ^ 2 - 184 * e23 - 76176) := by
  refine Or.inr ⟨23, 3 * u23 ^ 2 - 8 * u23 - 144, ?_, Or.inr ?_⟩
  · have hcoe : ((3 * u23 ^ 2 - 8 * u23 - 144 : ℤ_[23]) : ℚ_[23]) =
        3 * (u23 : ℚ_[23]) ^ 2 - 8 * (u23 : ℚ_[23]) - 144 := by
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
      rfl
    rw [hcoe, e23]
    ring
  · simp only [map_sub, map_mul, map_pow, map_ofNat, toZMod_u23]
    decide

end TwentyThree

/-! ### 3. The local condition at `ℚ₂₃` -/

section Local23

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance factPrime23_2 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- The place `23` of `ℚ`. -/
noncomputable def placeTwentyThree : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨23, by norm_num⟩

/-- The `ℚ`-algebra equivalence `placeTwentyThree.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[23]`. -/
noncomputable def completionTwentyThreeEquiv :
    placeTwentyThree.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[23] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨23, by norm_num⟩).symm.toAlgEquiv

/-- Evaluation of `(W ⁄ ℚ₂₃).A` at `e`, composed with `completionTwentyThreeEquiv`. -/
noncomputable def evE23 :
    (modelW.baseChange (placeTwentyThree.adicCompletion ℚ)).toAffine.A →+* ℚ_[23] :=
  AdjoinRoot.lift completionTwentyThreeEquiv.toRingHom e23 (by
    have hmap : (modelW.baseChange (placeTwentyThree.adicCompletion ℚ)).toAffine.f.map
        completionTwentyThreeEquiv.toRingHom =
        (modelW.baseChange ℚ_[23]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, baseChange_f, f_modelW]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    simp only [map_neg, map_ofNat]
    linear_combination e23_eq)

theorem evE23_comp_mapA (p : modelW.toAffine.f.Factors) :
    evE23.comp (modelW.toAffine.mapA (placeTwentyThree.adicCompletion ℚ)) =
      (ev23 p).comp (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f p).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : modelW.toAffine.mapA (placeTwentyThree.adicCompletion ℚ)
        (AdjoinRoot.root modelW.toAffine.f) =
        AdjoinRoot.root (modelW.baseChange (placeTwentyThree.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
        (AdjoinRoot.root modelW.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evE23, AdjoinRoot.lift_root, ev23_root]

open scoped Classical in
/-- **The local claim at 23**: for every class in the local image at `ℚ₂₃`, the
`ℚ₂₃`-component `ev₂₃` of the Kummer image is good. -/
theorem goodAt23_ev23_of_localCondition (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeTwentyThree.adicCompletion ℚ)) :
    GoodAt23 (ev23 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A))) := by
  let L := placeTwentyThree.adicCompletion ℚ
  let E := completionTwentyThreeEquiv
  have hev : ev23 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A)) =
      evE23 (modelW.toAffine.mapA L (u : modelW.toAffine.A)) :=
    (RingHom.congr_fun (evE23_comp_mapA p) (u : modelW.toAffine.A)).symm
  rw [hev]
  rw [mem_localCondition_iff, localRes_mk] at hu
  obtain ⟨P, hP⟩ := hu
  have hP' : (modelW.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      (QuotientGroup.mk (Units.map (modelW.toAffine.mapA L).toMonoidHom u) :
        (modelW.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  have good_of_eq : ∀ {a : (modelW.baseChange L).toAffine.Aˣ},
      (QuotientGroup.mk a : (modelW.baseChange L).toAffine.M) =
        (QuotientGroup.mk (Units.map (modelW.toAffine.mapA L).toMonoidHom u) :
          (modelW.baseChange L).toAffine.M) →
      GoodAt23 (evE23 (a : (modelW.baseChange L).toAffine.A)) →
      GoodAt23 (evE23 (modelW.toAffine.mapA L (u : modelW.toAffine.A))) := by
    intro a ha hs
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (modelW.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (modelW.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evE23 (x : (modelW.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow] at hv
    have hz0 : evE23 (z : (modelW.baseChange L).toAffine.A) ≠ 0 := (z.isUnit.map evE23).ne_zero
    rw [hv]
    exact goodAt23_mul_sq hs hz0
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    refine good_of_eq hP' ?_
    rw [Units.val_one, map_one]
    exact goodAt23_one
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[23] := E x
    set y' : ℚ_[23] := E y
    have hevalf : E ((modelW.baseChange L).toAffine.f.eval x) =
        x' ^ 3 - 92 * x' ^ 2 - 76176 * x' + 11485648 := by
      rw [baseChange_f, f_modelW]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [E.commutes, E.commutes, E.commutes]
      simp only [map_neg, map_ofNat]
      ring
    have heq' : y' ^ 2 = x' ^ 3 - 92 * x' ^ 2 - 76176 * x' + 11485648 := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg E heqL
      rw [hevalf, map_pow] at h1
      exact h1.symm
    have hev_mk : ∀ q : L[X],
        evE23 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f q) =
          (q.map E.toRingHom).eval e23 := fun q => by
      rw [evE23, AdjoinRoot.lift_mk, Polynomial.eval_map]
    have hC : evE23 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f (C x)) = x' := by
      rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]
      rfl
    have hX : evE23 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f X) = e23 := by
      rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
    by_cases hfx : (modelW.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine good_of_eq hP' ?_
      have hfx' : x' ^ 3 - 92 * x' ^ 2 - 76176 * x' + 11485648 = 0 := by
        rw [← hevalf, hfx, map_zero]
      have hfc : evE23 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f
            ((modelW.baseChange L).toAffine.fCofactor x)) =
          e23 ^ 2 + (x' + -92) * e23 + (x' ^ 2 + -92 * x' + -76176) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : E.toRingHom (modelW.baseChange L).toAffine.a₂ = -92 := by
          change E (algebraMap ℚ L (-92)) = -92
          rw [E.commutes]
          norm_num
        have ha4 : E.toRingHom (modelW.baseChange L).toAffine.a₄ = -76176 := by
          change E (algebraMap ℚ L (-76176)) = -76176
          rw [E.commutes]
          norm_num
        have hx : E.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evE23, map_sub evE23, hC, hX, hfc]
      by_cases hxe : x' = e23
      · -- `x = e`: the value is `f'(e)`
        rw [hxe, show e23 - e23 + (e23 ^ 2 + (e23 + -92) * e23 + (e23 ^ 2 + -92 * e23 + -76176)) =
            3 * e23 ^ 2 - 184 * e23 - 76176 by ring]
        exact goodAt23_deriv_e23
      · -- another root: the cofactor vanishes and the value is `x − e`
        have hh : x' ^ 2 + (e23 - 92) * x' + (e23 ^ 2 - 92 * e23 - 76176) = 0 := by
          have hprod : (x' - e23) * (x' ^ 2 + (e23 - 92) * x' +
              (e23 ^ 2 - 92 * e23 - 76176)) = 0 := by
            linear_combination hfx' - e23_eq
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxe)
        have h := goodAt23_sub_e23 heq' hxe
        convert h using 1
        linear_combination hh
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine good_of_eq hP' ?_
      rw [IsUnit.unit_spec, map_sub, map_sub evE23, hC, hX]
      have hxe : x' ≠ e23 := by
        intro h
        apply hfx
        apply E.injective
        rw [hevalf, map_zero, h]
        exact e23_eq
      exact goodAt23_sub_e23 heq' hxe

open scoped Classical in
/-- **The class of `θ + 1` fails the local condition at 23**: a unit of `A` whose component is
`(θ + 1) z²` has `ev₂₃`-component `(θ₂₃ + 1) ev₂₃(z)²`, which is not good. -/
theorem false_of_localCondition_of_projFactor_eq (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeTwentyThree.adicCompletion ℚ))
    {z : AdjoinRoot (p : ℚ[X])} (hz : z ≠ 0)
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
      (u : modelW.toAffine.A) = ((thetaW p : AdjoinRoot (p : ℚ[X])) + 1) * z ^ 2) : False := by
  have hg := goodAt23_ev23_of_localCondition p hu
  rw [h, map_mul, map_add, map_one, map_pow, ev23_thetaW] at hg
  have hz' : ev23 p z ≠ 0 := (map_ne_zero (ev23 p)).mpr hz
  have hg' := goodAt23_mul_sq hg (inv_ne_zero hz')
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz', one_pow, mul_one] at hg'
  exact not_goodAt23_theta23_add_one hg'

end Local23

end TauTrack.RankTwoTwist.Descent
