/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P109m59.DescentModel

/-!
# The 2-descent for `E = 109a1 ⊗ χ₋₅₉`: the local condition at 59, at `θ ≡ 27`

The second completion at 59 used by the descent: the root `θ₅₉ ≡ 27 (mod 59)` of `X³ + X − 4`,
`u = −3θ₅₉² − 4θ₅₉ − 3 ≡ 3`, `e = 59u`, `ev₅₉ : K → ℚ₅₉` the completion at the prime
`(θ² − 3θ + 1)` above 59, and *good* elements (`GoodAt59`) as in `Descent59`, now with
`t ≡ 1` or `35 (mod 59)` (`k ≡ g'(3) ≡ 35`, a square modulo 59).

* `not_goodAt59_pi`: `π(θ₅₉) = θ₅₉² + θ₅₉ + 2 ≡ 50` is a unit and not a square modulo 59.
* `not_goodAt59_piEta`: `(πη)(θ₅₉) = θ₅₉² + 3θ₅₉ − 6 ≡ 37` is a unit and not a square.
* Hence **the classes of `π = θ² + θ + 2` and of `πη = θ² + 3θ − 6` do not satisfy the local
  condition at 59** (`false_of_localCondition_of_projFactor_eq_pi`, `..._piEta`).

The declarations live in the namespace `Descent.PlaceB`, beside those of `Descent59`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open scoped NumberField

namespace TauTrack.RankTwoTwist.P109m59.Descent.PlaceB

/-! ### 1. The 59-adic root `θ₅₉ ≡ 27` and the embedding `ev₅₉ : K → ℚ₅₉` -/

section FiftyNine

local instance factPrime59_1 : Fact (Nat.Prime 59) := ⟨by norm_num⟩

theorem toZMod_eq_zero_iff_norm_lt_one59 (x : ℤ_[59]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one59 (x : ℤ_[59]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one59]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

theorem valuation_eq_zero_of_norm_eq_one59 {a : ℚ_[59]} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  rw [Padic.norm_eq_zpow_neg_valuation ha] at h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((59 : ℕ) : ℝ)) (by norm_num)
    (h.trans (zpow_zero _).symm)
  simpa using this

/-- A 59-adic integer with nonzero residue has valuation 0. -/
theorem valuation_coe_eq_zero_of_toZMod_ne_zero59 {x : ℤ_[59]} (h : PadicInt.toZMod x ≠ 0) :
    Padic.valuation (x : ℚ_[59]) = 0 :=
  valuation_eq_zero_of_norm_eq_one59 ((toZMod_ne_zero_iff_norm_eq_one59 x).mp h)

theorem coe_ne_zero_of_toZMod_ne_zero59 {x : ℤ_[59]} (h : PadicInt.toZMod x ≠ 0) :
    (x : ℚ_[59]) ≠ 0 := by
  have hn := (toZMod_ne_zero_iff_norm_eq_one59 x).mp h
  intro h0
  rw [PadicInt.norm_def, h0, norm_zero] at hn
  norm_num at hn

theorem valuation_fiftynine : Padic.valuation (59 : ℚ_[59]) = 1 := by
  have h := Padic.valuation_p (p := 59)
  rwa [Nat.cast_ofNat] at h

theorem norm_fiftynine : ‖(59 : ℚ_[59])‖ = 59⁻¹ := by
  have h := Padic.norm_p (p := 59)
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- `θ₅₉ ∈ ℤ₅₉`: the simple root of `X³ + X − 4` congruent to 27 (Hensel). -/
theorem exists_theta59 :
    ∃ z : ℤ_[59], z ^ 3 + z - 4 = 0 ∧ PadicInt.toZMod z = 27 := by
  let F : Polynomial ℤ_[59] := X ^ 3 + X - 4
  have hFa : ‖F.aeval (27 : ℤ_[59])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one59 _).mp ?_
    simp only [F, map_add, map_sub, map_pow, aeval_X, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (27 : ℤ_[59]) = 2188 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (27 : ℤ_[59])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one59 _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (27 : ℤ_[59])‖ < ‖F.derivative.aeval (27 : ℤ_[59])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_sub, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 27) = 0 := (toZMod_eq_zero_iff_norm_lt_one59 _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The root `θ₅₉ ∈ ℤ₅₉` of `X³ + X − 4` with `θ₅₉ ≡ 27 (mod 59)`. -/
noncomputable def theta59 : ℤ_[59] := exists_theta59.choose

theorem theta59_eq : theta59 ^ 3 + theta59 - 4 = 0 :=
  exists_theta59.choose_spec.1

theorem toZMod_theta59 : PadicInt.toZMod theta59 = 27 := exists_theta59.choose_spec.2

theorem coe_theta59_eq :
    (theta59 : ℚ_[59]) ^ 3 + (theta59 : ℚ_[59]) - 4 = 0 := by
  have h := congrArg ((↑) : ℤ_[59] → ℚ_[59]) theta59_eq
  push_cast at h
  exact h

/-- `u = −3θ₅₉² − 4θ₅₉ − 3 ≡ 3`, the root of `g = U³ + 3U² − 128U + 448`; `e = 59u`. -/
noncomputable def u59 : ℤ_[59] := -3 * theta59 ^ 2 - 4 * theta59 - 3

theorem u59_eq : u59 ^ 3 + 3 * u59 ^ 2 - 128 * u59 + 448 = 0 := by
  unfold u59
  linear_combination (-27 * theta59 ^ 3 - 108 * theta59 ^ 2 - 171 * theta59 - 208) * theta59_eq

theorem toZMod_u59 : PadicInt.toZMod u59 = 3 := by
  unfold u59
  simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat, toZMod_theta59]
  decide

theorem coe_u59 : (u59 : ℚ_[59]) =
    -3 * (theta59 : ℚ_[59]) ^ 2 - 4 * (theta59 : ℚ_[59]) - 3 := by
  unfold u59
  push_cast
  rfl

theorem coe_u59_eq :
    (u59 : ℚ_[59]) ^ 3 + 3 * (u59 : ℚ_[59]) ^ 2 - 128 * (u59 : ℚ_[59]) + 448 = 0 := by
  have h := congrArg ((↑) : ℤ_[59] → ℚ_[59]) u59_eq
  push_cast at h
  exact h

/-- The root `e = 59u` of `f` in `ℚ₅₉`. -/
noncomputable def e59 : ℚ_[59] := 59 * (u59 : ℚ_[59])

theorem e59_eq : e59 ^ 3 + 177 * e59 ^ 2 - 445568 * e59 + 92009792 = 0 := by
  unfold e59
  linear_combination 205379 * coe_u59_eq

/-- The embedding `ev₅₉ : K → ℚ₅₉`, `T ↦ e`, of the field factor. -/
noncomputable def ev59 (p : modelW.toAffine.f.Factors) : AdjoinRoot (p : ℚ[X]) →+* ℚ_[59] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[59]) e59 (by
    rw [coe_factor_modelW p]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_neg, map_ofNat]
    linear_combination e59_eq)

theorem ev59_root (p : modelW.toAffine.f.Factors) :
    ev59 p (AdjoinRoot.root (p : ℚ[X])) = e59 :=
  AdjoinRoot.lift_root _

/-- `ev₅₉ θ = θ₅₉`. -/
theorem ev59_thetaW (p : modelW.toAffine.f.Factors) :
    ev59 p (thetaW p : AdjoinRoot (p : ℚ[X])) = (theta59 : ℚ_[59]) := by
  rw [coe_thetaW, map_div₀]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ev59_root]
  rw [div_eq_iff (by norm_num), e59, coe_u59]
  linear_combination (93987 * (theta59 : ℚ_[59]) + 250632) * coe_theta59_eq

/-! ### 2. Good elements of `ℚ₅₉ˣ` -/

/-- `z` is *good* if its valuation is odd or it is `s² t` with `t ≡ 1` or `35 (mod 59)`. The
`ev₅₉`-components of the local image at 59 are good. -/
def GoodAt59 (z : ℚ_[59]) : Prop :=
  Odd (Padic.valuation z) ∨ ∃ s : ℚ_[59], ∃ t : ℤ_[59], z = s ^ 2 * t ∧
    (PadicInt.toZMod t = 1 ∨ PadicInt.toZMod t = 35)

theorem goodAt59_mul_sq {z w : ℚ_[59]} (hz : GoodAt59 z) (hw : w ≠ 0) :
    GoodAt59 (z * w ^ 2) := by
  rcases hz with h | ⟨s, t, rfl, ht⟩
  · left
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Padic.valuation_zero] at h
      exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
    rw [Padic.valuation_mul hz0 (pow_ne_zero 2 hw), Padic.valuation_pow]
    exact h.add_even ⟨Padic.valuation w, by push_cast; ring⟩
  · exact Or.inr ⟨s * w, t, by ring, ht⟩

theorem goodAt59_one : GoodAt59 1 :=
  Or.inr ⟨1, 1, by simp, Or.inl (map_one _)⟩

/-- **`θ₅₉² + θ₅₉ + 2 ≡ 50` is not good**: it is a unit, and neither 50 nor `50/35` is a square
modulo 59. -/
theorem not_goodAt59_pi : ¬ GoodAt59 ((theta59 : ℚ_[59]) ^ 2 + (theta59 : ℚ_[59]) + 2) := by
  have hres : PadicInt.toZMod (theta59 ^ 2 + theta59 + 2) = 50 := by
    simp only [map_add, map_pow, map_ofNat, toZMod_theta59]
    decide
  have hc2 : ((theta59 ^ 2 + theta59 + 2 : ℤ_[59]) : ℚ_[59]) = (theta59 : ℚ_[59]) ^ 2 + (theta59 : ℚ_[59]) + 2 := by
    simp only [PadicInt.coe_add, PadicInt.coe_pow]
    rfl
  have hv := valuation_coe_eq_zero_of_toZMod_ne_zero59 (x := theta59 ^ 2 + theta59 + 2) (by rw [hres]; decide)
  have hn := (toZMod_ne_zero_iff_norm_eq_one59 (theta59 ^ 2 + theta59 + 2)).mp (by rw [hres]; decide)
  rw [hc2] at hv
  rw [PadicInt.norm_def, hc2] at hn
  rintro (h | ⟨s, t, hst, ht⟩)
  · rw [hv] at h
    exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
  · have ht0 : PadicInt.toZMod t ≠ 0 := by rcases ht with h | h <;> rw [h] <;> decide
    have htn := (toZMod_ne_zero_iff_norm_eq_one59 t).mp ht0
    rw [PadicInt.norm_def] at htn
    have hs : ‖s‖ = 1 := by
      have h := congrArg norm hst
      rw [hn, norm_mul, norm_pow, htn, mul_one] at h
      nlinarith [norm_nonneg s]
    let sZ : ℤ_[59] := ⟨s, hs.le⟩
    have hZ : theta59 ^ 2 + theta59 + 2 = sZ ^ 2 * t := by
      apply Subtype.ext
      rw [hc2, PadicInt.coe_mul, PadicInt.coe_pow]
      exact hst
    have h := congrArg PadicInt.toZMod hZ
    rw [hres, map_mul, map_pow] at h
    have key : ∀ a : ZMod 59, a ^ 2 * 1 ≠ 50 ∧ a ^ 2 * 35 ≠ 50 := by decide
    rcases ht with h' | h'
    · rw [h'] at h
      exact (key _).1 h.symm
    · rw [h'] at h
      exact (key _).2 h.symm

/-- **`θ₅₉² + 3θ₅₉ − 6 ≡ 37` is not good**: it is a unit, and neither 37 nor `37/35` is a square
modulo 59. -/
theorem not_goodAt59_piEta : ¬ GoodAt59 ((theta59 : ℚ_[59]) ^ 2 + 3 * (theta59 : ℚ_[59]) - 6) := by
  have hres : PadicInt.toZMod (theta59 ^ 2 + 3 * theta59 - 6) = 37 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_theta59]
    decide
  have hc2 : ((theta59 ^ 2 + 3 * theta59 - 6 : ℤ_[59]) : ℚ_[59]) = (theta59 : ℚ_[59]) ^ 2 + 3 * (theta59 : ℚ_[59]) - 6 := by
    simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
    rfl
  have hv := valuation_coe_eq_zero_of_toZMod_ne_zero59 (x := theta59 ^ 2 + 3 * theta59 - 6) (by rw [hres]; decide)
  have hn := (toZMod_ne_zero_iff_norm_eq_one59 (theta59 ^ 2 + 3 * theta59 - 6)).mp (by rw [hres]; decide)
  rw [hc2] at hv
  rw [PadicInt.norm_def, hc2] at hn
  rintro (h | ⟨s, t, hst, ht⟩)
  · rw [hv] at h
    exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
  · have ht0 : PadicInt.toZMod t ≠ 0 := by rcases ht with h | h <;> rw [h] <;> decide
    have htn := (toZMod_ne_zero_iff_norm_eq_one59 t).mp ht0
    rw [PadicInt.norm_def] at htn
    have hs : ‖s‖ = 1 := by
      have h := congrArg norm hst
      rw [hn, norm_mul, norm_pow, htn, mul_one] at h
      nlinarith [norm_nonneg s]
    let sZ : ℤ_[59] := ⟨s, hs.le⟩
    have hZ : theta59 ^ 2 + 3 * theta59 - 6 = sZ ^ 2 * t := by
      apply Subtype.ext
      rw [hc2, PadicInt.coe_mul, PadicInt.coe_pow]
      exact hst
    have h := congrArg PadicInt.toZMod hZ
    rw [hres, map_mul, map_pow] at h
    have key : ∀ a : ZMod 59, a ^ 2 * 1 ≠ 37 ∧ a ^ 2 * 35 ≠ 37 := by decide
    rcases ht with h' | h'
    · rw [h'] at h
      exact (key _).1 h.symm
    · rw [h'] at h
      exact (key _).2 h.symm

/-- **The local claim, on coordinates.** For `(x, y) ∈ W(ℚ₅₉)` with `x ≠ e`, `x − e` is good. -/
theorem goodAt59_sub_e59 {x y : ℚ_[59]}
    (hxy : y ^ 2 = x ^ 3 + 177 * x ^ 2 - 445568 * x + 92009792) (hx : x ≠ e59) :
    GoodAt59 (x - e59) := by
  set u : ℚ_[59] := (u59 : ℚ_[59]) with hu_def
  have he : e59 = 59 * u := rfl
  have hfact : y ^ 2 = (x - e59) *
      (x ^ 2 + (e59 + 177) * x + (e59 ^ 2 + 177 * e59 - 445568)) := by
    rw [hxy]
    linear_combination e59_eq
  have hxe0 : x - e59 ≠ 0 := sub_ne_zero.mpr hx
  have h59 : (59 : ℚ_[59]) ≠ 0 := by norm_num
  by_cases hxn : ‖x / 59‖ ≤ 1
  · let xZ : ℤ_[59] := ⟨x / 59, hxn⟩
    have hxZ : (xZ : ℚ_[59]) = x / 59 := rfl
    have hx59 : x = 59 * (xZ : ℚ_[59]) := by rw [hxZ]; field_simp
    by_cases hres : PadicInt.toZMod xZ = 3
    · -- `x ≡ e (mod 59²)`: `h(x) = 59² k` with `k ≡ 35`
      set k : ℤ_[59] := xZ ^ 2 + (u59 + 3) * xZ + (u59 ^ 2 + 3 * u59 - 128) with hk_def
      have hkres : PadicInt.toZMod k = 35 := by
        rw [hk_def]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hres, toZMod_u59]
        decide
      have hk0 : (k : ℚ_[59]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero59 (by rw [hkres]; decide)
      have hkcoe : (k : ℚ_[59]) = (xZ : ℚ_[59]) ^ 2 + (u + 3) * (xZ : ℚ_[59]) +
          (u ^ 2 + 3 * u - 128) := by
        rw [hk_def]
        push_cast
        rfl
      have hh : x ^ 2 + (e59 + 177) * x + (e59 ^ 2 + 177 * e59 - 445568) = 3481 * (k : ℚ_[59]) := by
        rw [hkcoe, hx59, he]
        ring
      rw [hh] at hfact
      refine Or.inr ⟨y / (59 * (k : ℚ_[59])), k, ?_, Or.inr hkres⟩
      field_simp
      linear_combination -hfact
    · -- `x ≢ e (mod 59²)`: `v(x − e) = 1`
      left
      have hres' : PadicInt.toZMod (xZ - u59) ≠ 0 := by
        rw [map_sub, toZMod_u59, sub_ne_zero]
        exact hres
      have h := valuation_coe_eq_zero_of_toZMod_ne_zero59 hres'
      have h0 := coe_ne_zero_of_toZMod_ne_zero59 hres'
      rw [PadicInt.coe_sub] at h h0
      rw [show x - e59 = 59 * ((xZ : ℚ_[59]) - u) by rw [hx59, he]; ring,
        Padic.valuation_mul h59 h0, h, valuation_fiftynine]
      exact odd_one
  · -- `v(x) ≤ 0`: `h(x) = x² t₀` with `t₀ ≡ 1`
    have hx1 : 59⁻¹ < ‖x‖ := by
      rw [not_le, norm_div, norm_fiftynine, div_inv_eq_mul] at hxn
      rw [inv_lt_iff_one_lt_mul₀' (by norm_num)]
      linarith
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx1
      norm_num at hx1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu1 : ‖u‖ ≤ 1 := PadicInt.norm_le_one u59
    have ha : ‖e59 + 177‖ ≤ 59⁻¹ := by
      have hc : ‖u + 3‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u59 + 3)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_add]
        rfl
      rw [show e59 + 177 = 59 * (u + 3) by rw [he]; ring, norm_mul, norm_fiftynine]
      calc 59⁻¹ * ‖u + 3‖ ≤ 59⁻¹ * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 59⁻¹ := mul_one _
    have hb : ‖e59 ^ 2 + 177 * e59 - 445568‖ ≤ 59⁻¹ ^ 2 := by
      have hc : ‖u ^ 2 + 3 * u - 128‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u59 ^ 2 + 3 * u59 - 128)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow]
        rfl
      rw [show e59 ^ 2 + 177 * e59 - 445568 = 59 ^ 2 * (u ^ 2 + 3 * u - 128) by rw [he]; ring,
        norm_mul, norm_pow, norm_fiftynine]
      calc 59⁻¹ ^ 2 * ‖u ^ 2 + 3 * u - 128‖ ≤ 59⁻¹ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 59⁻¹ ^ 2 := mul_one _
    set δ : ℚ_[59] := (e59 + 177) / x + (e59 ^ 2 + 177 * e59 - 445568) / x ^ 2 with hδ
    have hδ1 : ‖δ‖ < 1 := by
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ ?_)
      · rw [norm_div, div_lt_one hxpos]
        linarith
      · rw [norm_div, norm_pow, div_lt_one (by positivity)]
        calc ‖e59 ^ 2 + 177 * e59 - 445568‖ ≤ 59⁻¹ ^ 2 := hb
          _ < ‖x‖ ^ 2 := by gcongr
    have ht1 : ‖1 + δ‖ ≤ 1 := by
      refine (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_one]) hδ1.le)
    let t₀ : ℤ_[59] := ⟨1 + δ, ht1⟩
    have ht₀ : (t₀ : ℚ_[59]) = 1 + δ := rfl
    have ht₀res : PadicInt.toZMod t₀ = 1 := by
      have h0 : PadicInt.toZMod (t₀ - 1) = 0 := by
        rw [toZMod_eq_zero_iff_norm_lt_one59, PadicInt.norm_def, PadicInt.coe_sub, ht₀,
          PadicInt.coe_one, add_sub_cancel_left]
        exact hδ1
      rwa [map_sub, map_one, sub_eq_zero] at h0
    have ht0 : (t₀ : ℚ_[59]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero59 (by rw [ht₀res]; decide)
    have hh : x ^ 2 + (e59 + 177) * x + (e59 ^ 2 + 177 * e59 - 445568) = x ^ 2 * (t₀ : ℚ_[59]) := by
      rw [ht₀, hδ]
      field_simp
      ring
    rw [hh] at hfact
    refine Or.inr ⟨y / (x * (t₀ : ℚ_[59])), t₀, ?_, Or.inl ht₀res⟩
    field_simp
    linear_combination -hfact

/-- At the 2-torsion point `x = e`, the Kummer image `f'(e) = 59² g'(u)`, `g'(u) ≡ 35`, is good. -/
theorem goodAt59_deriv_e59 : GoodAt59 (3 * e59 ^ 2 + 354 * e59 - 445568) := by
  refine Or.inr ⟨59, 3 * u59 ^ 2 + 6 * u59 - 128, ?_, Or.inr ?_⟩
  · have hcoe : ((3 * u59 ^ 2 + 6 * u59 - 128 : ℤ_[59]) : ℚ_[59]) =
        3 * (u59 : ℚ_[59]) ^ 2 + 6 * (u59 : ℚ_[59]) - 128 := by
      simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow]
      rfl
    rw [hcoe, e59]
    ring
  · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_u59]
    decide

end FiftyNine

/-! ### 3. The local condition at `ℚ₅₉` -/

section Local59

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance factPrime59_2 : Fact (Nat.Prime 59) := ⟨by norm_num⟩

/-- The place `59` of `ℚ`. -/
noncomputable def placeFiftyNine : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨59, by norm_num⟩

/-- The `ℚ`-algebra equivalence `placeFiftyNine.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[59]`. -/
noncomputable def completionFiftyNineEquiv :
    placeFiftyNine.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[59] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨59, by norm_num⟩).symm.toAlgEquiv

/-- Evaluation of `(W ⁄ ℚ₅₉).A` at `e`, composed with `completionFiftyNineEquiv`. -/
noncomputable def evE59 :
    (modelW.baseChange (placeFiftyNine.adicCompletion ℚ)).toAffine.A →+* ℚ_[59] :=
  AdjoinRoot.lift completionFiftyNineEquiv.toRingHom e59 (by
    have hmap : (modelW.baseChange (placeFiftyNine.adicCompletion ℚ)).toAffine.f.map
        completionFiftyNineEquiv.toRingHom =
        (modelW.baseChange ℚ_[59]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, baseChange_f, f_modelW]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    simp only [map_neg, map_ofNat]
    linear_combination e59_eq)

theorem evE59_comp_mapA (p : modelW.toAffine.f.Factors) :
    evE59.comp (modelW.toAffine.mapA (placeFiftyNine.adicCompletion ℚ)) =
      (ev59 p).comp (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f p).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : modelW.toAffine.mapA (placeFiftyNine.adicCompletion ℚ)
        (AdjoinRoot.root modelW.toAffine.f) =
        AdjoinRoot.root (modelW.baseChange (placeFiftyNine.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
        (AdjoinRoot.root modelW.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evE59, AdjoinRoot.lift_root, ev59_root]

open scoped Classical in
/-- **The local claim at 59**: for every class in the local image at `ℚ₅₉`, the
`ℚ₅₉`-component `ev₅₉` of the Kummer image is good. -/
theorem goodAt59_ev59_of_localCondition (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeFiftyNine.adicCompletion ℚ)) :
    GoodAt59 (ev59 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A))) := by
  let L := placeFiftyNine.adicCompletion ℚ
  let E := completionFiftyNineEquiv
  have hev : ev59 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A)) =
      evE59 (modelW.toAffine.mapA L (u : modelW.toAffine.A)) :=
    (RingHom.congr_fun (evE59_comp_mapA p) (u : modelW.toAffine.A)).symm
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
      GoodAt59 (evE59 (a : (modelW.baseChange L).toAffine.A)) →
      GoodAt59 (evE59 (modelW.toAffine.mapA L (u : modelW.toAffine.A))) := by
    intro a ha hs
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (modelW.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (modelW.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evE59 (x : (modelW.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow] at hv
    have hz0 : evE59 (z : (modelW.baseChange L).toAffine.A) ≠ 0 := (z.isUnit.map evE59).ne_zero
    rw [hv]
    exact goodAt59_mul_sq hs hz0
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    refine good_of_eq hP' ?_
    rw [Units.val_one, map_one]
    exact goodAt59_one
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[59] := E x
    set y' : ℚ_[59] := E y
    have hevalf : E ((modelW.baseChange L).toAffine.f.eval x) =
        x' ^ 3 + 177 * x' ^ 2 - 445568 * x' + 92009792 := by
      rw [baseChange_f, f_modelW]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [E.commutes, E.commutes, E.commutes]
      simp only [map_neg, map_ofNat]
      ring
    have heq' : y' ^ 2 = x' ^ 3 + 177 * x' ^ 2 - 445568 * x' + 92009792 := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg E heqL
      rw [hevalf, map_pow] at h1
      exact h1.symm
    have hev_mk : ∀ q : L[X],
        evE59 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f q) =
          (q.map E.toRingHom).eval e59 := fun q => by
      rw [evE59, AdjoinRoot.lift_mk, Polynomial.eval_map]
    have hC : evE59 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f (C x)) = x' := by
      rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]
      rfl
    have hX : evE59 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f X) = e59 := by
      rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
    by_cases hfx : (modelW.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine good_of_eq hP' ?_
      have hfx' : x' ^ 3 + 177 * x' ^ 2 - 445568 * x' + 92009792 = 0 := by
        rw [← hevalf, hfx, map_zero]
      have hfc : evE59 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f
            ((modelW.baseChange L).toAffine.fCofactor x)) =
          e59 ^ 2 + (x' + 177) * e59 + (x' ^ 2 + 177 * x' + -445568) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : E.toRingHom (modelW.baseChange L).toAffine.a₂ = 177 := by
          change E (algebraMap ℚ L 177) = 177
          rw [E.commutes]
          norm_num
        have ha4 : E.toRingHom (modelW.baseChange L).toAffine.a₄ = -445568 := by
          change E (algebraMap ℚ L (-445568)) = -445568
          rw [E.commutes]
          norm_num
        have hx : E.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evE59, map_sub evE59, hC, hX, hfc]
      by_cases hxe : x' = e59
      · -- `x = e`: the value is `f'(e)`
        rw [hxe, show e59 - e59 + (e59 ^ 2 + (e59 + 177) * e59 + (e59 ^ 2 + 177 * e59 + -445568)) =
            3 * e59 ^ 2 + 354 * e59 - 445568 by ring]
        exact goodAt59_deriv_e59
      · -- another root: the cofactor vanishes and the value is `x − e`
        have hh : x' ^ 2 + (e59 + 177) * x' + (e59 ^ 2 + 177 * e59 - 445568) = 0 := by
          have hprod : (x' - e59) * (x' ^ 2 + (e59 + 177) * x' +
              (e59 ^ 2 + 177 * e59 - 445568)) = 0 := by
            linear_combination hfx' - e59_eq
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxe)
        have h := goodAt59_sub_e59 heq' hxe
        convert h using 1
        linear_combination hh
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine good_of_eq hP' ?_
      rw [IsUnit.unit_spec, map_sub, map_sub evE59, hC, hX]
      have hxe : x' ≠ e59 := by
        intro h
        apply hfx
        apply E.injective
        rw [hevalf, map_zero, h]
        exact e59_eq
      exact goodAt59_sub_e59 heq' hxe

open scoped Classical in
/-- **The class of `θ₅₉² + θ₅₉ + 2` fails the local condition at 59**: a unit of `A` whose component is
`(θ₅₉² + θ₅₉ + 2) z²` has `ev₅₉`-component `(θ₅₉² + θ₅₉ + 2)(θ₅₉) ev₅₉(z)²`, which is not good. -/
theorem false_of_localCondition_of_projFactor_eq_pi (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeFiftyNine.adicCompletion ℚ))
    {z : AdjoinRoot (p : ℚ[X])} (hz : z ≠ 0)
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
      (u : modelW.toAffine.A) = ((thetaW p : AdjoinRoot (p : ℚ[X])) ^ 2 + (thetaW p : AdjoinRoot (p : ℚ[X])) + 2) * z ^ 2) : False := by
  have hg := goodAt59_ev59_of_localCondition p hu
  rw [h] at hg
  simp only [map_mul, map_add, map_pow, map_ofNat, ev59_thetaW] at hg
  have hz' : ev59 p z ≠ 0 := (map_ne_zero (ev59 p)).mpr hz
  have hg' := goodAt59_mul_sq hg (inv_ne_zero hz')
  have hcancel : ∀ a : ℚ_[59], a * ev59 p z ^ 2 * (ev59 p z)⁻¹ ^ 2 = a := fun a ↦ by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz', one_pow, mul_one]
  rw [hcancel] at hg'
  exact not_goodAt59_pi hg'

open scoped Classical in
/-- **The class of `θ₅₉² + 3θ₅₉ − 6` fails the local condition at 59**: a unit of `A` whose component is
`(θ₅₉² + 3θ₅₉ − 6) z²` has `ev₅₉`-component `(θ₅₉² + 3θ₅₉ − 6)(θ₅₉) ev₅₉(z)²`, which is not good. -/
theorem false_of_localCondition_of_projFactor_eq_piEta (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeFiftyNine.adicCompletion ℚ))
    {z : AdjoinRoot (p : ℚ[X])} (hz : z ≠ 0)
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
      (u : modelW.toAffine.A) = ((thetaW p : AdjoinRoot (p : ℚ[X])) ^ 2 + 3 * (thetaW p : AdjoinRoot (p : ℚ[X])) - 6) * z ^ 2) : False := by
  have hg := goodAt59_ev59_of_localCondition p hu
  rw [h] at hg
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, ev59_thetaW] at hg
  have hz' : ev59 p z ≠ 0 := (map_ne_zero (ev59 p)).mpr hz
  have hg' := goodAt59_mul_sq hg (inv_ne_zero hz')
  have hcancel : ∀ a : ℚ_[59], a * ev59 p z ^ 2 * (ev59 p z)⁻¹ ^ 2 = a := fun a ↦ by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz', one_pow, mul_one]
  rw [hcancel] at hg'
  exact not_goodAt59_piEta hg'

end Local59

end TauTrack.RankTwoTwist.P109m59.Descent.PlaceB
