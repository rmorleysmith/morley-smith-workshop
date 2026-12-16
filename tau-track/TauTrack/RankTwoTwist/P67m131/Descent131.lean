/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P67m131.DescentModel

/-!
# The 2-descent for `E = 67a1 ⊗ χ₋₁₃₁`: the local condition at 131

`E` has additive, potentially good reduction at 131 (`131² ∥ N`), and `f ≡ X³ (mod 131)`: with
`X = 131 U`, `f(131U) = 131³ g(U)`, `g = U³ − 4U² − 192U + 1328 ≡ (U − 5)(U − 7)(U − 123)`. Hensel's
lemma gives the root `θ₁₃₁ ≡ 77 (mod 131)` of `X³ − X² − 3X + 5` in `ℤ₁₃₁` (`theta131`), hence the
root `e = 131 u` of `f` with `u = −2(θ₁₃₁² − 3θ₁₃₁ − 2) ≡ 5` (`u131`), and the embedding
`ev₁₃₁ : K → ℚ₁₃₁`, `T ↦ e`, `θ ↦ θ₁₃₁`: the completion at the prime `(θ² + 3θ − 3)` above 131.

Call `z ∈ ℚ₁₃₁ˣ` *good* (`GoodAt131`) if `v(z)` is odd or `z = s² t` with `t ∈ ℤ₁₃₁`,
`t ≡ 1` or `105 (mod 131)`. Good elements are stable under nonzero squares (`goodAt131_mul_sq`).

* `goodAt131_sub_e131`: for every `(x, y) ∈ W(ℚ₁₃₁)` with `x ≠ e`, `x − e` is good. If
  `v(x) ≤ 0`, `h(x) = x² t₀` with `t₀ ≡ 1`, and `x − e = (y / x t₀)² t₀`; if `x = 131U` with
  `U ≡ 5`, `h(x) = 131² k` with `k ≡ g'(5) ≡ 105`, and `x − e = (y / 131k)² k`; otherwise `x − e`
  has valuation 1.
* `goodAt131_ev131_of_localCondition`: the `ev₁₃₁`-component of every class in the local image at
  131 is good (at `x = e` the Kummer image is `f'(e) = 131² g'(u)`, `g'(u) ≡ 105`).
* `not_goodAt131_theta131_add_two`: `θ₁₃₁ + 2 ≡ 79` is a unit, and neither `79` nor `79/105` is a
  square modulo 131, so it is not good. Hence `false_of_localCondition_of_projFactor_eq`: **the
  class of the unit `θ + 2` of norm 1 does not satisfy the local condition at 131**.

The pattern of the local computation is that of `TwistFamily.ShaTwo19`, § 7, and of
`RankTwoTwist/P67m131`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open scoped NumberField

namespace TauTrack.RankTwoTwist.P67m131.Descent

/-! ### 1. The 131-adic root `θ₁₃₁ ≡ 77` and the embedding `ev₁₃₁ : K → ℚ₁₃₁` -/

section OneThirtyOne

local instance factPrime131_1 : Fact (Nat.Prime 131) := ⟨by norm_num⟩

theorem toZMod_eq_zero_iff_norm_lt_one131 (x : ℤ_[131]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one131 (x : ℤ_[131]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one131]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

theorem valuation_eq_zero_of_norm_eq_one131 {a : ℚ_[131]} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  rw [Padic.norm_eq_zpow_neg_valuation ha] at h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((131 : ℕ) : ℝ)) (by norm_num)
    (h.trans (zpow_zero _).symm)
  simpa using this

/-- A 131-adic integer with nonzero residue has valuation 0. -/
theorem valuation_coe_eq_zero_of_toZMod_ne_zero131 {x : ℤ_[131]} (h : PadicInt.toZMod x ≠ 0) :
    Padic.valuation (x : ℚ_[131]) = 0 :=
  valuation_eq_zero_of_norm_eq_one131 ((toZMod_ne_zero_iff_norm_eq_one131 x).mp h)

theorem coe_ne_zero_of_toZMod_ne_zero131 {x : ℤ_[131]} (h : PadicInt.toZMod x ≠ 0) :
    (x : ℚ_[131]) ≠ 0 := by
  have hn := (toZMod_ne_zero_iff_norm_eq_one131 x).mp h
  intro h0
  rw [PadicInt.norm_def, h0, norm_zero] at hn
  norm_num at hn

theorem valuation_onethirtyone : Padic.valuation (131 : ℚ_[131]) = 1 := by
  have h := Padic.valuation_p (p := 131)
  rwa [Nat.cast_ofNat] at h

theorem norm_onethirtyone : ‖(131 : ℚ_[131])‖ = 131⁻¹ := by
  have h := Padic.norm_p (p := 131)
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- `θ₁₃₁ ∈ ℤ₁₃₁`: the simple root of `X³ − X² − 3X + 5` congruent to 77 (Hensel). -/
theorem exists_theta131 :
    ∃ z : ℤ_[131], z ^ 3 - z ^ 2 - 3 * z + 5 = 0 ∧ PadicInt.toZMod z = 77 := by
  let F : Polynomial ℤ_[131] := X ^ 3 - X ^ 2 - 3 * X + 5
  have hFa : ‖F.aeval (77 : ℤ_[131])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one131 _).mp ?_
    simp only [F, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (77 : ℤ_[131]) = 17630 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (77 : ℤ_[131])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one131 _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (77 : ℤ_[131])‖ < ‖F.derivative.aeval (77 : ℤ_[131])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 77) = 0 := (toZMod_eq_zero_iff_norm_lt_one131 _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The root `θ₁₃₁ ∈ ℤ₁₃₁` of `X³ − X² − 3X + 5` with `θ₁₃₁ ≡ 77 (mod 131)`. -/
noncomputable def theta131 : ℤ_[131] := exists_theta131.choose

theorem theta131_eq : theta131 ^ 3 - theta131 ^ 2 - 3 * theta131 + 5 = 0 :=
  exists_theta131.choose_spec.1

theorem toZMod_theta131 : PadicInt.toZMod theta131 = 77 := exists_theta131.choose_spec.2

theorem coe_theta131_eq :
    (theta131 : ℚ_[131]) ^ 3 - (theta131 : ℚ_[131]) ^ 2 - 3 * (theta131 : ℚ_[131]) + 5 = 0 := by
  have h := congrArg ((↑) : ℤ_[131] → ℚ_[131]) theta131_eq
  push_cast at h
  exact h

/-- `u = −2(θ₁₃₁² − 3θ₁₃₁ − 2) ≡ 5`, the root of `g = U³ − 4U² − 192U + 1328`; `e = 131u`. -/
noncomputable def u131 : ℤ_[131] := -2 * (theta131 ^ 2 - 3 * theta131 - 2)

theorem u131_eq : u131 ^ 3 - 4 * u131 ^ 2 - 192 * u131 + 1328 = 0 := by
  unfold u131
  linear_combination (-8 * theta131 ^ 3 + 64 * theta131 ^ 2 - 144 * theta131 + 112) * theta131_eq

theorem toZMod_u131 : PadicInt.toZMod u131 = 5 := by
  unfold u131
  simp only [map_mul, map_neg, map_sub, map_pow, map_ofNat, toZMod_theta131]
  decide

theorem coe_u131 : (u131 : ℚ_[131]) =
    -2 * ((theta131 : ℚ_[131]) ^ 2 - 3 * (theta131 : ℚ_[131]) - 2) := by
  unfold u131
  push_cast
  rfl

theorem coe_u131_eq :
    (u131 : ℚ_[131]) ^ 3 - 4 * (u131 : ℚ_[131]) ^ 2 - 192 * (u131 : ℚ_[131]) + 1328 = 0 := by
  have h := congrArg ((↑) : ℤ_[131] → ℚ_[131]) u131_eq
  push_cast at h
  exact h

/-- The root `e = 131u` of `f` in `ℚ₁₃₁`. -/
noncomputable def e131 : ℚ_[131] := 131 * (u131 : ℚ_[131])

theorem e131_eq : e131 ^ 3 - 524 * e131 ^ 2 - 3294912 * e131 + 2985464848 = 0 := by
  unfold e131
  linear_combination 2248091 * coe_u131_eq

/-- The embedding `ev₁₃₁ : K → ℚ₁₃₁`, `T ↦ e`, of the field factor. -/
noncomputable def ev131 (p : modelW.toAffine.f.Factors) : AdjoinRoot (p : ℚ[X]) →+* ℚ_[131] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[131]) e131 (by
    rw [coe_factor_modelW p]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_neg, map_ofNat]
    linear_combination e131_eq)

theorem ev131_root (p : modelW.toAffine.f.Factors) :
    ev131 p (AdjoinRoot.root (p : ℚ[X])) = e131 :=
  AdjoinRoot.lift_root _

/-- `ev₁₃₁ θ = θ₁₃₁`. -/
theorem ev131_thetaW (p : modelW.toAffine.f.Factors) :
    ev131 p (thetaW p : AdjoinRoot (p : ℚ[X])) = (theta131 : ℚ_[131]) := by
  rw [coe_thetaW, map_div₀, map_sub, map_add, map_mul, map_pow, ev131_root]
  simp only [map_ofNat]
  rw [div_eq_iff (by norm_num), e131, coe_u131]
  linear_combination (68644 * (theta131 : ℚ_[131]) - 343220) * coe_theta131_eq

/-! ### 2. Good elements of `ℚ₁₃₁ˣ` -/

/-- `z` is *good* if its valuation is odd or it is `s² t` with `t ≡ 1` or `105 (mod 131)`. The
`ev₁₃₁`-components of the local image at 131 are good; `θ₁₃₁ + 2 ≡ 79` is not. -/
def GoodAt131 (z : ℚ_[131]) : Prop :=
  Odd (Padic.valuation z) ∨ ∃ s : ℚ_[131], ∃ t : ℤ_[131], z = s ^ 2 * t ∧
    (PadicInt.toZMod t = 1 ∨ PadicInt.toZMod t = 105)

theorem goodAt131_mul_sq {z w : ℚ_[131]} (hz : GoodAt131 z) (hw : w ≠ 0) :
    GoodAt131 (z * w ^ 2) := by
  rcases hz with h | ⟨s, t, rfl, ht⟩
  · left
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Padic.valuation_zero] at h
      exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
    rw [Padic.valuation_mul hz0 (pow_ne_zero 2 hw), Padic.valuation_pow]
    exact h.add_even ⟨Padic.valuation w, by push_cast; ring⟩
  · exact Or.inr ⟨s * w, t, by ring, ht⟩

theorem goodAt131_one : GoodAt131 1 :=
  Or.inr ⟨1, 1, by simp, Or.inl (map_one _)⟩

/-- **`θ₁₃₁ + 2 ≡ 79` is not good**: it is a unit, and neither 79 nor `79/105` is a square
modulo 131. -/
theorem not_goodAt131_theta131_add_two : ¬ GoodAt131 ((theta131 : ℚ_[131]) + 2) := by
  have hres : PadicInt.toZMod (theta131 + 2) = 79 := by
    simp only [map_add, map_ofNat, toZMod_theta131]
    decide
  have hc2 : ((theta131 + 2 : ℤ_[131]) : ℚ_[131]) = (theta131 : ℚ_[131]) + 2 := by
    rw [PadicInt.coe_add]
    rfl
  have hv := valuation_coe_eq_zero_of_toZMod_ne_zero131 (x := theta131 + 2) (by rw [hres]; decide)
  have hn := (toZMod_ne_zero_iff_norm_eq_one131 (theta131 + 2)).mp (by rw [hres]; decide)
  rw [hc2] at hv
  rw [PadicInt.norm_def, hc2] at hn
  rintro (h | ⟨s, t, hst, ht⟩)
  · rw [hv] at h
    exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
  · have ht0 : PadicInt.toZMod t ≠ 0 := by rcases ht with h | h <;> rw [h] <;> decide
    have htn := (toZMod_ne_zero_iff_norm_eq_one131 t).mp ht0
    rw [PadicInt.norm_def] at htn
    have hs : ‖s‖ = 1 := by
      have h := congrArg norm hst
      rw [hn, norm_mul, norm_pow, htn, mul_one] at h
      nlinarith [norm_nonneg s]
    let sZ : ℤ_[131] := ⟨s, hs.le⟩
    have hZ : theta131 + 2 = sZ ^ 2 * t := by
      apply Subtype.ext
      rw [hc2, PadicInt.coe_mul, PadicInt.coe_pow]
      exact hst
    have h := congrArg PadicInt.toZMod hZ
    rw [hres, map_mul, map_pow] at h
    have key : ∀ a : ZMod 131, a ^ 2 * 1 ≠ 79 ∧ a ^ 2 * 105 ≠ 79 := by decide +kernel
    rcases ht with h' | h'
    · rw [h'] at h
      exact (key _).1 h.symm
    · rw [h'] at h
      exact (key _).2 h.symm

/-- **The local claim, on coordinates.** For `(x, y) ∈ W(ℚ₁₃₁)` with `x ≠ e`, `x − e` is good. -/
theorem goodAt131_sub_e131 {x y : ℚ_[131]}
    (hxy : y ^ 2 = x ^ 3 - 524 * x ^ 2 - 3294912 * x + 2985464848) (hx : x ≠ e131) :
    GoodAt131 (x - e131) := by
  set u : ℚ_[131] := (u131 : ℚ_[131]) with hu_def
  have he : e131 = 131 * u := rfl
  have hfact : y ^ 2 = (x - e131) *
      (x ^ 2 + (e131 - 524) * x + (e131 ^ 2 - 524 * e131 - 3294912)) := by
    rw [hxy]
    linear_combination e131_eq
  have hxe0 : x - e131 ≠ 0 := sub_ne_zero.mpr hx
  have h131 : (131 : ℚ_[131]) ≠ 0 := by norm_num
  by_cases hxn : ‖x / 131‖ ≤ 1
  · let xZ : ℤ_[131] := ⟨x / 131, hxn⟩
    have hxZ : (xZ : ℚ_[131]) = x / 131 := rfl
    have hx131 : x = 131 * (xZ : ℚ_[131]) := by rw [hxZ]; field_simp
    by_cases hres : PadicInt.toZMod xZ = 5
    · -- `x ≡ e (mod 131²)`: `h(x) = 131² k` with `k ≡ 105`
      set k : ℤ_[131] := xZ ^ 2 + (u131 - 4) * xZ + (u131 ^ 2 - 4 * u131 - 192) with hk_def
      have hkres : PadicInt.toZMod k = 105 := by
        rw [hk_def]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hres, toZMod_u131]
        decide
      have hk0 : (k : ℚ_[131]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero131 (by rw [hkres]; decide)
      have hkcoe : (k : ℚ_[131]) = (xZ : ℚ_[131]) ^ 2 + (u - 4) * (xZ : ℚ_[131]) +
          (u ^ 2 - 4 * u - 192) := by
        rw [hk_def]
        push_cast
        rfl
      have hh : x ^ 2 + (e131 - 524) * x + (e131 ^ 2 - 524 * e131 - 3294912) = 17161 * (k : ℚ_[131]) := by
        rw [hkcoe, hx131, he]
        ring
      rw [hh] at hfact
      refine Or.inr ⟨y / (131 * (k : ℚ_[131])), k, ?_, Or.inr hkres⟩
      field_simp
      linear_combination -hfact
    · -- `x ≢ e (mod 131²)`: `v(x − e) = 1`
      left
      have hres' : PadicInt.toZMod (xZ - u131) ≠ 0 := by
        rw [map_sub, toZMod_u131, sub_ne_zero]
        exact hres
      have h := valuation_coe_eq_zero_of_toZMod_ne_zero131 hres'
      have h0 := coe_ne_zero_of_toZMod_ne_zero131 hres'
      rw [PadicInt.coe_sub] at h h0
      rw [show x - e131 = 131 * ((xZ : ℚ_[131]) - u) by rw [hx131, he]; ring,
        Padic.valuation_mul h131 h0, h, valuation_onethirtyone]
      exact odd_one
  · -- `v(x) ≤ 0`: `h(x) = x² t₀` with `t₀ ≡ 1`
    have hx1 : 131⁻¹ < ‖x‖ := by
      rw [not_le, norm_div, norm_onethirtyone, div_inv_eq_mul] at hxn
      rw [inv_lt_iff_one_lt_mul₀' (by norm_num)]
      linarith
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx1
      norm_num at hx1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu1 : ‖u‖ ≤ 1 := PadicInt.norm_le_one u131
    have ha : ‖e131 - 524‖ ≤ 131⁻¹ := by
      have hc : ‖u - 4‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u131 - 4)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_sub]
        rfl
      rw [show e131 - 524 = 131 * (u - 4) by rw [he]; ring, norm_mul, norm_onethirtyone]
      calc 131⁻¹ * ‖u - 4‖ ≤ 131⁻¹ * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 131⁻¹ := mul_one _
    have hb : ‖e131 ^ 2 - 524 * e131 - 3294912‖ ≤ 131⁻¹ ^ 2 := by
      have hc : ‖u ^ 2 - 4 * u - 192‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u131 ^ 2 - 4 * u131 - 192)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
        rfl
      rw [show e131 ^ 2 - 524 * e131 - 3294912 = 131 ^ 2 * (u ^ 2 - 4 * u - 192) by rw [he]; ring,
        norm_mul, norm_pow, norm_onethirtyone]
      calc 131⁻¹ ^ 2 * ‖u ^ 2 - 4 * u - 192‖ ≤ 131⁻¹ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 131⁻¹ ^ 2 := mul_one _
    set δ : ℚ_[131] := (e131 - 524) / x + (e131 ^ 2 - 524 * e131 - 3294912) / x ^ 2 with hδ
    have hδ1 : ‖δ‖ < 1 := by
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ ?_)
      · rw [norm_div, div_lt_one hxpos]
        linarith
      · rw [norm_div, norm_pow, div_lt_one (by positivity)]
        calc ‖e131 ^ 2 - 524 * e131 - 3294912‖ ≤ 131⁻¹ ^ 2 := hb
          _ < ‖x‖ ^ 2 := by gcongr
    have ht1 : ‖1 + δ‖ ≤ 1 := by
      refine (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_one]) hδ1.le)
    let t₀ : ℤ_[131] := ⟨1 + δ, ht1⟩
    have ht₀ : (t₀ : ℚ_[131]) = 1 + δ := rfl
    have ht₀res : PadicInt.toZMod t₀ = 1 := by
      have h0 : PadicInt.toZMod (t₀ - 1) = 0 := by
        rw [toZMod_eq_zero_iff_norm_lt_one131, PadicInt.norm_def, PadicInt.coe_sub, ht₀,
          PadicInt.coe_one, add_sub_cancel_left]
        exact hδ1
      rwa [map_sub, map_one, sub_eq_zero] at h0
    have ht0 : (t₀ : ℚ_[131]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero131 (by rw [ht₀res]; decide)
    have hh : x ^ 2 + (e131 - 524) * x + (e131 ^ 2 - 524 * e131 - 3294912) = x ^ 2 * (t₀ : ℚ_[131]) := by
      rw [ht₀, hδ]
      field_simp
      ring
    rw [hh] at hfact
    refine Or.inr ⟨y / (x * (t₀ : ℚ_[131])), t₀, ?_, Or.inl ht₀res⟩
    field_simp
    linear_combination -hfact

/-- At the 2-torsion point `x = e`, the Kummer image `f'(e) = 131² g'(u)`, `g'(u) ≡ 105`, is good. -/
theorem goodAt131_deriv_e131 : GoodAt131 (3 * e131 ^ 2 - 1048 * e131 - 3294912) := by
  refine Or.inr ⟨131, 3 * u131 ^ 2 - 8 * u131 - 192, ?_, Or.inr ?_⟩
  · have hcoe : ((3 * u131 ^ 2 - 8 * u131 - 192 : ℤ_[131]) : ℚ_[131]) =
        3 * (u131 : ℚ_[131]) ^ 2 - 8 * (u131 : ℚ_[131]) - 192 := by
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
      rfl
    rw [hcoe, e131]
    ring
  · simp only [map_sub, map_mul, map_pow, map_ofNat, toZMod_u131]
    decide

end OneThirtyOne

/-! ### 3. The local condition at `ℚ₁₃₁` -/

section Local131

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance factPrime131_2 : Fact (Nat.Prime 131) := ⟨by norm_num⟩

/-- The place `131` of `ℚ`. -/
noncomputable def placeOneThirtyOne : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨131, by norm_num⟩

/-- The `ℚ`-algebra equivalence `placeOneThirtyOne.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[131]`. -/
noncomputable def completionOneThirtyOneEquiv :
    placeOneThirtyOne.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[131] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨131, by norm_num⟩).symm.toAlgEquiv

/-- Evaluation of `(W ⁄ ℚ₁₃₁).A` at `e`, composed with `completionOneThirtyOneEquiv`. -/
noncomputable def evE131 :
    (modelW.baseChange (placeOneThirtyOne.adicCompletion ℚ)).toAffine.A →+* ℚ_[131] :=
  AdjoinRoot.lift completionOneThirtyOneEquiv.toRingHom e131 (by
    have hmap : (modelW.baseChange (placeOneThirtyOne.adicCompletion ℚ)).toAffine.f.map
        completionOneThirtyOneEquiv.toRingHom =
        (modelW.baseChange ℚ_[131]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, baseChange_f, f_modelW]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    simp only [map_neg, map_ofNat]
    linear_combination e131_eq)

theorem evE131_comp_mapA (p : modelW.toAffine.f.Factors) :
    evE131.comp (modelW.toAffine.mapA (placeOneThirtyOne.adicCompletion ℚ)) =
      (ev131 p).comp (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f p).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : modelW.toAffine.mapA (placeOneThirtyOne.adicCompletion ℚ)
        (AdjoinRoot.root modelW.toAffine.f) =
        AdjoinRoot.root (modelW.baseChange (placeOneThirtyOne.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
        (AdjoinRoot.root modelW.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evE131, AdjoinRoot.lift_root, ev131_root]

open scoped Classical in
/-- **The local claim at 131**: for every class in the local image at `ℚ₁₃₁`, the
`ℚ₁₃₁`-component `ev₁₃₁` of the Kummer image is good. -/
theorem goodAt131_ev131_of_localCondition (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeOneThirtyOne.adicCompletion ℚ)) :
    GoodAt131 (ev131 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A))) := by
  let L := placeOneThirtyOne.adicCompletion ℚ
  let E := completionOneThirtyOneEquiv
  have hev : ev131 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A)) =
      evE131 (modelW.toAffine.mapA L (u : modelW.toAffine.A)) :=
    (RingHom.congr_fun (evE131_comp_mapA p) (u : modelW.toAffine.A)).symm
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
      GoodAt131 (evE131 (a : (modelW.baseChange L).toAffine.A)) →
      GoodAt131 (evE131 (modelW.toAffine.mapA L (u : modelW.toAffine.A))) := by
    intro a ha hs
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (modelW.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (modelW.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evE131 (x : (modelW.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow] at hv
    have hz0 : evE131 (z : (modelW.baseChange L).toAffine.A) ≠ 0 := (z.isUnit.map evE131).ne_zero
    rw [hv]
    exact goodAt131_mul_sq hs hz0
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    refine good_of_eq hP' ?_
    rw [Units.val_one, map_one]
    exact goodAt131_one
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[131] := E x
    set y' : ℚ_[131] := E y
    have hevalf : E ((modelW.baseChange L).toAffine.f.eval x) =
        x' ^ 3 - 524 * x' ^ 2 - 3294912 * x' + 2985464848 := by
      rw [baseChange_f, f_modelW]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [E.commutes, E.commutes, E.commutes]
      simp only [map_neg, map_ofNat]
      ring
    have heq' : y' ^ 2 = x' ^ 3 - 524 * x' ^ 2 - 3294912 * x' + 2985464848 := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg E heqL
      rw [hevalf, map_pow] at h1
      exact h1.symm
    have hev_mk : ∀ q : L[X],
        evE131 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f q) =
          (q.map E.toRingHom).eval e131 := fun q => by
      rw [evE131, AdjoinRoot.lift_mk, Polynomial.eval_map]
    have hC : evE131 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f (C x)) = x' := by
      rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]
      rfl
    have hX : evE131 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f X) = e131 := by
      rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
    by_cases hfx : (modelW.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine good_of_eq hP' ?_
      have hfx' : x' ^ 3 - 524 * x' ^ 2 - 3294912 * x' + 2985464848 = 0 := by
        rw [← hevalf, hfx, map_zero]
      have hfc : evE131 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f
            ((modelW.baseChange L).toAffine.fCofactor x)) =
          e131 ^ 2 + (x' + -524) * e131 + (x' ^ 2 + -524 * x' + -3294912) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : E.toRingHom (modelW.baseChange L).toAffine.a₂ = -524 := by
          change E (algebraMap ℚ L (-524)) = -524
          rw [E.commutes]
          norm_num
        have ha4 : E.toRingHom (modelW.baseChange L).toAffine.a₄ = -3294912 := by
          change E (algebraMap ℚ L (-3294912)) = -3294912
          rw [E.commutes]
          norm_num
        have hx : E.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evE131, map_sub evE131, hC, hX, hfc]
      by_cases hxe : x' = e131
      · -- `x = e`: the value is `f'(e)`
        rw [hxe, show e131 - e131 + (e131 ^ 2 + (e131 + -524) * e131 + (e131 ^ 2 + -524 * e131 + -3294912)) =
            3 * e131 ^ 2 - 1048 * e131 - 3294912 by ring]
        exact goodAt131_deriv_e131
      · -- another root: the cofactor vanishes and the value is `x − e`
        have hh : x' ^ 2 + (e131 - 524) * x' + (e131 ^ 2 - 524 * e131 - 3294912) = 0 := by
          have hprod : (x' - e131) * (x' ^ 2 + (e131 - 524) * x' +
              (e131 ^ 2 - 524 * e131 - 3294912)) = 0 := by
            linear_combination hfx' - e131_eq
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxe)
        have h := goodAt131_sub_e131 heq' hxe
        convert h using 1
        linear_combination hh
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine good_of_eq hP' ?_
      rw [IsUnit.unit_spec, map_sub, map_sub evE131, hC, hX]
      have hxe : x' ≠ e131 := by
        intro h
        apply hfx
        apply E.injective
        rw [hevalf, map_zero, h]
        exact e131_eq
      exact goodAt131_sub_e131 heq' hxe

open scoped Classical in
/-- **The class of `θ + 2` fails the local condition at 131**: a unit of `A` whose component is
`(θ + 2) z²` has `ev₁₃₁`-component `(θ₁₃₁ + 2) ev₁₃₁(z)²`, which is not good. -/
theorem false_of_localCondition_of_projFactor_eq (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeOneThirtyOne.adicCompletion ℚ))
    {z : AdjoinRoot (p : ℚ[X])} (hz : z ≠ 0)
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
      (u : modelW.toAffine.A) = ((thetaW p : AdjoinRoot (p : ℚ[X])) + 2) * z ^ 2) : False := by
  have hg := goodAt131_ev131_of_localCondition p hu
  rw [h, map_mul, map_add, map_ofNat, map_pow, ev131_thetaW] at hg
  have hz' : ev131 p z ≠ 0 := (map_ne_zero (ev131 p)).mpr hz
  have hg' := goodAt131_mul_sq hg (inv_ne_zero hz')
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz', one_pow, mul_one] at hg'
  exact not_goodAt131_theta131_add_two hg'

end Local131

end TauTrack.RankTwoTwist.P67m131.Descent
