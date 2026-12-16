/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P11m47.DescentModel

/-!
# The 2-descent for `E = 11a1 ⊗ χ₋₄₇`: the local condition at 47

`E` has additive, potentially good reduction at 47 (`47² ∥ N`), and `f ≡ X³ (mod 47)`: with
`X = 47 U`, `f(47U) = 47³ g(U)`, `g = U³ + 4U² − 160U + 1264 ≡ (U − 4)(U − 8)(U − 31)`. Hensel's
lemma gives the root `θ₄₇ ≡ 22 (mod 47)` of `X³ − 2X² + 2` in `ℤ₄₇` (`theta47`), hence the
root `e = 47 u` of `f` with `u = −8θ₄₇² + 14θ₄₇ ≡ 8` (`u47`), and the embedding
`ev₄₇ : K → ℚ₄₇`, `T ↦ e`, `θ ↦ θ₄₇`: the completion at the prime `(−3θ² + 4θ + 1)` above 47.

Call `z ∈ ℚ₄₇ˣ` *good* (`GoodAt47`) if `v(z)` is odd or `z = s² t` with `t ∈ ℤ₄₇`,
`t ≡ 1` or `2 (mod 47)`. Good elements are stable under nonzero squares (`goodAt47_mul_sq`).

* `goodAt47_sub_e47`: for every `(x, y) ∈ W(ℚ₄₇)` with `x ≠ e`, `x − e` is good. If
  `v(x) ≤ 0`, `h(x) = x² t₀` with `t₀ ≡ 1`, and `x − e = (y / x t₀)² t₀`; if `x = 47U` with
  `U ≡ 8`, `h(x) = 47² k` with `k ≡ g'(8) ≡ 2`, and `x − e = (y / 47k)² k`; otherwise `x − e`
  has valuation 1.
* `goodAt47_ev47_of_localCondition`: the `ev₄₇`-component of every class in the local image at
  47 is good (at `x = e` the Kummer image is `f'(e) = 47² g'(u)`, `g'(u) ≡ 2`).
* `not_goodAt47_one_sub_theta47`: `1 − θ₄₇ ≡ 26` is a unit, and neither `26` nor `26/2 = 13` is
  a square modulo 47, so it is not good. Hence `false_of_localCondition_of_projFactor_eq`: **the
  class of the unit `1 − θ` of norm 1 does not satisfy the local condition at 47**.

The pattern of the local computation is that of `TwistFamily.ShaTwo19`, § 7, and of
`RankTwoTwist/P19m47`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open scoped NumberField

namespace TauTrack.RankTwoTwist.P11m47.Descent

/-! ### 1. The 47-adic root `θ₄₇ ≡ 22` and the embedding `ev₄₇ : K → ℚ₄₇` -/

section FortySeven

local instance factPrime47_1 : Fact (Nat.Prime 47) := ⟨by norm_num⟩

theorem toZMod_eq_zero_iff_norm_lt_one47 (x : ℤ_[47]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one47 (x : ℤ_[47]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one47]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

theorem valuation_eq_zero_of_norm_eq_one47 {a : ℚ_[47]} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  rw [Padic.norm_eq_zpow_neg_valuation ha] at h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((47 : ℕ) : ℝ)) (by norm_num)
    (h.trans (zpow_zero _).symm)
  simpa using this

/-- A 47-adic integer with nonzero residue has valuation 0. -/
theorem valuation_coe_eq_zero_of_toZMod_ne_zero47 {x : ℤ_[47]} (h : PadicInt.toZMod x ≠ 0) :
    Padic.valuation (x : ℚ_[47]) = 0 :=
  valuation_eq_zero_of_norm_eq_one47 ((toZMod_ne_zero_iff_norm_eq_one47 x).mp h)

theorem coe_ne_zero_of_toZMod_ne_zero47 {x : ℤ_[47]} (h : PadicInt.toZMod x ≠ 0) :
    (x : ℚ_[47]) ≠ 0 := by
  have hn := (toZMod_ne_zero_iff_norm_eq_one47 x).mp h
  intro h0
  rw [PadicInt.norm_def, h0, norm_zero] at hn
  norm_num at hn

theorem valuation_fortyseven : Padic.valuation (47 : ℚ_[47]) = 1 := by
  have h := Padic.valuation_p (p := 47)
  rwa [Nat.cast_ofNat] at h

theorem norm_fortyseven : ‖(47 : ℚ_[47])‖ = 47⁻¹ := by
  have h := Padic.norm_p (p := 47)
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- `θ₄₇ ∈ ℤ₄₇`: the simple root of `X³ − 2X² + 2` congruent to 22 (Hensel). -/
theorem exists_theta47 :
    ∃ z : ℤ_[47], z ^ 3 - 2 * z ^ 2 + 2 = 0 ∧ PadicInt.toZMod z = 22 := by
  let F : Polynomial ℤ_[47] := X ^ 3 - 2 * X ^ 2 + 2
  have hFa : ‖F.aeval (22 : ℤ_[47])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one47 _).mp ?_
    simp only [F, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (22 : ℤ_[47]) = 1364 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (22 : ℤ_[47])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one47 _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (22 : ℤ_[47])‖ < ‖F.derivative.aeval (22 : ℤ_[47])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 22) = 0 := (toZMod_eq_zero_iff_norm_lt_one47 _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The root `θ₄₇ ∈ ℤ₄₇` of `X³ − 2X² + 2` with `θ₄₇ ≡ 22 (mod 47)`. -/
noncomputable def theta47 : ℤ_[47] := exists_theta47.choose

theorem theta47_eq : theta47 ^ 3 - 2 * theta47 ^ 2 + 2 = 0 :=
  exists_theta47.choose_spec.1

theorem toZMod_theta47 : PadicInt.toZMod theta47 = 22 := exists_theta47.choose_spec.2

theorem coe_theta47_eq :
    (theta47 : ℚ_[47]) ^ 3 - 2 * (theta47 : ℚ_[47]) ^ 2 + 2 = 0 := by
  have h := congrArg ((↑) : ℤ_[47] → ℚ_[47]) theta47_eq
  push_cast at h
  exact h

/-- `u = −8θ₄₇² + 14θ₄₇ ≡ 8`, the root of `g = U³ + 4U² − 160U + 1264`; `e = 47u`. -/
noncomputable def u47 : ℤ_[47] := -8 * theta47 ^ 2 + 14 * theta47

theorem u47_eq : u47 ^ 3 + 4 * u47 ^ 2 - 160 * u47 + 1264 = 0 := by
  unfold u47
  linear_combination (-512 * theta47 ^ 3 + 1664 * theta47 ^ 2 - 1120 * theta47 + 632) * theta47_eq

theorem toZMod_u47 : PadicInt.toZMod u47 = 8 := by
  unfold u47
  simp only [map_add, map_mul, map_neg, map_pow, map_ofNat, toZMod_theta47]
  decide

theorem coe_u47 : (u47 : ℚ_[47]) =
    -8 * (theta47 : ℚ_[47]) ^ 2 + 14 * (theta47 : ℚ_[47]) := by
  unfold u47
  push_cast
  rfl

theorem coe_u47_eq :
    (u47 : ℚ_[47]) ^ 3 + 4 * (u47 : ℚ_[47]) ^ 2 - 160 * (u47 : ℚ_[47]) + 1264 = 0 := by
  have h := congrArg ((↑) : ℤ_[47] → ℚ_[47]) u47_eq
  push_cast at h
  exact h

/-- The root `e = 47u` of `f` in `ℚ₄₇`. -/
noncomputable def e47 : ℚ_[47] := 47 * (u47 : ℚ_[47])

theorem e47_eq : e47 ^ 3 + 188 * e47 ^ 2 - 353440 * e47 + 131232272 = 0 := by
  unfold e47
  linear_combination 103823 * coe_u47_eq

/-- The embedding `ev₄₇ : K → ℚ₄₇`, `T ↦ e`, of the field factor. -/
noncomputable def ev47 (p : modelW.toAffine.f.Factors) : AdjoinRoot (p : ℚ[X]) →+* ℚ_[47] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[47]) e47 (by
    rw [coe_factor_modelW p]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_neg, map_ofNat]
    linear_combination e47_eq)

theorem ev47_root (p : modelW.toAffine.f.Factors) :
    ev47 p (AdjoinRoot.root (p : ℚ[X])) = e47 :=
  AdjoinRoot.lift_root _

/-- `ev₄₇ θ = θ₄₇`. -/
theorem ev47_thetaW (p : modelW.toAffine.f.Factors) :
    ev47 p (thetaW p : AdjoinRoot (p : ℚ[X])) = (theta47 : ℚ_[47]) := by
  rw [coe_thetaW, map_div₀]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, ev47_root]
  rw [div_eq_iff (by norm_num), e47, coe_u47]
  linear_combination (-282752 * (theta47 : ℚ_[47]) + 424128) * coe_theta47_eq

/-! ### 2. Good elements of `ℚ₄₇ˣ` -/

/-- `z` is *good* if its valuation is odd or it is `s² t` with `t ≡ 1` or `2 (mod 47)`. The
`ev₄₇`-components of the local image at 47 are good; `1 − θ₄₇ ≡ 26` is not. -/
def GoodAt47 (z : ℚ_[47]) : Prop :=
  Odd (Padic.valuation z) ∨ ∃ s : ℚ_[47], ∃ t : ℤ_[47], z = s ^ 2 * t ∧
    (PadicInt.toZMod t = 1 ∨ PadicInt.toZMod t = 2)

theorem goodAt47_mul_sq {z w : ℚ_[47]} (hz : GoodAt47 z) (hw : w ≠ 0) :
    GoodAt47 (z * w ^ 2) := by
  rcases hz with h | ⟨s, t, rfl, ht⟩
  · left
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Padic.valuation_zero] at h
      exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
    rw [Padic.valuation_mul hz0 (pow_ne_zero 2 hw), Padic.valuation_pow]
    exact h.add_even ⟨Padic.valuation w, by push_cast; ring⟩
  · exact Or.inr ⟨s * w, t, by ring, ht⟩

theorem goodAt47_one : GoodAt47 1 :=
  Or.inr ⟨1, 1, by simp, Or.inl (map_one _)⟩

/-- **`1 − θ₄₇ ≡ 26` is not good**: it is a unit, and neither 26 nor `26/2` is a square modulo
47. -/
theorem not_goodAt47_one_sub_theta47 : ¬ GoodAt47 (1 - (theta47 : ℚ_[47])) := by
  have hres : PadicInt.toZMod (1 - theta47) = 26 := by
    simp only [map_sub, map_one, toZMod_theta47]
    decide
  have hc2 : ((1 - theta47 : ℤ_[47]) : ℚ_[47]) = 1 - (theta47 : ℚ_[47]) := by
    rw [PadicInt.coe_sub, PadicInt.coe_one]
  have hv := valuation_coe_eq_zero_of_toZMod_ne_zero47 (x := 1 - theta47) (by rw [hres]; decide)
  have hn := (toZMod_ne_zero_iff_norm_eq_one47 (1 - theta47)).mp (by rw [hres]; decide)
  rw [hc2] at hv
  rw [PadicInt.norm_def, hc2] at hn
  rintro (h | ⟨s, t, hst, ht⟩)
  · rw [hv] at h
    exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
  · have ht0 : PadicInt.toZMod t ≠ 0 := by rcases ht with h | h <;> rw [h] <;> decide
    have htn := (toZMod_ne_zero_iff_norm_eq_one47 t).mp ht0
    rw [PadicInt.norm_def] at htn
    have hs : ‖s‖ = 1 := by
      have h := congrArg norm hst
      rw [hn, norm_mul, norm_pow, htn, mul_one] at h
      nlinarith [norm_nonneg s]
    let sZ : ℤ_[47] := ⟨s, hs.le⟩
    have hZ : 1 - theta47 = sZ ^ 2 * t := by
      apply Subtype.ext
      rw [hc2, PadicInt.coe_mul, PadicInt.coe_pow]
      exact hst
    have h := congrArg PadicInt.toZMod hZ
    rw [hres, map_mul, map_pow] at h
    have key : ∀ a : ZMod 47, a ^ 2 * 1 ≠ 26 ∧ a ^ 2 * 2 ≠ 26 := by decide
    rcases ht with h' | h'
    · rw [h'] at h
      exact (key _).1 h.symm
    · rw [h'] at h
      exact (key _).2 h.symm

/-- **The local claim, on coordinates.** For `(x, y) ∈ W(ℚ₄₇)` with `x ≠ e`, `x − e` is good. -/
theorem goodAt47_sub_e47 {x y : ℚ_[47]}
    (hxy : y ^ 2 = x ^ 3 + 188 * x ^ 2 - 353440 * x + 131232272) (hx : x ≠ e47) :
    GoodAt47 (x - e47) := by
  set u : ℚ_[47] := (u47 : ℚ_[47]) with hu_def
  have he : e47 = 47 * u := rfl
  have hfact : y ^ 2 = (x - e47) *
      (x ^ 2 + (e47 + 188) * x + (e47 ^ 2 + 188 * e47 - 353440)) := by
    rw [hxy]
    linear_combination e47_eq
  have hxe0 : x - e47 ≠ 0 := sub_ne_zero.mpr hx
  have h47 : (47 : ℚ_[47]) ≠ 0 := by norm_num
  by_cases hxn : ‖x / 47‖ ≤ 1
  · let xZ : ℤ_[47] := ⟨x / 47, hxn⟩
    have hxZ : (xZ : ℚ_[47]) = x / 47 := rfl
    have hx47 : x = 47 * (xZ : ℚ_[47]) := by rw [hxZ]; field_simp
    by_cases hres : PadicInt.toZMod xZ = 8
    · -- `x ≡ e (mod 47²)`: `h(x) = 47² k` with `k ≡ 2`
      set k : ℤ_[47] := xZ ^ 2 + (u47 + 4) * xZ + (u47 ^ 2 + 4 * u47 - 160) with hk_def
      have hkres : PadicInt.toZMod k = 2 := by
        rw [hk_def]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hres, toZMod_u47]
        decide
      have hk0 : (k : ℚ_[47]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero47 (by rw [hkres]; decide)
      have hkcoe : (k : ℚ_[47]) = (xZ : ℚ_[47]) ^ 2 + (u + 4) * (xZ : ℚ_[47]) +
          (u ^ 2 + 4 * u - 160) := by
        rw [hk_def]
        push_cast
        rfl
      have hh : x ^ 2 + (e47 + 188) * x + (e47 ^ 2 + 188 * e47 - 353440) = 2209 * (k : ℚ_[47]) := by
        rw [hkcoe, hx47, he]
        ring
      rw [hh] at hfact
      refine Or.inr ⟨y / (47 * (k : ℚ_[47])), k, ?_, Or.inr hkres⟩
      field_simp
      linear_combination -hfact
    · -- `x ≢ e (mod 47²)`: `v(x − e) = 1`
      left
      have hres' : PadicInt.toZMod (xZ - u47) ≠ 0 := by
        rw [map_sub, toZMod_u47, sub_ne_zero]
        exact hres
      have h := valuation_coe_eq_zero_of_toZMod_ne_zero47 hres'
      have h0 := coe_ne_zero_of_toZMod_ne_zero47 hres'
      rw [PadicInt.coe_sub] at h h0
      rw [show x - e47 = 47 * ((xZ : ℚ_[47]) - u) by rw [hx47, he]; ring,
        Padic.valuation_mul h47 h0, h, valuation_fortyseven]
      exact odd_one
  · -- `v(x) ≤ 0`: `h(x) = x² t₀` with `t₀ ≡ 1`
    have hx1 : 47⁻¹ < ‖x‖ := by
      rw [not_le, norm_div, norm_fortyseven, div_inv_eq_mul] at hxn
      rw [inv_lt_iff_one_lt_mul₀' (by norm_num)]
      linarith
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx1
      norm_num at hx1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu1 : ‖u‖ ≤ 1 := PadicInt.norm_le_one u47
    have ha : ‖e47 + 188‖ ≤ 47⁻¹ := by
      have hc : ‖u + 4‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u47 + 4)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_add]
        rfl
      rw [show e47 + 188 = 47 * (u + 4) by rw [he]; ring, norm_mul, norm_fortyseven]
      calc 47⁻¹ * ‖u + 4‖ ≤ 47⁻¹ * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 47⁻¹ := mul_one _
    have hb : ‖e47 ^ 2 + 188 * e47 - 353440‖ ≤ 47⁻¹ ^ 2 := by
      have hc : ‖u ^ 2 + 4 * u - 160‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u47 ^ 2 + 4 * u47 - 160)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow]
        rfl
      rw [show e47 ^ 2 + 188 * e47 - 353440 = 47 ^ 2 * (u ^ 2 + 4 * u - 160) by rw [he]; ring,
        norm_mul, norm_pow, norm_fortyseven]
      calc 47⁻¹ ^ 2 * ‖u ^ 2 + 4 * u - 160‖ ≤ 47⁻¹ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 47⁻¹ ^ 2 := mul_one _
    set δ : ℚ_[47] := (e47 + 188) / x + (e47 ^ 2 + 188 * e47 - 353440) / x ^ 2 with hδ
    have hδ1 : ‖δ‖ < 1 := by
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ ?_)
      · rw [norm_div, div_lt_one hxpos]
        linarith
      · rw [norm_div, norm_pow, div_lt_one (by positivity)]
        calc ‖e47 ^ 2 + 188 * e47 - 353440‖ ≤ 47⁻¹ ^ 2 := hb
          _ < ‖x‖ ^ 2 := by gcongr
    have ht1 : ‖1 + δ‖ ≤ 1 := by
      refine (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_one]) hδ1.le)
    let t₀ : ℤ_[47] := ⟨1 + δ, ht1⟩
    have ht₀ : (t₀ : ℚ_[47]) = 1 + δ := rfl
    have ht₀res : PadicInt.toZMod t₀ = 1 := by
      have h0 : PadicInt.toZMod (t₀ - 1) = 0 := by
        rw [toZMod_eq_zero_iff_norm_lt_one47, PadicInt.norm_def, PadicInt.coe_sub, ht₀,
          PadicInt.coe_one, add_sub_cancel_left]
        exact hδ1
      rwa [map_sub, map_one, sub_eq_zero] at h0
    have ht0 : (t₀ : ℚ_[47]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero47 (by rw [ht₀res]; decide)
    have hh : x ^ 2 + (e47 + 188) * x + (e47 ^ 2 + 188 * e47 - 353440) = x ^ 2 * (t₀ : ℚ_[47]) := by
      rw [ht₀, hδ]
      field_simp
      ring
    rw [hh] at hfact
    refine Or.inr ⟨y / (x * (t₀ : ℚ_[47])), t₀, ?_, Or.inl ht₀res⟩
    field_simp
    linear_combination -hfact

/-- At the 2-torsion point `x = e`, the Kummer image `f'(e) = 47² g'(u)`, `g'(u) ≡ 2`, is good. -/
theorem goodAt47_deriv_e47 : GoodAt47 (3 * e47 ^ 2 + 376 * e47 - 353440) := by
  refine Or.inr ⟨47, 3 * u47 ^ 2 + 8 * u47 - 160, ?_, Or.inr ?_⟩
  · have hcoe : ((3 * u47 ^ 2 + 8 * u47 - 160 : ℤ_[47]) : ℚ_[47]) =
        3 * (u47 : ℚ_[47]) ^ 2 + 8 * (u47 : ℚ_[47]) - 160 := by
      simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow]
      rfl
    rw [hcoe, e47]
    ring
  · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_u47]
    decide

end FortySeven

/-! ### 3. The local condition at `ℚ₄₇` -/

section Local47

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance factPrime47_2 : Fact (Nat.Prime 47) := ⟨by norm_num⟩

/-- The place `47` of `ℚ`. -/
noncomputable def placeFortySeven : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨47, by norm_num⟩

/-- The `ℚ`-algebra equivalence `placeFortySeven.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[47]`. -/
noncomputable def completionFortySevenEquiv :
    placeFortySeven.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[47] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨47, by norm_num⟩).symm.toAlgEquiv

/-- Evaluation of `(W ⁄ ℚ₄₇).A` at `e`, composed with `completionFortySevenEquiv`. -/
noncomputable def evE47 :
    (modelW.baseChange (placeFortySeven.adicCompletion ℚ)).toAffine.A →+* ℚ_[47] :=
  AdjoinRoot.lift completionFortySevenEquiv.toRingHom e47 (by
    have hmap : (modelW.baseChange (placeFortySeven.adicCompletion ℚ)).toAffine.f.map
        completionFortySevenEquiv.toRingHom =
        (modelW.baseChange ℚ_[47]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, baseChange_f, f_modelW]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    simp only [map_neg, map_ofNat]
    linear_combination e47_eq)

theorem evE47_comp_mapA (p : modelW.toAffine.f.Factors) :
    evE47.comp (modelW.toAffine.mapA (placeFortySeven.adicCompletion ℚ)) =
      (ev47 p).comp (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f p).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : modelW.toAffine.mapA (placeFortySeven.adicCompletion ℚ)
        (AdjoinRoot.root modelW.toAffine.f) =
        AdjoinRoot.root (modelW.baseChange (placeFortySeven.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
        (AdjoinRoot.root modelW.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evE47, AdjoinRoot.lift_root, ev47_root]

open scoped Classical in
/-- **The local claim at 47**: for every class in the local image at `ℚ₄₇`, the
`ℚ₄₇`-component `ev₄₇` of the Kummer image is good. -/
theorem goodAt47_ev47_of_localCondition (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeFortySeven.adicCompletion ℚ)) :
    GoodAt47 (ev47 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A))) := by
  let L := placeFortySeven.adicCompletion ℚ
  let E := completionFortySevenEquiv
  have hev : ev47 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A)) =
      evE47 (modelW.toAffine.mapA L (u : modelW.toAffine.A)) :=
    (RingHom.congr_fun (evE47_comp_mapA p) (u : modelW.toAffine.A)).symm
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
      GoodAt47 (evE47 (a : (modelW.baseChange L).toAffine.A)) →
      GoodAt47 (evE47 (modelW.toAffine.mapA L (u : modelW.toAffine.A))) := by
    intro a ha hs
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (modelW.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (modelW.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evE47 (x : (modelW.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow] at hv
    have hz0 : evE47 (z : (modelW.baseChange L).toAffine.A) ≠ 0 := (z.isUnit.map evE47).ne_zero
    rw [hv]
    exact goodAt47_mul_sq hs hz0
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    refine good_of_eq hP' ?_
    rw [Units.val_one, map_one]
    exact goodAt47_one
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[47] := E x
    set y' : ℚ_[47] := E y
    have hevalf : E ((modelW.baseChange L).toAffine.f.eval x) =
        x' ^ 3 + 188 * x' ^ 2 - 353440 * x' + 131232272 := by
      rw [baseChange_f, f_modelW]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [E.commutes, E.commutes, E.commutes]
      simp only [map_neg, map_ofNat]
      ring
    have heq' : y' ^ 2 = x' ^ 3 + 188 * x' ^ 2 - 353440 * x' + 131232272 := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg E heqL
      rw [hevalf, map_pow] at h1
      exact h1.symm
    have hev_mk : ∀ q : L[X],
        evE47 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f q) =
          (q.map E.toRingHom).eval e47 := fun q => by
      rw [evE47, AdjoinRoot.lift_mk, Polynomial.eval_map]
    have hC : evE47 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f (C x)) = x' := by
      rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]
      rfl
    have hX : evE47 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f X) = e47 := by
      rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
    by_cases hfx : (modelW.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine good_of_eq hP' ?_
      have hfx' : x' ^ 3 + 188 * x' ^ 2 - 353440 * x' + 131232272 = 0 := by
        rw [← hevalf, hfx, map_zero]
      have hfc : evE47 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f
            ((modelW.baseChange L).toAffine.fCofactor x)) =
          e47 ^ 2 + (x' + 188) * e47 + (x' ^ 2 + 188 * x' + -353440) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : E.toRingHom (modelW.baseChange L).toAffine.a₂ = 188 := by
          change E (algebraMap ℚ L 188) = 188
          rw [E.commutes]
          norm_num
        have ha4 : E.toRingHom (modelW.baseChange L).toAffine.a₄ = -353440 := by
          change E (algebraMap ℚ L (-353440)) = -353440
          rw [E.commutes]
          norm_num
        have hx : E.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evE47, map_sub evE47, hC, hX, hfc]
      by_cases hxe : x' = e47
      · -- `x = e`: the value is `f'(e)`
        rw [hxe, show e47 - e47 + (e47 ^ 2 + (e47 + 188) * e47 + (e47 ^ 2 + 188 * e47 + -353440)) =
            3 * e47 ^ 2 + 376 * e47 - 353440 by ring]
        exact goodAt47_deriv_e47
      · -- another root: the cofactor vanishes and the value is `x − e`
        have hh : x' ^ 2 + (e47 + 188) * x' + (e47 ^ 2 + 188 * e47 - 353440) = 0 := by
          have hprod : (x' - e47) * (x' ^ 2 + (e47 + 188) * x' +
              (e47 ^ 2 + 188 * e47 - 353440)) = 0 := by
            linear_combination hfx' - e47_eq
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxe)
        have h := goodAt47_sub_e47 heq' hxe
        convert h using 1
        linear_combination hh
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine good_of_eq hP' ?_
      rw [IsUnit.unit_spec, map_sub, map_sub evE47, hC, hX]
      have hxe : x' ≠ e47 := by
        intro h
        apply hfx
        apply E.injective
        rw [hevalf, map_zero, h]
        exact e47_eq
      exact goodAt47_sub_e47 heq' hxe

open scoped Classical in
/-- **The class of `1 − θ` fails the local condition at 47**: a unit of `A` whose component is
`(1 − θ) z²` has `ev₄₇`-component `(1 − θ₄₇) ev₄₇(z)²`, which is not good. -/
theorem false_of_localCondition_of_projFactor_eq (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeFortySeven.adicCompletion ℚ))
    {z : AdjoinRoot (p : ℚ[X])} (hz : z ≠ 0)
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
      (u : modelW.toAffine.A) = (1 - (thetaW p : AdjoinRoot (p : ℚ[X]))) * z ^ 2) : False := by
  have hg := goodAt47_ev47_of_localCondition p hu
  rw [h, map_mul, map_sub, map_one, map_pow, ev47_thetaW] at hg
  have hz' : ev47 p z ≠ 0 := (map_ne_zero (ev47 p)).mpr hz
  have hg' := goodAt47_mul_sq hg (inv_ne_zero hz')
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz', one_pow, mul_one] at hg'
  exact not_goodAt47_one_sub_theta47 hg'

end Local47

end TauTrack.RankTwoTwist.P11m47.Descent
