/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P109m67.DescentModel

/-!
# The 2-descent for `E = 109a1 ⊗ χ₋₆₇`: the local condition at 67, at `θ ≡ 44`

`E` has additive, potentially good reduction at 67 (`67² ∥ N`), and `f ≡ X³ (mod 67)`: with
`X = 67 U`, `f(67U) = 67³ g(U)`, `g = U³ + 3U² − 128U + 448`. Hensel's lemma gives the root
`θ₆₇ ≡ 44 (mod 67)` of `X³ + X − 4` in `ℤ₆₇` (`theta67`), hence the root `e = 67 u` of `f` with
`u = −3θ₆₇² − 4θ₆₇ − 3 ≡ 43` (`u67`), and the embedding `ev₆₇ : K → ℚ₆₇`, `T ↦ e`, `θ ↦ θ₆₇`: the
completion at the prime `(−2θ² − 2θ − 7)` above 67.

Call `z ∈ ℚ₆₇ˣ` *good* (`GoodAt67`) if `v(z)` is odd or `z = s² t` with `t ∈ ℤ₆₇`,
`t ≡ 1` or `49 (mod 67)`. Good elements are stable under nonzero squares (`goodAt67_mul_sq`).

* `goodAt67_sub_e67`: for every `(x, y) ∈ W(ℚ₆₇)` with `x ≠ e`, `x − e` is good (`h(x) = 67² k`
  with `k ≡ g'(43) ≡ 49` when `x = 67U`, `U ≡ 43`).
* `goodAt67_ev67_of_localCondition`: the `ev₆₇`-component of every class in the local image at
  67 is good.
* `not_goodAt67_eta`: `η(θ₆₇) = θ₆₇² − 5θ₆₇ + 5 ≡ 46` is a unit and not a square modulo 67
  (and `49 = 7²`), so it is not good. Hence `false_of_localCondition_of_projFactor_eq_eta`:
  **the class of the unit `η = θ² − 5θ + 5` of norm 1 does not satisfy the local condition at
  67**.

The pattern of the local computation is that of `TwistFamily.ShaTwo19`, § 7, and of
`RankTwoTwist/P19m83`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open scoped NumberField

namespace TauTrack.RankTwoTwist.P109m67.Descent

/-! ### 1. The 67-adic root `θ₆₇ ≡ 44` and the embedding `ev₆₇ : K → ℚ₆₇` -/

section SixtySeven

local instance factPrime67_1 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

theorem toZMod_eq_zero_iff_norm_lt_one67 (x : ℤ_[67]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one67 (x : ℤ_[67]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one67]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

theorem valuation_eq_zero_of_norm_eq_one67 {a : ℚ_[67]} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  rw [Padic.norm_eq_zpow_neg_valuation ha] at h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((67 : ℕ) : ℝ)) (by norm_num)
    (h.trans (zpow_zero _).symm)
  simpa using this

/-- A 67-adic integer with nonzero residue has valuation 0. -/
theorem valuation_coe_eq_zero_of_toZMod_ne_zero67 {x : ℤ_[67]} (h : PadicInt.toZMod x ≠ 0) :
    Padic.valuation (x : ℚ_[67]) = 0 :=
  valuation_eq_zero_of_norm_eq_one67 ((toZMod_ne_zero_iff_norm_eq_one67 x).mp h)

theorem coe_ne_zero_of_toZMod_ne_zero67 {x : ℤ_[67]} (h : PadicInt.toZMod x ≠ 0) :
    (x : ℚ_[67]) ≠ 0 := by
  have hn := (toZMod_ne_zero_iff_norm_eq_one67 x).mp h
  intro h0
  rw [PadicInt.norm_def, h0, norm_zero] at hn
  norm_num at hn

theorem valuation_sixtyseven : Padic.valuation (67 : ℚ_[67]) = 1 := by
  have h := Padic.valuation_p (p := 67)
  rwa [Nat.cast_ofNat] at h

theorem norm_sixtyseven : ‖(67 : ℚ_[67])‖ = 67⁻¹ := by
  have h := Padic.norm_p (p := 67)
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- `θ₆₇ ∈ ℤ₆₇`: the simple root of `X³ + X − 4` congruent to 44 (Hensel). -/
theorem exists_theta67 :
    ∃ z : ℤ_[67], z ^ 3 + z - 4 = 0 ∧ PadicInt.toZMod z = 44 := by
  let F : Polynomial ℤ_[67] := X ^ 3 + X - 4
  have hFa : ‖F.aeval (44 : ℤ_[67])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one67 _).mp ?_
    simp only [F, map_add, map_sub, map_pow, aeval_X, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (44 : ℤ_[67]) = 5809 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (44 : ℤ_[67])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one67 _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (44 : ℤ_[67])‖ < ‖F.derivative.aeval (44 : ℤ_[67])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_sub, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 44) = 0 := (toZMod_eq_zero_iff_norm_lt_one67 _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The root `θ₆₇ ∈ ℤ₆₇` of `X³ + X − 4` with `θ₆₇ ≡ 44 (mod 67)`. -/
noncomputable def theta67 : ℤ_[67] := exists_theta67.choose

theorem theta67_eq : theta67 ^ 3 + theta67 - 4 = 0 :=
  exists_theta67.choose_spec.1

theorem toZMod_theta67 : PadicInt.toZMod theta67 = 44 := exists_theta67.choose_spec.2

theorem coe_theta67_eq :
    (theta67 : ℚ_[67]) ^ 3 + (theta67 : ℚ_[67]) - 4 = 0 := by
  have h := congrArg ((↑) : ℤ_[67] → ℚ_[67]) theta67_eq
  push_cast at h
  exact h

/-- `u = −3θ₆₇² − 4θ₆₇ − 3 ≡ 43`, the root of `g = U³ + 3U² − 128U + 448`; `e = 67u`. -/
noncomputable def u67 : ℤ_[67] := -3 * theta67 ^ 2 - 4 * theta67 - 3

theorem u67_eq : u67 ^ 3 + 3 * u67 ^ 2 - 128 * u67 + 448 = 0 := by
  unfold u67
  linear_combination (-27 * theta67 ^ 3 - 108 * theta67 ^ 2 - 171 * theta67 - 208) * theta67_eq

theorem toZMod_u67 : PadicInt.toZMod u67 = 43 := by
  unfold u67
  simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat, toZMod_theta67]
  decide

theorem coe_u67 : (u67 : ℚ_[67]) =
    -3 * (theta67 : ℚ_[67]) ^ 2 - 4 * (theta67 : ℚ_[67]) - 3 := by
  unfold u67
  push_cast
  rfl

theorem coe_u67_eq :
    (u67 : ℚ_[67]) ^ 3 + 3 * (u67 : ℚ_[67]) ^ 2 - 128 * (u67 : ℚ_[67]) + 448 = 0 := by
  have h := congrArg ((↑) : ℤ_[67] → ℚ_[67]) u67_eq
  push_cast at h
  exact h

/-- The root `e = 67u` of `f` in `ℚ₆₇`. -/
noncomputable def e67 : ℚ_[67] := 67 * (u67 : ℚ_[67])

theorem e67_eq : e67 ^ 3 + 201 * e67 ^ 2 - 574592 * e67 + 134741824 = 0 := by
  unfold e67
  linear_combination 300763 * coe_u67_eq

/-- The embedding `ev₆₇ : K → ℚ₆₇`, `T ↦ e`, of the field factor. -/
noncomputable def ev67 (p : modelW.toAffine.f.Factors) : AdjoinRoot (p : ℚ[X]) →+* ℚ_[67] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[67]) e67 (by
    rw [coe_factor_modelW p]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_neg, map_ofNat]
    linear_combination e67_eq)

theorem ev67_root (p : modelW.toAffine.f.Factors) :
    ev67 p (AdjoinRoot.root (p : ℚ[X])) = e67 :=
  AdjoinRoot.lift_root _

/-- `ev₆₇ θ = θ₆₇`. -/
theorem ev67_thetaW (p : modelW.toAffine.f.Factors) :
    ev67 p (thetaW p : AdjoinRoot (p : ℚ[X])) = (theta67 : ℚ_[67]) := by
  rw [coe_thetaW, map_div₀]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ev67_root]
  rw [div_eq_iff (by norm_num), e67, coe_u67]
  linear_combination (121203 * (theta67 : ℚ_[67]) + 323208) * coe_theta67_eq

/-! ### 2. Good elements of `ℚ₆₇ˣ` -/

/-- `z` is *good* if its valuation is odd or it is `s² t` with `t ≡ 1` or `49 (mod 67)`. The
`ev₆₇`-components of the local image at 67 are good. -/
def GoodAt67 (z : ℚ_[67]) : Prop :=
  Odd (Padic.valuation z) ∨ ∃ s : ℚ_[67], ∃ t : ℤ_[67], z = s ^ 2 * t ∧
    (PadicInt.toZMod t = 1 ∨ PadicInt.toZMod t = 49)

theorem goodAt67_mul_sq {z w : ℚ_[67]} (hz : GoodAt67 z) (hw : w ≠ 0) :
    GoodAt67 (z * w ^ 2) := by
  rcases hz with h | ⟨s, t, rfl, ht⟩
  · left
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Padic.valuation_zero] at h
      exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
    rw [Padic.valuation_mul hz0 (pow_ne_zero 2 hw), Padic.valuation_pow]
    exact h.add_even ⟨Padic.valuation w, by push_cast; ring⟩
  · exact Or.inr ⟨s * w, t, by ring, ht⟩

theorem goodAt67_one : GoodAt67 1 :=
  Or.inr ⟨1, 1, by simp, Or.inl (map_one _)⟩

/-- **`θ₆₇² − 5θ₆₇ + 5 ≡ 46` is not good**: it is a unit, and neither 46 nor `46/49` is a square
modulo 67. -/
theorem not_goodAt67_eta : ¬ GoodAt67 ((theta67 : ℚ_[67]) ^ 2 - 5 * (theta67 : ℚ_[67]) + 5) := by
  have hres : PadicInt.toZMod (theta67 ^ 2 - 5 * theta67 + 5) = 46 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_theta67]
    decide
  have hc2 : ((theta67 ^ 2 - 5 * theta67 + 5 : ℤ_[67]) : ℚ_[67]) = (theta67 : ℚ_[67]) ^ 2 - 5 * (theta67 : ℚ_[67]) + 5 := by
    simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
    rfl
  have hv := valuation_coe_eq_zero_of_toZMod_ne_zero67 (x := theta67 ^ 2 - 5 * theta67 + 5) (by rw [hres]; decide)
  have hn := (toZMod_ne_zero_iff_norm_eq_one67 (theta67 ^ 2 - 5 * theta67 + 5)).mp (by rw [hres]; decide)
  rw [hc2] at hv
  rw [PadicInt.norm_def, hc2] at hn
  rintro (h | ⟨s, t, hst, ht⟩)
  · rw [hv] at h
    exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
  · have ht0 : PadicInt.toZMod t ≠ 0 := by rcases ht with h | h <;> rw [h] <;> decide
    have htn := (toZMod_ne_zero_iff_norm_eq_one67 t).mp ht0
    rw [PadicInt.norm_def] at htn
    have hs : ‖s‖ = 1 := by
      have h := congrArg norm hst
      rw [hn, norm_mul, norm_pow, htn, mul_one] at h
      nlinarith [norm_nonneg s]
    let sZ : ℤ_[67] := ⟨s, hs.le⟩
    have hZ : theta67 ^ 2 - 5 * theta67 + 5 = sZ ^ 2 * t := by
      apply Subtype.ext
      rw [hc2, PadicInt.coe_mul, PadicInt.coe_pow]
      exact hst
    have h := congrArg PadicInt.toZMod hZ
    rw [hres, map_mul, map_pow] at h
    have key : ∀ a : ZMod 67, a ^ 2 * 1 ≠ 46 ∧ a ^ 2 * 49 ≠ 46 := by decide
    rcases ht with h' | h'
    · rw [h'] at h
      exact (key _).1 h.symm
    · rw [h'] at h
      exact (key _).2 h.symm

/-- **The local claim, on coordinates.** For `(x, y) ∈ W(ℚ₆₇)` with `x ≠ e`, `x − e` is good. -/
theorem goodAt67_sub_e67 {x y : ℚ_[67]}
    (hxy : y ^ 2 = x ^ 3 + 201 * x ^ 2 - 574592 * x + 134741824) (hx : x ≠ e67) :
    GoodAt67 (x - e67) := by
  set u : ℚ_[67] := (u67 : ℚ_[67]) with hu_def
  have he : e67 = 67 * u := rfl
  have hfact : y ^ 2 = (x - e67) *
      (x ^ 2 + (e67 + 201) * x + (e67 ^ 2 + 201 * e67 - 574592)) := by
    rw [hxy]
    linear_combination e67_eq
  have hxe0 : x - e67 ≠ 0 := sub_ne_zero.mpr hx
  have h67 : (67 : ℚ_[67]) ≠ 0 := by norm_num
  by_cases hxn : ‖x / 67‖ ≤ 1
  · let xZ : ℤ_[67] := ⟨x / 67, hxn⟩
    have hxZ : (xZ : ℚ_[67]) = x / 67 := rfl
    have hx67 : x = 67 * (xZ : ℚ_[67]) := by rw [hxZ]; field_simp
    by_cases hres : PadicInt.toZMod xZ = 43
    · -- `x ≡ e (mod 67²)`: `h(x) = 67² k` with `k ≡ 49`
      set k : ℤ_[67] := xZ ^ 2 + (u67 + 3) * xZ + (u67 ^ 2 + 3 * u67 - 128) with hk_def
      have hkres : PadicInt.toZMod k = 49 := by
        rw [hk_def]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hres, toZMod_u67]
        decide
      have hk0 : (k : ℚ_[67]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero67 (by rw [hkres]; decide)
      have hkcoe : (k : ℚ_[67]) = (xZ : ℚ_[67]) ^ 2 + (u + 3) * (xZ : ℚ_[67]) +
          (u ^ 2 + 3 * u - 128) := by
        rw [hk_def]
        push_cast
        rfl
      have hh : x ^ 2 + (e67 + 201) * x + (e67 ^ 2 + 201 * e67 - 574592) = 4489 * (k : ℚ_[67]) := by
        rw [hkcoe, hx67, he]
        ring
      rw [hh] at hfact
      refine Or.inr ⟨y / (67 * (k : ℚ_[67])), k, ?_, Or.inr hkres⟩
      field_simp
      linear_combination -hfact
    · -- `x ≢ e (mod 67²)`: `v(x − e) = 1`
      left
      have hres' : PadicInt.toZMod (xZ - u67) ≠ 0 := by
        rw [map_sub, toZMod_u67, sub_ne_zero]
        exact hres
      have h := valuation_coe_eq_zero_of_toZMod_ne_zero67 hres'
      have h0 := coe_ne_zero_of_toZMod_ne_zero67 hres'
      rw [PadicInt.coe_sub] at h h0
      rw [show x - e67 = 67 * ((xZ : ℚ_[67]) - u) by rw [hx67, he]; ring,
        Padic.valuation_mul h67 h0, h, valuation_sixtyseven]
      exact odd_one
  · -- `v(x) ≤ 0`: `h(x) = x² t₀` with `t₀ ≡ 1`
    have hx1 : 67⁻¹ < ‖x‖ := by
      rw [not_le, norm_div, norm_sixtyseven, div_inv_eq_mul] at hxn
      rw [inv_lt_iff_one_lt_mul₀' (by norm_num)]
      linarith
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx1
      norm_num at hx1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu1 : ‖u‖ ≤ 1 := PadicInt.norm_le_one u67
    have ha : ‖e67 + 201‖ ≤ 67⁻¹ := by
      have hc : ‖u + 3‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u67 + 3)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_add]
        rfl
      rw [show e67 + 201 = 67 * (u + 3) by rw [he]; ring, norm_mul, norm_sixtyseven]
      calc 67⁻¹ * ‖u + 3‖ ≤ 67⁻¹ * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 67⁻¹ := mul_one _
    have hb : ‖e67 ^ 2 + 201 * e67 - 574592‖ ≤ 67⁻¹ ^ 2 := by
      have hc : ‖u ^ 2 + 3 * u - 128‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u67 ^ 2 + 3 * u67 - 128)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow]
        rfl
      rw [show e67 ^ 2 + 201 * e67 - 574592 = 67 ^ 2 * (u ^ 2 + 3 * u - 128) by rw [he]; ring,
        norm_mul, norm_pow, norm_sixtyseven]
      calc 67⁻¹ ^ 2 * ‖u ^ 2 + 3 * u - 128‖ ≤ 67⁻¹ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 67⁻¹ ^ 2 := mul_one _
    set δ : ℚ_[67] := (e67 + 201) / x + (e67 ^ 2 + 201 * e67 - 574592) / x ^ 2 with hδ
    have hδ1 : ‖δ‖ < 1 := by
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ ?_)
      · rw [norm_div, div_lt_one hxpos]
        linarith
      · rw [norm_div, norm_pow, div_lt_one (by positivity)]
        calc ‖e67 ^ 2 + 201 * e67 - 574592‖ ≤ 67⁻¹ ^ 2 := hb
          _ < ‖x‖ ^ 2 := by gcongr
    have ht1 : ‖1 + δ‖ ≤ 1 := by
      refine (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_one]) hδ1.le)
    let t₀ : ℤ_[67] := ⟨1 + δ, ht1⟩
    have ht₀ : (t₀ : ℚ_[67]) = 1 + δ := rfl
    have ht₀res : PadicInt.toZMod t₀ = 1 := by
      have h0 : PadicInt.toZMod (t₀ - 1) = 0 := by
        rw [toZMod_eq_zero_iff_norm_lt_one67, PadicInt.norm_def, PadicInt.coe_sub, ht₀,
          PadicInt.coe_one, add_sub_cancel_left]
        exact hδ1
      rwa [map_sub, map_one, sub_eq_zero] at h0
    have ht0 : (t₀ : ℚ_[67]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero67 (by rw [ht₀res]; decide)
    have hh : x ^ 2 + (e67 + 201) * x + (e67 ^ 2 + 201 * e67 - 574592) = x ^ 2 * (t₀ : ℚ_[67]) := by
      rw [ht₀, hδ]
      field_simp
      ring
    rw [hh] at hfact
    refine Or.inr ⟨y / (x * (t₀ : ℚ_[67])), t₀, ?_, Or.inl ht₀res⟩
    field_simp
    linear_combination -hfact

/-- At the 2-torsion point `x = e`, the Kummer image `f'(e) = 67² g'(u)`, `g'(u) ≡ 49`, is good. -/
theorem goodAt67_deriv_e67 : GoodAt67 (3 * e67 ^ 2 + 402 * e67 - 574592) := by
  refine Or.inr ⟨67, 3 * u67 ^ 2 + 6 * u67 - 128, ?_, Or.inr ?_⟩
  · have hcoe : ((3 * u67 ^ 2 + 6 * u67 - 128 : ℤ_[67]) : ℚ_[67]) =
        3 * (u67 : ℚ_[67]) ^ 2 + 6 * (u67 : ℚ_[67]) - 128 := by
      simp only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow]
      rfl
    rw [hcoe, e67]
    ring
  · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, toZMod_u67]
    decide

end SixtySeven

/-! ### 3. The local condition at `ℚ₆₇` -/

section Local67

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance factPrime67_2 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- The place `67` of `ℚ`. -/
noncomputable def placeSixtySeven : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨67, by norm_num⟩

/-- The `ℚ`-algebra equivalence `placeSixtySeven.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[67]`. -/
noncomputable def completionSixtySevenEquiv :
    placeSixtySeven.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[67] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨67, by norm_num⟩).symm.toAlgEquiv

/-- Evaluation of `(W ⁄ ℚ₆₇).A` at `e`, composed with `completionSixtySevenEquiv`. -/
noncomputable def evE67 :
    (modelW.baseChange (placeSixtySeven.adicCompletion ℚ)).toAffine.A →+* ℚ_[67] :=
  AdjoinRoot.lift completionSixtySevenEquiv.toRingHom e67 (by
    have hmap : (modelW.baseChange (placeSixtySeven.adicCompletion ℚ)).toAffine.f.map
        completionSixtySevenEquiv.toRingHom =
        (modelW.baseChange ℚ_[67]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, baseChange_f, f_modelW]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    simp only [map_neg, map_ofNat]
    linear_combination e67_eq)

theorem evE67_comp_mapA (p : modelW.toAffine.f.Factors) :
    evE67.comp (modelW.toAffine.mapA (placeSixtySeven.adicCompletion ℚ)) =
      (ev67 p).comp (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f p).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : modelW.toAffine.mapA (placeSixtySeven.adicCompletion ℚ)
        (AdjoinRoot.root modelW.toAffine.f) =
        AdjoinRoot.root (modelW.baseChange (placeSixtySeven.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
        (AdjoinRoot.root modelW.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evE67, AdjoinRoot.lift_root, ev67_root]

open scoped Classical in
/-- **The local claim at 67**: for every class in the local image at `ℚ₆₇`, the
`ℚ₆₇`-component `ev₆₇` of the Kummer image is good. -/
theorem goodAt67_ev67_of_localCondition (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeSixtySeven.adicCompletion ℚ)) :
    GoodAt67 (ev67 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A))) := by
  let L := placeSixtySeven.adicCompletion ℚ
  let E := completionSixtySevenEquiv
  have hev : ev67 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A)) =
      evE67 (modelW.toAffine.mapA L (u : modelW.toAffine.A)) :=
    (RingHom.congr_fun (evE67_comp_mapA p) (u : modelW.toAffine.A)).symm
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
      GoodAt67 (evE67 (a : (modelW.baseChange L).toAffine.A)) →
      GoodAt67 (evE67 (modelW.toAffine.mapA L (u : modelW.toAffine.A))) := by
    intro a ha hs
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (modelW.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (modelW.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evE67 (x : (modelW.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow] at hv
    have hz0 : evE67 (z : (modelW.baseChange L).toAffine.A) ≠ 0 := (z.isUnit.map evE67).ne_zero
    rw [hv]
    exact goodAt67_mul_sq hs hz0
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    refine good_of_eq hP' ?_
    rw [Units.val_one, map_one]
    exact goodAt67_one
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[67] := E x
    set y' : ℚ_[67] := E y
    have hevalf : E ((modelW.baseChange L).toAffine.f.eval x) =
        x' ^ 3 + 201 * x' ^ 2 - 574592 * x' + 134741824 := by
      rw [baseChange_f, f_modelW]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [E.commutes, E.commutes, E.commutes]
      simp only [map_neg, map_ofNat]
      ring
    have heq' : y' ^ 2 = x' ^ 3 + 201 * x' ^ 2 - 574592 * x' + 134741824 := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg E heqL
      rw [hevalf, map_pow] at h1
      exact h1.symm
    have hev_mk : ∀ q : L[X],
        evE67 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f q) =
          (q.map E.toRingHom).eval e67 := fun q => by
      rw [evE67, AdjoinRoot.lift_mk, Polynomial.eval_map]
    have hC : evE67 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f (C x)) = x' := by
      rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]
      rfl
    have hX : evE67 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f X) = e67 := by
      rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
    by_cases hfx : (modelW.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine good_of_eq hP' ?_
      have hfx' : x' ^ 3 + 201 * x' ^ 2 - 574592 * x' + 134741824 = 0 := by
        rw [← hevalf, hfx, map_zero]
      have hfc : evE67 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f
            ((modelW.baseChange L).toAffine.fCofactor x)) =
          e67 ^ 2 + (x' + 201) * e67 + (x' ^ 2 + 201 * x' + -574592) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : E.toRingHom (modelW.baseChange L).toAffine.a₂ = 201 := by
          change E (algebraMap ℚ L 201) = 201
          rw [E.commutes]
          norm_num
        have ha4 : E.toRingHom (modelW.baseChange L).toAffine.a₄ = -574592 := by
          change E (algebraMap ℚ L (-574592)) = -574592
          rw [E.commutes]
          norm_num
        have hx : E.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evE67, map_sub evE67, hC, hX, hfc]
      by_cases hxe : x' = e67
      · -- `x = e`: the value is `f'(e)`
        rw [hxe, show e67 - e67 + (e67 ^ 2 + (e67 + 201) * e67 + (e67 ^ 2 + 201 * e67 + -574592)) =
            3 * e67 ^ 2 + 402 * e67 - 574592 by ring]
        exact goodAt67_deriv_e67
      · -- another root: the cofactor vanishes and the value is `x − e`
        have hh : x' ^ 2 + (e67 + 201) * x' + (e67 ^ 2 + 201 * e67 - 574592) = 0 := by
          have hprod : (x' - e67) * (x' ^ 2 + (e67 + 201) * x' +
              (e67 ^ 2 + 201 * e67 - 574592)) = 0 := by
            linear_combination hfx' - e67_eq
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxe)
        have h := goodAt67_sub_e67 heq' hxe
        convert h using 1
        linear_combination hh
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine good_of_eq hP' ?_
      rw [IsUnit.unit_spec, map_sub, map_sub evE67, hC, hX]
      have hxe : x' ≠ e67 := by
        intro h
        apply hfx
        apply E.injective
        rw [hevalf, map_zero, h]
        exact e67_eq
      exact goodAt67_sub_e67 heq' hxe

open scoped Classical in
/-- **The class of `θ₆₇² − 5θ₆₇ + 5` fails the local condition at 67**: a unit of `A` whose component is
`(θ₆₇² − 5θ₆₇ + 5) z²` has `ev₆₇`-component `(θ₆₇² − 5θ₆₇ + 5)(θ₆₇) ev₆₇(z)²`, which is not good. -/
theorem false_of_localCondition_of_projFactor_eq_eta (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeSixtySeven.adicCompletion ℚ))
    {z : AdjoinRoot (p : ℚ[X])} (hz : z ≠ 0)
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
      (u : modelW.toAffine.A) = ((thetaW p : AdjoinRoot (p : ℚ[X])) ^ 2 - 5 * (thetaW p : AdjoinRoot (p : ℚ[X])) + 5) * z ^ 2) : False := by
  have hg := goodAt67_ev67_of_localCondition p hu
  rw [h] at hg
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, ev67_thetaW] at hg
  have hz' : ev67 p z ≠ 0 := (map_ne_zero (ev67 p)).mpr hz
  have hg' := goodAt67_mul_sq hg (inv_ne_zero hz')
  have hcancel : ∀ a : ℚ_[67], a * ev67 p z ^ 2 * (ev67 p z)⁻¹ ^ 2 = a := fun a ↦ by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz', one_pow, mul_one]
  rw [hcancel] at hg'
  exact not_goodAt67_eta hg'

end Local67

end TauTrack.RankTwoTwist.P109m67.Descent
