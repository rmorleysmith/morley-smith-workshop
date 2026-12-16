/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P19m83.DescentModel

/-!
# The 2-descent for `E = 19a1 ⊗ χ₋₈₃`: the local condition at 83

`E` has additive, potentially good reduction at 83 (`83² ∥ N`), and `f ≡ X³ (mod 83)`: with
`X = 83 U`, `f(83U) = 83³ g(U)`, `g = U³ − 4U² − 144U + 944 ≡ (U − 5)(U − 7)(U − 75)`. Hensel's
lemma gives the root `θ₈₃ ≡ 17 (mod 83)` of `X³ + 2X² + 4X + 2` in `ℤ₈₃` (`theta83`), hence the
root `e = 83 u` of `f` with `u = −2(4θ₈₃² + 5θ₈₃ + 8) ≡ 75` (`u83`), and the embedding
`ev₈₃ : K → ℚ₈₃`, `T ↦ e`, `θ ↦ θ₈₃`: the completion at the prime `(2θ² + 3θ + 3)` above 83.

Call `z ∈ ℚ₈₃ˣ` *good* (`GoodAt83`) if `v(z)` is odd or `z = s² t` with `t ∈ ℤ₈₃`,
`t ≡ 1` or `29 (mod 83)` (a nonzero square residue). Good elements are stable under nonzero
squares (`goodAt83_mul_sq`).

* `goodAt83_sub_e83`: for every `(x, y) ∈ W(ℚ₈₃)` with `x ≠ e`, `x − e` is good. If
  `v(x) ≤ 0`, `h(x) = x² t₀` with `t₀ ≡ 1`, and `x − e = (y / x t₀)² t₀`; if `x = 83U` with
  `U ≡ 75`, `h(x) = 83² k` with `k ≡ g'(75) ≡ 29`, and `x − e = (y / 83k)² k`; otherwise `x − e`
  has valuation 1.
* `goodAt83_ev83_of_localCondition`: the `ev₈₃`-component of every class in the local image at
  83 is good (at `x = e` the Kummer image is `f'(e) = 83² g'(u)`, `g'(u) ≡ 29`).
* `not_goodAt83_theta83_add_one`: `θ₈₃ + 1 ≡ 18` is a unit and a non-square modulo 83, so it is
  not good. Hence `false_of_localCondition_of_projFactor_eq`: **the class of the fundamental unit
  `θ + 1` does not satisfy the local condition at 83**.

The pattern of the local computation is that of `TwistFamily.ShaTwo19`, § 7.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open scoped NumberField

namespace TauTrack.RankTwoTwist.P19m83.Descent

/-! ### 1. The 83-adic root `θ₈₃ ≡ 17` and the embedding `ev₈₃ : K → ℚ₈₃` -/

section EightyThree

local instance factPrime83_1 : Fact (Nat.Prime 83) := ⟨by norm_num⟩

theorem toZMod_eq_zero_iff_norm_lt_one83 (x : ℤ_[83]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem toZMod_ne_zero_iff_norm_eq_one83 (x : ℤ_[83]) :
    PadicInt.toZMod x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [ne_eq, toZMod_eq_zero_iff_norm_lt_one83]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h),
    fun h => by rw [h]; exact lt_irrefl _⟩

theorem valuation_eq_zero_of_norm_eq_one83 {a : ℚ_[83]} (h : ‖a‖ = 1) : a.valuation = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  rw [Padic.norm_eq_zpow_neg_valuation ha] at h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((83 : ℕ) : ℝ)) (by norm_num)
    (h.trans (zpow_zero _).symm)
  simpa using this

/-- A 83-adic integer with nonzero residue has valuation 0. -/
theorem valuation_coe_eq_zero_of_toZMod_ne_zero83 {x : ℤ_[83]} (h : PadicInt.toZMod x ≠ 0) :
    Padic.valuation (x : ℚ_[83]) = 0 :=
  valuation_eq_zero_of_norm_eq_one83 ((toZMod_ne_zero_iff_norm_eq_one83 x).mp h)

theorem coe_ne_zero_of_toZMod_ne_zero83 {x : ℤ_[83]} (h : PadicInt.toZMod x ≠ 0) :
    (x : ℚ_[83]) ≠ 0 := by
  have hn := (toZMod_ne_zero_iff_norm_eq_one83 x).mp h
  intro h0
  rw [PadicInt.norm_def, h0, norm_zero] at hn
  norm_num at hn

theorem valuation_eightythree : Padic.valuation (83 : ℚ_[83]) = 1 := by
  have h := Padic.valuation_p (p := 83)
  rwa [Nat.cast_ofNat] at h

theorem norm_eightythree : ‖(83 : ℚ_[83])‖ = 83⁻¹ := by
  have h := Padic.norm_p (p := 83)
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- `θ₈₃ ∈ ℤ₈₃`: the simple root of `X³ + 2X² + 4X + 2` congruent to 17 (Hensel). -/
theorem exists_theta83 :
    ∃ z : ℤ_[83], z ^ 3 + 2 * z ^ 2 + 4 * z + 2 = 0 ∧ PadicInt.toZMod z = 17 := by
  let F : Polynomial ℤ_[83] := X ^ 3 + 2 * X ^ 2 + 4 * X + 2
  have hFa : ‖F.aeval (17 : ℤ_[83])‖ < 1 := by
    refine (toZMod_eq_zero_iff_norm_lt_one83 _).mp ?_
    simp only [F, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    decide
  have hderiv : F.derivative.aeval (17 : ℤ_[83]) = 939 := by
    simp [F]
    norm_num
  have hd_one : ‖F.derivative.aeval (17 : ℤ_[83])‖ = 1 := by
    rw [hderiv]
    refine (toZMod_ne_zero_iff_norm_eq_one83 _).mp ?_
    simp only [map_ofNat]
    decide
  have hnorm : ‖F.aeval (17 : ℤ_[83])‖ < ‖F.derivative.aeval (17 : ℤ_[83])‖ ^ 2 := by
    rw [hd_one, one_pow]
    exact hFa
  obtain ⟨z, hz, hdist, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_, ?_⟩
  · simp only [F, map_add, map_mul, map_pow, aeval_X, map_ofNat] at hz
    linear_combination hz
  · rw [hd_one] at hdist
    have h0 : PadicInt.toZMod (z - 17) = 0 := (toZMod_eq_zero_iff_norm_lt_one83 _).mpr hdist
    rw [map_sub, map_ofNat, sub_eq_zero] at h0
    exact h0

/-- The root `θ₈₃ ∈ ℤ₈₃` of `X³ + 2X² + 4X + 2` with `θ₈₃ ≡ 17 (mod 83)`. -/
noncomputable def theta83 : ℤ_[83] := exists_theta83.choose

theorem theta83_eq : theta83 ^ 3 + 2 * theta83 ^ 2 + 4 * theta83 + 2 = 0 :=
  exists_theta83.choose_spec.1

theorem toZMod_theta83 : PadicInt.toZMod theta83 = 17 := exists_theta83.choose_spec.2

theorem coe_theta83_eq :
    (theta83 : ℚ_[83]) ^ 3 + 2 * (theta83 : ℚ_[83]) ^ 2 + 4 * (theta83 : ℚ_[83]) + 2 = 0 := by
  have h := congrArg ((↑) : ℤ_[83] → ℚ_[83]) theta83_eq
  push_cast at h
  exact h

/-- `u = −2(4θ₈₃² + 5θ₈₃ + 8) ≡ 75`, the root of `g = U³ − 4U² − 144U + 944`; `e = 83u`. -/
noncomputable def u83 : ℤ_[83] := -2 * (4 * theta83 ^ 2 + 5 * theta83 + 8)

theorem u83_eq : u83 ^ 3 - 4 * u83 ^ 2 - 144 * u83 + 944 = 0 := by
  unfold u83
  linear_combination (-512 * theta83 ^ 3 - 896 * theta83 ^ 2 - 1888 * theta83 - 936) * theta83_eq

theorem toZMod_u83 : PadicInt.toZMod u83 = 75 := by
  unfold u83
  simp only [map_mul, map_neg, map_add, map_pow, map_ofNat, toZMod_theta83]
  decide

theorem coe_u83 : (u83 : ℚ_[83]) =
    -2 * (4 * (theta83 : ℚ_[83]) ^ 2 + 5 * (theta83 : ℚ_[83]) + 8) := by
  unfold u83
  push_cast
  rfl

theorem coe_u83_eq :
    (u83 : ℚ_[83]) ^ 3 - 4 * (u83 : ℚ_[83]) ^ 2 - 144 * (u83 : ℚ_[83]) + 944 = 0 := by
  have h := congrArg ((↑) : ℤ_[83] → ℚ_[83]) u83_eq
  push_cast at h
  exact h

/-- The root `e = 83u` of `f` in `ℚ₈₃`. -/
noncomputable def e83 : ℚ_[83] := 83 * (u83 : ℚ_[83])

theorem e83_eq : e83 ^ 3 - 332 * e83 ^ 2 - 992016 * e83 + 539766928 = 0 := by
  unfold e83
  linear_combination 571787 * coe_u83_eq

/-- The embedding `ev₈₃ : K → ℚ₈₃`, `T ↦ e`, of the field factor. -/
noncomputable def ev83 (p : modelW.toAffine.f.Factors) : AdjoinRoot (p : ℚ[X]) →+* ℚ_[83] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[83]) e83 (by
    rw [coe_factor_modelW p]
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_neg, map_ofNat]
    linear_combination e83_eq)

theorem ev83_root (p : modelW.toAffine.f.Factors) :
    ev83 p (AdjoinRoot.root (p : ℚ[X])) = e83 :=
  AdjoinRoot.lift_root _

/-- `ev₈₃ θ = θ₈₃`. -/
theorem ev83_thetaW (p : modelW.toAffine.f.Factors) :
    ev83 p (thetaW p : AdjoinRoot (p : ℚ[X])) = (theta83 : ℚ_[83]) := by
  rw [coe_thetaW, map_div₀, map_sub, map_add, map_mul, map_mul, map_pow, ev83_root]
  simp only [map_ofNat]
  rw [div_eq_iff (by norm_num), e83, coe_u83]
  linear_combination (881792 * (theta83 : ℚ_[83]) + 440896) * coe_theta83_eq

/-! ### 2. Good elements of `ℚ₈₃ˣ` -/

/-- `z` is *good* if its valuation is odd or it is `s² t` with `t ≡ 1` or `29 (mod 83)`. The
`ev₈₃`-components of the local image at 83 are good; `θ₈₃ + 1 ≡ 18` is not. -/
def GoodAt83 (z : ℚ_[83]) : Prop :=
  Odd (Padic.valuation z) ∨ ∃ s : ℚ_[83], ∃ t : ℤ_[83], z = s ^ 2 * t ∧
    (PadicInt.toZMod t = 1 ∨ PadicInt.toZMod t = 29)

theorem goodAt83_mul_sq {z w : ℚ_[83]} (hz : GoodAt83 z) (hw : w ≠ 0) :
    GoodAt83 (z * w ^ 2) := by
  rcases hz with h | ⟨s, t, rfl, ht⟩
  · left
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [Padic.valuation_zero] at h
      exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
    rw [Padic.valuation_mul hz0 (pow_ne_zero 2 hw), Padic.valuation_pow]
    exact h.add_even ⟨Padic.valuation w, by push_cast; ring⟩
  · exact Or.inr ⟨s * w, t, by ring, ht⟩

theorem goodAt83_one : GoodAt83 1 :=
  Or.inr ⟨1, 1, by simp, Or.inl (map_one _)⟩

/-- **`θ₈₃ + 1 ≡ 18` is not good**: it is a unit, and 18 is not a square modulo 83. -/
theorem not_goodAt83_theta83_add_one : ¬ GoodAt83 ((theta83 : ℚ_[83]) + 1) := by
  have hres : PadicInt.toZMod (theta83 + 1) = 18 := by
    simp only [map_add, map_one, toZMod_theta83]
    decide
  have hv := valuation_coe_eq_zero_of_toZMod_ne_zero83 (x := theta83 + 1) (by rw [hres]; decide)
  have hn := (toZMod_ne_zero_iff_norm_eq_one83 (theta83 + 1)).mp (by rw [hres]; decide)
  rw [PadicInt.coe_add, PadicInt.coe_one] at hv
  rw [PadicInt.norm_def, PadicInt.coe_add, PadicInt.coe_one] at hn
  rintro (h | ⟨s, t, hst, ht⟩)
  · rw [hv] at h
    exact (Int.not_odd_iff_even.mpr ⟨0, by norm_num⟩) h
  · have ht0 : PadicInt.toZMod t ≠ 0 := by rcases ht with h | h <;> rw [h] <;> decide
    have htn := (toZMod_ne_zero_iff_norm_eq_one83 t).mp ht0
    rw [PadicInt.norm_def] at htn
    have hs : ‖s‖ = 1 := by
      have h := congrArg norm hst
      rw [hn, norm_mul, norm_pow, htn, mul_one] at h
      nlinarith [norm_nonneg s]
    let sZ : ℤ_[83] := ⟨s, hs.le⟩
    have hZ : theta83 + 1 = sZ ^ 2 * t := by
      apply Subtype.ext
      simp only [PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_pow]
      exact hst
    have h := congrArg PadicInt.toZMod hZ
    rw [hres, map_mul, map_pow] at h
    have key : ∀ a : ZMod 83, a ^ 2 * 1 ≠ 18 ∧ a ^ 2 * 29 ≠ 18 := by decide
    rcases ht with h' | h'
    · rw [h'] at h
      exact (key _).1 h.symm
    · rw [h'] at h
      exact (key _).2 h.symm

/-- **The local claim, on coordinates.** For `(x, y) ∈ W(ℚ₈₃)` with `x ≠ e`, `x − e` is good. -/
theorem goodAt83_sub_e83 {x y : ℚ_[83]}
    (hxy : y ^ 2 = x ^ 3 - 332 * x ^ 2 - 992016 * x + 539766928) (hx : x ≠ e83) :
    GoodAt83 (x - e83) := by
  set u : ℚ_[83] := (u83 : ℚ_[83]) with hu_def
  have he : e83 = 83 * u := rfl
  have hfact : y ^ 2 = (x - e83) *
      (x ^ 2 + (e83 - 332) * x + (e83 ^ 2 - 332 * e83 - 992016)) := by
    rw [hxy]
    linear_combination e83_eq
  have hxe0 : x - e83 ≠ 0 := sub_ne_zero.mpr hx
  have h83 : (83 : ℚ_[83]) ≠ 0 := by norm_num
  by_cases hxn : ‖x / 83‖ ≤ 1
  · let xZ : ℤ_[83] := ⟨x / 83, hxn⟩
    have hxZ : (xZ : ℚ_[83]) = x / 83 := rfl
    have hx83 : x = 83 * (xZ : ℚ_[83]) := by rw [hxZ]; field_simp
    by_cases hres : PadicInt.toZMod xZ = 75
    · -- `x ≡ e (mod 83²)`: `h(x) = 83² k` with `k ≡ 29`
      set k : ℤ_[83] := xZ ^ 2 + (u83 - 4) * xZ + (u83 ^ 2 - 4 * u83 - 144) with hk_def
      have hkres : PadicInt.toZMod k = 29 := by
        rw [hk_def]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hres, toZMod_u83]
        decide
      have hk0 : (k : ℚ_[83]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero83 (by rw [hkres]; decide)
      have hkcoe : (k : ℚ_[83]) = (xZ : ℚ_[83]) ^ 2 + (u - 4) * (xZ : ℚ_[83]) +
          (u ^ 2 - 4 * u - 144) := by
        rw [hk_def]
        push_cast
        rfl
      have hh : x ^ 2 + (e83 - 332) * x + (e83 ^ 2 - 332 * e83 - 992016) = 6889 * (k : ℚ_[83]) := by
        rw [hkcoe, hx83, he]
        ring
      rw [hh] at hfact
      refine Or.inr ⟨y / (83 * (k : ℚ_[83])), k, ?_, Or.inr hkres⟩
      field_simp
      linear_combination -hfact
    · -- `x ≢ e (mod 83²)`: `v(x − e) = 1`
      left
      have hres' : PadicInt.toZMod (xZ - u83) ≠ 0 := by
        rw [map_sub, toZMod_u83, sub_ne_zero]
        exact hres
      have h := valuation_coe_eq_zero_of_toZMod_ne_zero83 hres'
      have h0 := coe_ne_zero_of_toZMod_ne_zero83 hres'
      rw [PadicInt.coe_sub] at h h0
      rw [show x - e83 = 83 * ((xZ : ℚ_[83]) - u) by rw [hx83, he]; ring,
        Padic.valuation_mul h83 h0, h, valuation_eightythree]
      exact odd_one
  · -- `v(x) ≤ 0`: `h(x) = x² t₀` with `t₀ ≡ 1`
    have hx1 : 83⁻¹ < ‖x‖ := by
      rw [not_le, norm_div, norm_eightythree, div_inv_eq_mul] at hxn
      rw [inv_lt_iff_one_lt_mul₀' (by norm_num)]
      linarith
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx1
      norm_num at hx1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu1 : ‖u‖ ≤ 1 := PadicInt.norm_le_one u83
    have ha : ‖e83 - 332‖ ≤ 83⁻¹ := by
      have hc : ‖u - 4‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u83 - 4)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_sub]
        rfl
      rw [show e83 - 332 = 83 * (u - 4) by rw [he]; ring, norm_mul, norm_eightythree]
      calc 83⁻¹ * ‖u - 4‖ ≤ 83⁻¹ * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 83⁻¹ := mul_one _
    have hb : ‖e83 ^ 2 - 332 * e83 - 992016‖ ≤ 83⁻¹ ^ 2 := by
      have hc : ‖u ^ 2 - 4 * u - 144‖ ≤ 1 := by
        have h := PadicInt.norm_le_one (u83 ^ 2 - 4 * u83 - 144)
        rw [PadicInt.norm_def] at h
        convert h using 2
        simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
        rfl
      rw [show e83 ^ 2 - 332 * e83 - 992016 = 83 ^ 2 * (u ^ 2 - 4 * u - 144) by rw [he]; ring,
        norm_mul, norm_pow, norm_eightythree]
      calc 83⁻¹ ^ 2 * ‖u ^ 2 - 4 * u - 144‖ ≤ 83⁻¹ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hc (by norm_num)
        _ = 83⁻¹ ^ 2 := mul_one _
    set δ : ℚ_[83] := (e83 - 332) / x + (e83 ^ 2 - 332 * e83 - 992016) / x ^ 2 with hδ
    have hδ1 : ‖δ‖ < 1 := by
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ ?_)
      · rw [norm_div, div_lt_one hxpos]
        linarith
      · rw [norm_div, norm_pow, div_lt_one (by positivity)]
        calc ‖e83 ^ 2 - 332 * e83 - 992016‖ ≤ 83⁻¹ ^ 2 := hb
          _ < ‖x‖ ^ 2 := by gcongr
    have ht1 : ‖1 + δ‖ ≤ 1 := by
      refine (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_one]) hδ1.le)
    let t₀ : ℤ_[83] := ⟨1 + δ, ht1⟩
    have ht₀ : (t₀ : ℚ_[83]) = 1 + δ := rfl
    have ht₀res : PadicInt.toZMod t₀ = 1 := by
      have h0 : PadicInt.toZMod (t₀ - 1) = 0 := by
        rw [toZMod_eq_zero_iff_norm_lt_one83, PadicInt.norm_def, PadicInt.coe_sub, ht₀,
          PadicInt.coe_one, add_sub_cancel_left]
        exact hδ1
      rwa [map_sub, map_one, sub_eq_zero] at h0
    have ht0 : (t₀ : ℚ_[83]) ≠ 0 := coe_ne_zero_of_toZMod_ne_zero83 (by rw [ht₀res]; decide)
    have hh : x ^ 2 + (e83 - 332) * x + (e83 ^ 2 - 332 * e83 - 992016) = x ^ 2 * (t₀ : ℚ_[83]) := by
      rw [ht₀, hδ]
      field_simp
      ring
    rw [hh] at hfact
    refine Or.inr ⟨y / (x * (t₀ : ℚ_[83])), t₀, ?_, Or.inl ht₀res⟩
    field_simp
    linear_combination -hfact

/-- At the 2-torsion point `x = e`, the Kummer image `f'(e) = 83² g'(u)`, `g'(u) ≡ 29`, is good. -/
theorem goodAt83_deriv_e83 : GoodAt83 (3 * e83 ^ 2 - 664 * e83 - 992016) := by
  refine Or.inr ⟨83, 3 * u83 ^ 2 - 8 * u83 - 144, ?_, Or.inr ?_⟩
  · have hcoe : ((3 * u83 ^ 2 - 8 * u83 - 144 : ℤ_[83]) : ℚ_[83]) =
        3 * (u83 : ℚ_[83]) ^ 2 - 8 * (u83 : ℚ_[83]) - 144 := by
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow]
      rfl
    rw [hcoe, e83]
    ring
  · simp only [map_sub, map_mul, map_pow, map_ofNat, toZMod_u83]
    decide

end EightyThree

/-! ### 3. The local condition at `ℚ₈₃` -/

section Local83

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance factPrime83_2 : Fact (Nat.Prime 83) := ⟨by norm_num⟩

/-- The place `83` of `ℚ`. -/
noncomputable def placeEightyThree : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨83, by norm_num⟩

/-- The `ℚ`-algebra equivalence `placeEightyThree.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[83]`. -/
noncomputable def completionEightyThreeEquiv :
    placeEightyThree.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[83] :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨83, by norm_num⟩).symm.toAlgEquiv

/-- Evaluation of `(W ⁄ ℚ₈₃).A` at `e`, composed with `completionEightyThreeEquiv`. -/
noncomputable def evE83 :
    (modelW.baseChange (placeEightyThree.adicCompletion ℚ)).toAffine.A →+* ℚ_[83] :=
  AdjoinRoot.lift completionEightyThreeEquiv.toRingHom e83 (by
    have hmap : (modelW.baseChange (placeEightyThree.adicCompletion ℚ)).toAffine.f.map
        completionEightyThreeEquiv.toRingHom =
        (modelW.baseChange ℚ_[83]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, baseChange_f, f_modelW]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    simp only [map_neg, map_ofNat]
    linear_combination e83_eq)

theorem evE83_comp_mapA (p : modelW.toAffine.f.Factors) :
    evE83.comp (modelW.toAffine.mapA (placeEightyThree.adicCompletion ℚ)) =
      (ev83 p).comp (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f p).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : modelW.toAffine.mapA (placeEightyThree.adicCompletion ℚ)
        (AdjoinRoot.root modelW.toAffine.f) =
        AdjoinRoot.root (modelW.baseChange (placeEightyThree.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
        (AdjoinRoot.root modelW.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, evE83, AdjoinRoot.lift_root, ev83_root]

open scoped Classical in
/-- **The local claim at 83**: for every class in the local image at `ℚ₈₃`, the
`ℚ₈₃`-component `ev₈₃` of the Kummer image is good. -/
theorem goodAt83_ev83_of_localCondition (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeEightyThree.adicCompletion ℚ)) :
    GoodAt83 (ev83 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A))) := by
  let L := placeEightyThree.adicCompletion ℚ
  let E := completionEightyThreeEquiv
  have hev : ev83 p (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A)) =
      evE83 (modelW.toAffine.mapA L (u : modelW.toAffine.A)) :=
    (RingHom.congr_fun (evE83_comp_mapA p) (u : modelW.toAffine.A)).symm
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
      GoodAt83 (evE83 (a : (modelW.baseChange L).toAffine.A)) →
      GoodAt83 (evE83 (modelW.toAffine.mapA L (u : modelW.toAffine.A))) := by
    intro a ha hs
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (modelW.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (modelW.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evE83 (x : (modelW.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow] at hv
    have hz0 : evE83 (z : (modelW.baseChange L).toAffine.A) ≠ 0 := (z.isUnit.map evE83).ne_zero
    rw [hv]
    exact goodAt83_mul_sq hs hz0
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    refine good_of_eq hP' ?_
    rw [Units.val_one, map_one]
    exact goodAt83_one
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[83] := E x
    set y' : ℚ_[83] := E y
    have hevalf : E ((modelW.baseChange L).toAffine.f.eval x) =
        x' ^ 3 - 332 * x' ^ 2 - 992016 * x' + 539766928 := by
      rw [baseChange_f, f_modelW]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
      rw [E.commutes, E.commutes, E.commutes]
      simp only [map_neg, map_ofNat]
      ring
    have heq' : y' ^ 2 = x' ^ 3 - 332 * x' ^ 2 - 992016 * x' + 539766928 := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg E heqL
      rw [hevalf, map_pow] at h1
      exact h1.symm
    have hev_mk : ∀ q : L[X],
        evE83 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f q) =
          (q.map E.toRingHom).eval e83 := fun q => by
      rw [evE83, AdjoinRoot.lift_mk, Polynomial.eval_map]
    have hC : evE83 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f (C x)) = x' := by
      rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]
      rfl
    have hX : evE83 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f X) = e83 := by
      rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
    by_cases hfx : (modelW.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine good_of_eq hP' ?_
      have hfx' : x' ^ 3 - 332 * x' ^ 2 - 992016 * x' + 539766928 = 0 := by
        rw [← hevalf, hfx, map_zero]
      have hfc : evE83 (AdjoinRoot.mk (modelW.baseChange L).toAffine.f
            ((modelW.baseChange L).toAffine.fCofactor x)) =
          e83 ^ 2 + (x' + -332) * e83 + (x' ^ 2 + -332 * x' + -992016) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : E.toRingHom (modelW.baseChange L).toAffine.a₂ = -332 := by
          change E (algebraMap ℚ L (-332)) = -332
          rw [E.commutes]
          norm_num
        have ha4 : E.toRingHom (modelW.baseChange L).toAffine.a₄ = -992016 := by
          change E (algebraMap ℚ L (-992016)) = -992016
          rw [E.commutes]
          norm_num
        have hx : E.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evE83, map_sub evE83, hC, hX, hfc]
      by_cases hxe : x' = e83
      · -- `x = e`: the value is `f'(e)`
        rw [hxe, show e83 - e83 + (e83 ^ 2 + (e83 + -332) * e83 + (e83 ^ 2 + -332 * e83 + -992016)) =
            3 * e83 ^ 2 - 664 * e83 - 992016 by ring]
        exact goodAt83_deriv_e83
      · -- another root: the cofactor vanishes and the value is `x − e`
        have hh : x' ^ 2 + (e83 - 332) * x' + (e83 ^ 2 - 332 * e83 - 992016) = 0 := by
          have hprod : (x' - e83) * (x' ^ 2 + (e83 - 332) * x' +
              (e83 ^ 2 - 332 * e83 - 992016)) = 0 := by
            linear_combination hfx' - e83_eq
          exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxe)
        have h := goodAt83_sub_e83 heq' hxe
        convert h using 1
        linear_combination hh
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine good_of_eq hP' ?_
      rw [IsUnit.unit_spec, map_sub, map_sub evE83, hC, hX]
      have hxe : x' ≠ e83 := by
        intro h
        apply hfx
        apply E.injective
        rw [hevalf, map_zero, h]
        exact e83_eq
      exact goodAt83_sub_e83 heq' hxe

open scoped Classical in
/-- **The class of `θ + 1` fails the local condition at 83**: a unit of `A` whose component is
`(θ + 1) z²` has `ev₈₃`-component `(θ₈₃ + 1) ev₈₃(z)²`, which is not good. -/
theorem false_of_localCondition_of_projFactor_eq (p : modelW.toAffine.f.Factors)
    {u : modelW.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelW.toAffine.M) ∈
      modelW.toAffine.localCondition (placeEightyThree.adicCompletion ℚ))
    {z : AdjoinRoot (p : ℚ[X])} (hz : z ≠ 0)
    (h : AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f p
      (u : modelW.toAffine.A) = ((thetaW p : AdjoinRoot (p : ℚ[X])) + 1) * z ^ 2) : False := by
  have hg := goodAt83_ev83_of_localCondition p hu
  rw [h, map_mul, map_add, map_one, map_pow, ev83_thetaW] at hg
  have hz' : ev83 p z ≠ 0 := (map_ne_zero (ev83 p)).mpr hz
  have hg' := goodAt83_mul_sq hg (inv_ne_zero hz')
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz', one_pow, mul_one] at hg'
  exact not_goodAt83_theta83_add_one hg'

end Local83

end TauTrack.RankTwoTwist.P19m83.Descent
