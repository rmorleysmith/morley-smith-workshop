/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Bridge37b.LBounds
import TauTrack.Szpiro.RealPeriodPositive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# `5/6 ≤ ω ≤ 3/2` for the least positive real period `ω` of 37b1

Let `ω > 0` generate the real points of the period lattice `Λ` of 37b1, with invariants
`g₂ = c₄/12 = 280/3`, `g₃ = c₆/216 = 4537/27`, and let `C(X) = 4X³ − g₂X − g₃`. Then
`e = ℘(ω/2)` is the largest real root of `C` and `∫_e^∞ dX/√C(X) = ω/2` (Weierstrass's
substitution `X = ℘(t)`, `Szpiro/RealPeriodPositive.lean`).

* `reP_half_bounds`: `27/5 < e < 144/25`, since `C(27/5) < 0 < C(144/25)` and `C` is increasing
  on `[3, ∞)`.
* **Lower bound** (`omega37b_ge`): `C(X) ≤ 4X³` for `X > 0`, so
  `ω/2 ≥ ∫_{144/25}^∞ dX/√(4X³) = 5/12`.
* **Upper bound** (`omega37b_le`): `C(e + u) = u·(4u² + 12eu + 12e² − g₂) ≥ u·(4u² + 256)`, so
  `ω/2 ≤ ∫_0^4 du/(16√u) + ∫_4^∞ du/√(4u³) = 1/4 + 1/2`.

(Numerically `ω = 1.08852…` and `e = 5.534…`; not asserted.)

## Main results

* `lintegral_Ioi_inv_sqrt_mul_cube`: `∫_a^∞ dx/√(Cx³) = 2/√(Ca)`.
* `setLIntegral_Ioi_comp_sub`: `∫_e^∞ G(X − e) dX = ∫_0^∞ G(u) du`.
* `omega37b_ge`, `omega37b_le`: **`5/6 ≤ ω ≤ 3/2`.**
-/

open Complex Real Set Filter Topology MeasureTheory TauCeti
open scoped PeriodPair ENNReal

noncomputable section

namespace TauTrack.Bridge37b

open TauTrack.BSDLadder.EichlerShimura37b TauTrack.HeegnerBridge.Instances TauTrack.Szpiro.RealPeriod

/-! ### Two integrals -/

/-- `∫_a^∞ dx/√(C x³) = 2/√(Ca)`. -/
theorem lintegral_Ioi_inv_sqrt_mul_cube {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (√(C * x ^ 3))⁻¹ = ENNReal.ofReal (2 / √(C * a)) := by
  have hfn_eq : ∀ x ∈ Ioi a, (√(C * x ^ 3))⁻¹ = (√C)⁻¹ * x ^ (-3 / 2 : ℝ) := by
    intro x (hx : a < x)
    have hx0 : 0 < x := ha.trans hx
    rw [Real.sqrt_mul hC.le, mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx0.le, ← Real.rpow_neg hx0.le]
    congr 1
    norm_num
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ (√C)⁻¹ * x ^ (-3 / 2 : ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) ha).const_mul _
  have hint_sqrt : IntegrableOn (fun x : ℝ ↦ (√(C * x ^ 3))⁻¹) (Ioi a) :=
    hint_rpow.congr_fun (fun x hx ↦ (hfn_eq x hx).symm) measurableSet_Ioi
  have hboch : ∫ x in Ioi a, (√(C * x ^ 3))⁻¹ = 2 / √(C * a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfn_eq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) ha]
    have ha_pow : a ^ (-3 / 2 + 1 : ℝ) = (√a)⁻¹ := by
      rw [show (-3 / 2 + 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ha.le,
        ← Real.sqrt_eq_rpow]
    rw [ha_pow, Real.sqrt_mul hC.le]
    have hsqC : √C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    have hsqa : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    field_simp
    norm_num
  rw [← hboch]
  exact (ofReal_integral_eq_lintegral_ofReal hint_sqrt
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))).symm

/-- `∫_0^4 du/(16√u) = 1/4`. -/
theorem lintegral_Ioc_inv_sqrt : ∫⁻ u in Ioc (0 : ℝ) 4, ENNReal.ofReal (1 / 16 * u ^ (-(1 / 2) : ℝ)) =
    ENNReal.ofReal (1 / 4) := by
  have hii := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 4)
    (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hint : IntegrableOn (fun u : ℝ ↦ 1 / 16 * u ^ (-(1 / 2) : ℝ)) (Ioc 0 4) :=
    hii.1.const_mul _
  have hval : ∫ u in Ioc (0 : ℝ) 4, 1 / 16 * u ^ (-(1 / 2) : ℝ) = 1 / 4 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num),
      integral_rpow (Or.inl (by norm_num))]
    have h4 : (4 : ℝ) ^ (-(1 / 2) + 1 : ℝ) = 2 := by
      rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h0 : (0 : ℝ) ^ (-(1 / 2) + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [h4, h0]
    norm_num
  rw [← hval]
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
    fun u hu ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg hu.1.le _))).symm

/-- `∫_e^∞ G(X − e) dX = ∫_0^∞ G(u) du`. -/
theorem setLIntegral_Ioi_comp_sub (G : ℝ → ℝ≥0∞) (e : ℝ) :
    ∫⁻ X in Ioi e, G (X - e) = ∫⁻ u in Ioi 0, G u := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have h : (Ioi e).indicator (fun X ↦ G (X - e)) = fun X ↦ (Ioi (0 : ℝ)).indicator G (X - e) := by
    funext X
    simp only [indicator, mem_Ioi, sub_pos]
  rw [h, lintegral_sub_right_eq_self (fun u ↦ (Ioi (0 : ℝ)).indicator G u) e]

/-! ### The curve -/

section Omega

variable {ω : ℝ} (hω : S51.IsRealPeriod (E37bQ.baseChange ℂ).periodLattice.toAddSubgroup ω)
include hω

omit hω in
theorem periodPair_lattice37b : (periodPair E37bQ).lattice = (E37bQ.baseChange ℂ).periodLattice :=
  (exists_periodPair_baseChange E37bQ).choose_spec.1

theorem hreal37b : ∀ z ∈ (periodPair E37bQ).lattice, z.im = 0 → ∃ n : ℤ, z = n * ω := by
  rw [periodPair_lattice37b]
  exact hω.2.2

theorem hωL37b : (ω : ℂ) ∈ (periodPair E37bQ).lattice := by
  rw [periodPair_lattice37b]
  exact hω.2.1

/-- `e = ℘(ω/2)`. -/
abbrev e37 : ℝ := reP (periodPair E37bQ) (ω / 2)

theorem cubic_e37 : 4 * e37 (ω := ω) ^ 3 - 1120 / 12 * e37 (ω := ω) - 36296 / 216 = 0 :=
  cubic_reP_half _ hω.1 (hreal37b hω) (hωL37b hω) g₂_E37bQ g₃_E37bQ

theorem cubic_pos_e37 {X : ℝ} (hX : e37 (ω := ω) < X) : 0 < 4 * X ^ 3 - 1120 / 12 * X - 36296 / 216 :=
  cubic_pos_of_reP_half_lt _ hω.1 (hreal37b hω) (hωL37b hω) g₂_E37bQ g₃_E37bQ hX

theorem lintegral_e37 : ∫⁻ X in Ioi (e37 (ω := ω)),
    ENNReal.ofReal (√(4 * X ^ 3 - 1120 / 12 * X - 36296 / 216))⁻¹ = ENNReal.ofReal (ω / 2) :=
  setLIntegral_Ioi_inv_sqrt_cubic _ hω.1 (hreal37b hω) (hωL37b hω) g₂_E37bQ g₃_E37bQ

/-- **`27/5 < ℘(ω/2) < 144/25`.** -/
theorem e37_bounds : 27 / 5 < e37 (ω := ω) ∧ e37 (ω := ω) < 144 / 25 := by
  have hroot := cubic_e37 hω
  constructor
  · by_contra h
    rcases (not_lt.mp h).lt_or_eq with h' | h'
    · have := cubic_pos_e37 hω h'
      norm_num at this
    · rw [h'] at hroot
      norm_num at hroot
  · by_contra h
    have h' : 144 / 25 ≤ e37 (ω := ω) := not_lt.mp h
    set e := e37 (ω := ω)
    have hd : 4 * e ^ 3 - 1120 / 12 * e - 36296 / 216 -
        (4 * (144 / 25) ^ 3 - 1120 / 12 * (144 / 25) - 36296 / 216) =
        (e - 144 / 25) * (4 * (e ^ 2 + e * (144 / 25) + (144 / 25) ^ 2) - 1120 / 12) := by ring
    have h1 : 0 ≤ (e - 144 / 25) * (4 * (e ^ 2 + e * (144 / 25) + (144 / 25) ^ 2) - 1120 / 12) :=
      mul_nonneg (by linarith) (by nlinarith)
    have h2 : (0 : ℝ) < 4 * (144 / 25) ^ 3 - 1120 / 12 * (144 / 25) - 36296 / 216 := by norm_num
    linarith

/-- **`ω ≥ 5/6`**: `C(X) ≤ 4X³` for `X > 0` and `ω/2 ≥ ∫_{144/25}^∞ dX/√(4X³) = 5/12`. -/
theorem omega37b_ge : 5 / 6 ≤ ω := by
  obtain ⟨-, he⟩ := e37_bounds hω
  have hsub : ∫⁻ X in Ioi (144 / 25 : ℝ), ENNReal.ofReal (√(4 * X ^ 3))⁻¹ ≤
      ENNReal.ofReal (ω / 2) := by
    rw [← lintegral_e37 hω]
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi he.le))
    refine setLIntegral_mono' measurableSet_Ioi fun X (hX : 144 / 25 < X) ↦ ?_
    refine ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.sqrt_pos.mpr (cubic_pos_e37 hω (he.trans hX)))
      (Real.sqrt_le_sqrt ?_))
    have hX0 : 0 < X := by linarith
    nlinarith
  rw [lintegral_Ioi_inv_sqrt_mul_cube (by norm_num) (by norm_num)] at hsub
  have hs : √(4 * (144 / 25) : ℝ) = 24 / 5 := by
    rw [show (4 * (144 / 25) : ℝ) = (24 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at hsub
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith [hω.1])).mp hsub
  linarith

/-- **`ω ≤ 3/2`**: `C(e + u) ≥ u(4u² + 256)`, and
`ω/2 ≤ ∫_0^4 du/(16√u) + ∫_4^∞ du/√(4u³) = 3/4`. -/
theorem omega37b_le : ω ≤ 3 / 2 := by
  obtain ⟨he1, -⟩ := e37_bounds hω
  have hroot := cubic_e37 hω
  set e := e37 (ω := ω)
  set H : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (√(u * (4 * u ^ 2 + 256)))⁻¹ with hH
  have hstep1 : ENNReal.ofReal (ω / 2) ≤ ∫⁻ u in Ioi 0, H u := by
    rw [← lintegral_e37 hω, ← setLIntegral_Ioi_comp_sub H e]
    refine setLIntegral_mono' measurableSet_Ioi fun X (hX : e < X) ↦ ?_
    have hu : 0 < X - e := sub_pos.mpr hX
    refine ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt ?_))
    have hfac : 4 * X ^ 3 - 1120 / 12 * X - 36296 / 216 =
        (X - e) * (4 * (X - e) ^ 2 + 12 * e * (X - e) + 12 * e ^ 2 - 1120 / 12) := by
      linear_combination hroot
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    nlinarith [mul_pos (by linarith : (0 : ℝ) < e) hu]
  have hsplit : ∫⁻ u in Ioi 0, H u ≤
      (∫⁻ u in Ioc (0 : ℝ) 4, H u) + ∫⁻ u in Ioi (4 : ℝ), H u := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 4)]
    exact lintegral_union_le _ _ _
  have hA : ∫⁻ u in Ioc (0 : ℝ) 4, H u ≤ ENNReal.ofReal (1 / 4) := by
    rw [← lintegral_Ioc_inv_sqrt]
    refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
    have hu0 := hu.1
    have hr : u ^ (-(1 / 2) : ℝ) = (√u)⁻¹ := by
      rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
    rw [hr]
    have hs : √(256 * u) = 16 * √u := by
      rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsu := Real.sqrt_pos.mpr hu0
    calc (√(u * (4 * u ^ 2 + 256)))⁻¹ ≤ (√(256 * u))⁻¹ :=
          inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith))
      _ = 1 / 16 * (√u)⁻¹ := by rw [hs]; field_simp
  have hB : ∫⁻ u in Ioi (4 : ℝ), H u ≤ ENNReal.ofReal (1 / 2) := by
    have h := lintegral_Ioi_inv_sqrt_mul_cube (a := 4) (C := 4) (by norm_num) (by norm_num)
    have hs : √(4 * 4 : ℝ) = 4 := by
      rw [show (4 * 4 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs, show (2 / 4 : ℝ) = 1 / 2 by norm_num] at h
    rw [← h]
    refine setLIntegral_mono' measurableSet_Ioi fun u (hu : 4 < u) ↦ ENNReal.ofReal_le_ofReal ?_
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith))
  have htot : ENNReal.ofReal (ω / 2) ≤ ENNReal.ofReal (3 / 4) := by
    calc ENNReal.ofReal (ω / 2) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) :=
          hstep1.trans (hsplit.trans (add_le_add hA hB))
      _ = ENNReal.ofReal (3 / 4) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp htot
  linarith

end Omega

end TauTrack.Bridge37b
