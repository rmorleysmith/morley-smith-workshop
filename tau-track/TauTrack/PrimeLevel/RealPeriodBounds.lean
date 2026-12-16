/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PeriodBridge.CentralValue
import TauTrack.Szpiro.RealPeriodPositive
import TauTrack.HeegnerBridge.Instances.GenusOneFricke
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# General upper and lower bounds on `W.minimalRealPeriod` (both `Δ < 0` and `Δ > 0`)

Extends `PrimeLevelBridge.minimalRealPeriod_ge_of_two_bounds` (`Δ < 0` lower bound) with:

* `minimalRealPeriod_ge_of_two_bounds_pos`: two-interval lower bound for `Δ > 0` (`Ω = 2 ω`,
  e.g. `443a1` and `557a1`);
* `minimalRealPeriod_le_of_shift_bounds_neg`: shifted-origin upper bound for `Δ < 0` (`Ω = ω`,
  e.g. `571a1`, where `3 Ω < L(f, 1) < 5 Ω` fixes `L/Ω = 4`);
* `minimalRealPeriod_le_of_shift_bounds_pos`: shifted-origin upper bound for `Δ > 0` (`Ω = 2 ω`,
  where `Ω < 2 L(f, 1) < 3 Ω` fixes `L/Ω = 1`).
-/

open Complex MeasureTheory Set WeierstrassCurve
open TauTrack.PeriodBridge TauTrack.Szpiro.RealPeriod TauTrack.HeegnerBridge.Instances
open scoped ENNReal

noncomputable section

namespace TauTrack.PrimeLevel

private theorem lintegral_Ioi_inv_sqrt_mul_cube_shift' {a s C : ℝ} (hs : s < a) (hC : 0 < C) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (√(C * (x - s) ^ 3))⁻¹ = ENNReal.ofReal (2 / √(C * (a - s))) := by
  have hshift : ∫⁻ x in Ioi a, ENNReal.ofReal (√(C * (x - s) ^ 3))⁻¹ =
      ∫⁻ u in Ioi (a - s), ENNReal.ofReal (√(C * u ^ 3))⁻¹ := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have h : (Ioi a).indicator (fun x ↦ ENNReal.ofReal (√(C * (x - s) ^ 3))⁻¹) =
        fun x ↦ (Ioi (a - s)).indicator (fun u ↦ ENNReal.ofReal (√(C * u ^ 3))⁻¹) (x - s) := by
      funext x; simp only [indicator, mem_Ioi]; split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 (by linarith)
      · exfalso; exact h1 (by linarith)
      · rfl
    rw [h, lintegral_sub_right_eq_self]
  rw [hshift]
  set d : ℝ := a - s
  have hd : 0 < d := sub_pos.mpr hs
  have hfn_eq : ∀ u ∈ Ioi d, (√(C * u ^ 3))⁻¹ = (√C)⁻¹ * u ^ (-3 / 2 : ℝ) := fun u hu ↦ by
    have hu0 : 0 < u := hd.trans hu
    rw [Real.sqrt_mul hC.le, mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu0.le, ← Real.rpow_neg hu0.le]
    congr 1; norm_num
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ (√C)⁻¹ * u ^ (-3 / 2 : ℝ)) (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hd).const_mul _
  have hint_sqrt : IntegrableOn (fun u : ℝ ↦ (√(C * u ^ 3))⁻¹) (Ioi d) :=
    hint_rpow.congr_fun (fun u hu ↦ (hfn_eq u hu).symm) measurableSet_Ioi
  have hboch : ∫ u in Ioi d, (√(C * u ^ 3))⁻¹ = 2 / √(C * d) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfn_eq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hd]
    have hd_pow : d ^ (-3 / 2 + 1 : ℝ) = (√d)⁻¹ := by
      rw [show (-3 / 2 + 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hd.le,
        ← Real.sqrt_eq_rpow]
    rw [hd_pow, Real.sqrt_mul hC.le]
    have hsqC : √C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    have hsqd : √d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    field_simp; norm_num
  rw [← hboch]
  exact (ofReal_integral_eq_lintegral_ofReal hint_sqrt
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
      inv_nonneg.mpr (Real.sqrt_nonneg _))).symm

private theorem lintegral_Ioo_inv_sqrt_shift' {a₁ a₂ M₁ : ℝ} (ha : a₁ ≤ a₂) (hM₁ : 0 < M₁) :
    ∫⁻ x in Ioo a₁ a₂, ENNReal.ofReal (√(M₁ * (x - a₁)))⁻¹ =
      ENNReal.ofReal (2 * √(a₂ - a₁) / √M₁) := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · simp
  have hshift : ∫⁻ x in Ioo a₁ a₂, ENNReal.ofReal (√(M₁ * (x - a₁)))⁻¹ =
      ∫⁻ u in Ioo 0 (a₂ - a₁), ENNReal.ofReal (√(M₁ * u))⁻¹ := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    have h : (Ioo a₁ a₂).indicator (fun x ↦ ENNReal.ofReal (√(M₁ * (x - a₁)))⁻¹) =
        fun x ↦ (Ioo 0 (a₂ - a₁)).indicator (fun u ↦ ENNReal.ofReal (√(M₁ * u))⁻¹) (x - a₁) := by
      funext x; simp only [indicator, mem_Ioo]; split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨by linarith, by linarith⟩
      · exfalso; exact h1 ⟨by linarith, by linarith⟩
      · rfl
    rw [h, lintegral_sub_right_eq_self]
  rw [hshift, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  set d : ℝ := a₂ - a₁
  have hd : 0 < d := sub_pos.mpr hlt
  have hfn : ∀ u ∈ Ioc (0 : ℝ) d, (√(M₁ * u))⁻¹ = (√M₁)⁻¹ * u ^ (-(1 / 2) : ℝ) := fun u hu ↦ by
    rw [Real.sqrt_mul hM₁.le, mul_inv, Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
  have hii := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := d)
    (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ (√M₁)⁻¹ * u ^ (-(1 / 2) : ℝ)) (Ioc 0 d) :=
    hii.1.const_mul _
  have hint_sqrt : IntegrableOn (fun u : ℝ ↦ (√(M₁ * u))⁻¹) (Ioc 0 d) :=
    hint_rpow.congr_fun (fun u hu ↦ (hfn u hu).symm) measurableSet_Ioc
  have hval : ∫ u in Ioc (0 : ℝ) d, (√(M₁ * u))⁻¹ = 2 * √d / √M₁ := by
    rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_const_mul,
      ← intervalIntegral.integral_of_le hd.le, integral_rpow (Or.inl (by norm_num))]
    have h0 : (0 : ℝ) ^ (-(1 / 2) + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have hd_pow : d ^ (-(1 / 2) + 1 : ℝ) = √d := by
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hd_pow, h0]
    have hsqM : √M₁ ≠ 0 := (Real.sqrt_pos.mpr hM₁).ne'
    field_simp [hsqM]; norm_num
  rw [← hval]
  exact (ofReal_integral_eq_lintegral_ofReal hint_sqrt
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦
      inv_nonneg.mpr (Real.sqrt_nonneg _))).symm

private theorem isRealPeriod_ge_of_two_bounds (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {g₂ g₃ : ℝ} (hg₂ : (periodPair W).g₂ = (g₂ : ℂ)) (hg₃ : (periodPair W).g₃ = (g₃ : ℂ))
    {a₁ a₂ s M₁ M₂ B : ℝ} (ha : a₁ ≤ a₂) (hs : s < a₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hpos : ∀ X : ℝ, a₁ < X → 0 < 4 * X ^ 3 - g₂ * X - g₃)
    (h1 : ∀ X ∈ Ioo a₁ a₂, 4 * X ^ 3 - g₂ * X - g₃ ≤ M₁ * (X - a₁))
    (h2 : ∀ X ∈ Ioi a₂, 4 * X ^ 3 - g₂ * X - g₃ ≤ M₂ * (X - s) ^ 3)
    (hB : B ≤ 4 * √(a₂ - a₁) / √M₁ + 4 / √(M₂ * (a₂ - s))) :
    B ≤ (exists_isRealPeriod_periodLattice W).choose := by
  set ω : ℝ := (exists_isRealPeriod_periodLattice W).choose
  have hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω :=
    (exists_isRealPeriod_periodLattice W).choose_spec
  have hlat : (periodPair W).lattice = (W.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange W).choose_spec.1
  have hreal : ∀ z ∈ (periodPair W).lattice, z.im = 0 → ∃ n : ℤ, z = n * ω := by
    rw [hlat]; exact hω.2.2
  have hmem : (ω : ℂ) ∈ (periodPair W).lattice := by rw [hlat]; exact hω.2.1
  set e : ℝ := reP (periodPair W) (ω / 2)
  have hroot : 4 * e ^ 3 - g₂ * e - g₃ = 0 := cubic_reP_half _ hω.1 hreal hmem hg₂ hg₃
  have he_le : e ≤ a₁ := by
    by_contra hgt
    exact (hpos e (not_le.mp hgt)).ne' hroot
  have hint := setLIntegral_Ioi_inv_sqrt_cubic _ hω.1 hreal hmem hg₂ hg₃
  change ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ =
    ENNReal.ofReal (ω / 2) at hint
  have hdisj : Disjoint (Ioo a₁ a₂) (Ioi a₂) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [mem_Ioo] at hx1; rw [mem_Ioi] at hx2; linarith
  have hsub : Ioo a₁ a₂ ∪ Ioi a₂ ⊆ Ioi e :=
    Set.union_subset (fun x hx ↦ lt_of_le_of_lt he_le hx.1)
      (fun x hx ↦ lt_of_le_of_lt (he_le.trans ha) hx)
  have hmono1 : ∫⁻ X in Ioo a₁ a₂, ENNReal.ofReal (√(M₁ * (X - a₁)))⁻¹ ≤
      ∫⁻ X in Ioo a₁ a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ := by
    refine setLIntegral_mono' measurableSet_Ioo fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
    exact inv_anti₀ (Real.sqrt_pos.mpr (hpos X hX.1)) (Real.sqrt_le_sqrt (h1 X hX))
  have hmono2 : ∫⁻ X in Ioi a₂, ENNReal.ofReal (√(M₂ * (X - s) ^ 3))⁻¹ ≤
      ∫⁻ X in Ioi a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ := by
    refine setLIntegral_mono' measurableSet_Ioi fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
    exact inv_anti₀ (Real.sqrt_pos.mpr (hpos X (lt_of_le_of_lt ha hX)))
      (Real.sqrt_le_sqrt (h2 X hX))
  have hsum : ENNReal.ofReal (2 * √(a₂ - a₁) / √M₁ + 2 / √(M₂ * (a₂ - s))) ≤
      ENNReal.ofReal (ω / 2) := by
    calc ENNReal.ofReal (2 * √(a₂ - a₁) / √M₁ + 2 / √(M₂ * (a₂ - s)))
        = ENNReal.ofReal (2 * √(a₂ - a₁) / √M₁) + ENNReal.ofReal (2 / √(M₂ * (a₂ - s))) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
      _ = (∫⁻ X in Ioo a₁ a₂, ENNReal.ofReal (√(M₁ * (X - a₁)))⁻¹) +
          (∫⁻ X in Ioi a₂, ENNReal.ofReal (√(M₂ * (X - s) ^ 3))⁻¹) := by
            rw [lintegral_Ioo_inv_sqrt_shift' ha hM₁, lintegral_Ioi_inv_sqrt_mul_cube_shift' hs hM₂]
      _ ≤ (∫⁻ X in Ioo a₁ a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹) +
          (∫⁻ X in Ioi a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹) :=
            add_le_add hmono1 hmono2
      _ = ∫⁻ X in Ioo a₁ a₂ ∪ Ioi a₂, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ :=
            (lintegral_union measurableSet_Ioi hdisj).symm
      _ ≤ ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ :=
            lintegral_mono_set hsub
      _ = ENNReal.ofReal (ω / 2) := hint
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith [hω.1] : 0 ≤ ω / 2)).mp hsum
  have h2 : 4 * √(a₂ - a₁) / √M₁ + 4 / √(M₂ * (a₂ - s)) =
      2 * (2 * √(a₂ - a₁) / √M₁ + 2 / √(M₂ * (a₂ - s))) := by ring
  linarith

private theorem isRealPeriod_le_of_shift_bounds (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {g₂ g₃ : ℝ} (hg₂ : (periodPair W).g₂ = (g₂ : ℂ)) (hg₃ : (periodPair W).g₃ = (g₃ : ℂ))
    {e_lo e_hi a m₁ m₂ B : ℝ} (ha : 0 < a) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (he_lo : 4 * e_lo ^ 3 - g₂ * e_lo - g₃ ≤ 0)
    (he_hi : ∀ X : ℝ, e_hi ≤ X → 0 < 4 * X ^ 3 - g₂ * X - g₃)
    (h1 : ∀ e ∈ Icc e_lo e_hi, ∀ u ∈ Ioc (0 : ℝ) a,
      m₁ ≤ 4 * u ^ 2 + 12 * e * u + (12 * e ^ 2 - g₂))
    (h2 : ∀ e ∈ Icc e_lo e_hi, ∀ u ∈ Ioi a,
      m₂ * u ^ 2 ≤ 4 * u ^ 2 + 12 * e * u + (12 * e ^ 2 - g₂))
    (hB : 4 * √a / √m₁ + 4 / √(m₂ * a) ≤ B) :
    (exists_isRealPeriod_periodLattice W).choose ≤ B := by
  set ω : ℝ := (exists_isRealPeriod_periodLattice W).choose
  have hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω :=
    (exists_isRealPeriod_periodLattice W).choose_spec
  have hlat : (periodPair W).lattice = (W.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange W).choose_spec.1
  have hreal : ∀ z ∈ (periodPair W).lattice, z.im = 0 → ∃ n : ℤ, z = n * ω := by
    rw [hlat]; exact hω.2.2
  have hmem : (ω : ℂ) ∈ (periodPair W).lattice := by rw [hlat]; exact hω.2.1
  set e : ℝ := reP (periodPair W) (ω / 2)
  have hroot : 4 * e ^ 3 - g₂ * e - g₃ = 0 := cubic_reP_half _ hω.1 hreal hmem hg₂ hg₃
  have hpos_e : ∀ X : ℝ, e < X → 0 < 4 * X ^ 3 - g₂ * X - g₃ :=
    fun X hX ↦ cubic_pos_of_reP_half_lt _ hω.1 hreal hmem hg₂ hg₃ hX
  have he_ge : e_lo ≤ e := by
    by_contra hgt
    linarith [hpos_e e_lo (not_le.mp hgt)]
  have he_le : e ≤ e_hi := by
    by_contra hgt
    exact (he_hi e (not_le.mp hgt).le).ne' hroot
  have he_mem : e ∈ Icc e_lo e_hi := ⟨he_ge, he_le⟩
  have hint := setLIntegral_Ioi_inv_sqrt_cubic _ hω.1 hreal hmem hg₂ hg₃
  change ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ =
    ENNReal.ofReal (ω / 2) at hint
  have hshift : ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (√(u * (4 * u ^ 2 + 12 * e * u + (12 * e ^ 2 - g₂))))⁻¹ := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have h : (Ioi e).indicator (fun X ↦ ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹) =
        fun X ↦ (Ioi (0 : ℝ)).indicator
          (fun u ↦ ENNReal.ofReal (√(u * (4 * u ^ 2 + 12 * e * u + (12 * e ^ 2 - g₂))))⁻¹) (X - e) := by
      funext X; simp only [indicator, mem_Ioi]; split_ifs with h1' h2' h2'
      · congr 3
        linear_combination hroot
      · exfalso; exact h2' (by linarith)
      · exfalso; exact h1' (by linarith)
      · rfl
    rw [h, lintegral_sub_right_eq_self]
  set H : ℝ → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal (√(u * (4 * u ^ 2 + 12 * e * u + (12 * e ^ 2 - g₂))))⁻¹
  have hsplit : ∫⁻ u in Ioi (0 : ℝ), H u ≤ (∫⁻ u in Ioc (0 : ℝ) a, H u) + ∫⁻ u in Ioi a, H u := by
    rw [← Ioc_union_Ioi_eq_Ioi ha.le]
    exact lintegral_union_le _ _ _
  have hpart1 : ∫⁻ u in Ioc (0 : ℝ) a, H u ≤ ENNReal.ofReal (2 * √a / √m₁) := by
    have hIoo := lintegral_Ioo_inv_sqrt_shift' (a₁ := 0) (a₂ := a) (M₁ := m₁) ha.le hm₁
    rw [sub_zero, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hIoo
    simp_rw [sub_zero] at hIoo
    rw [← hIoo]
    refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
    refine inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hm₁ hu.1)) (Real.sqrt_le_sqrt ?_)
    have := h1 e he_mem u hu
    nlinarith [hu.1]
  have hpart2 : ∫⁻ u in Ioi a, H u ≤ ENNReal.ofReal (2 / √(m₂ * a)) := by
    have hIoi := lintegral_Ioi_inv_sqrt_mul_cube_shift' (a := a) (s := 0) (C := m₂) ha hm₂
    simp_rw [sub_zero] at hIoi
    rw [← hIoi]
    refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
    have hu0 : 0 < u := ha.trans hu
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    have := h2 e he_mem u hu
    nlinarith [hu0]
  have htot : ENNReal.ofReal (ω / 2) ≤ ENNReal.ofReal (2 * √a / √m₁ + 2 / √(m₂ * a)) := by
    calc ENNReal.ofReal (ω / 2)
        = ∫⁻ u in Ioi (0 : ℝ), H u := by rw [← hint, hshift]
      _ ≤ (∫⁻ u in Ioc (0 : ℝ) a, H u) + ∫⁻ u in Ioi a, H u := hsplit
      _ ≤ ENNReal.ofReal (2 * √a / √m₁) + ENNReal.ofReal (2 / √(m₂ * a)) :=
            add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (2 * √a / √m₁ + 2 / √(m₂ * a)) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
  have h2' : 4 * √a / √m₁ + 4 / √(m₂ * a) = 2 * (2 * √a / √m₁ + 2 / √(m₂ * a)) := by ring
  linarith

/-- **Universal real-period lower bound (`Δ > 0`, `Ω = 2 ω`)**:
splits `ω / 2 = ∫_e^∞ (4X³ − g₂X − g₃)^{-1/2} dX` over `Ioo a₁ a₂` and `Ioi a₂` and doubles. -/
theorem minimalRealPeriod_ge_of_two_bounds_pos (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : 0 < W.Δ)
    {g₂ g₃ : ℝ} (hg₂ : (periodPair W).g₂ = (g₂ : ℂ)) (hg₃ : (periodPair W).g₃ = (g₃ : ℂ))
    {a₁ a₂ s M₁ M₂ B : ℝ} (ha : a₁ ≤ a₂) (hs : s < a₂) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hpos : ∀ X : ℝ, a₁ < X → 0 < 4 * X ^ 3 - g₂ * X - g₃)
    (h1 : ∀ X ∈ Ioo a₁ a₂, 4 * X ^ 3 - g₂ * X - g₃ ≤ M₁ * (X - a₁))
    (h2 : ∀ X ∈ Ioi a₂, 4 * X ^ 3 - g₂ * X - g₃ ≤ M₂ * (X - s) ^ 3)
    (hB : B ≤ 8 * √(a₂ - a₁) / √M₁ + 8 / √(M₂ * (a₂ - s))) :
    B ≤ W.minimalRealPeriod := by
  set ω : ℝ := (exists_isRealPeriod_periodLattice W).choose
  have hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω :=
    (exists_isRealPeriod_periodLattice W).choose_spec
  have hmin_eq : W.minimalRealPeriod = 2 * ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq_two_mul W hΔ hω.1 hω.2.1 hω.2.2
  rw [hmin_eq]
  have hge := isRealPeriod_ge_of_two_bounds W hg₂ hg₃ ha hs hM₁ hM₂ hpos h1 h2
    (B := B / 2) (by
      have hdiv : 4 * √(a₂ - a₁) / √M₁ + 4 / √(M₂ * (a₂ - s)) =
          (8 * √(a₂ - a₁) / √M₁ + 8 / √(M₂ * (a₂ - s))) / 2 := by ring
      linarith)
  linarith

/-- **Universal real-period upper bound (`Δ < 0`, `Ω = ω`)**:
shifts the integral to `u = X − e > 0` and splits over `(0, a]` and `(a, ∞)`. -/
theorem minimalRealPeriod_le_of_shift_bounds_neg (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0)
    {g₂ g₃ : ℝ} (hg₂ : (periodPair W).g₂ = (g₂ : ℂ)) (hg₃ : (periodPair W).g₃ = (g₃ : ℂ))
    {e_lo e_hi a m₁ m₂ B : ℝ} (ha : 0 < a) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (he_lo : 4 * e_lo ^ 3 - g₂ * e_lo - g₃ ≤ 0)
    (he_hi : ∀ X : ℝ, e_hi ≤ X → 0 < 4 * X ^ 3 - g₂ * X - g₃)
    (h1 : ∀ e ∈ Icc e_lo e_hi, ∀ u ∈ Ioc (0 : ℝ) a,
      m₁ ≤ 4 * u ^ 2 + 12 * e * u + (12 * e ^ 2 - g₂))
    (h2 : ∀ e ∈ Icc e_lo e_hi, ∀ u ∈ Ioi a,
      m₂ * u ^ 2 ≤ 4 * u ^ 2 + 12 * e * u + (12 * e ^ 2 - g₂))
    (hB : 4 * √a / √m₁ + 4 / √(m₂ * a) ≤ B) :
    W.minimalRealPeriod ≤ B := by
  set ω : ℝ := (exists_isRealPeriod_periodLattice W).choose
  have hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω :=
    (exists_isRealPeriod_periodLattice W).choose_spec
  have hmin_eq : W.minimalRealPeriod = ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq W hΔ hω.1 hω.2.1 hω.2.2
  rw [hmin_eq]
  exact isRealPeriod_le_of_shift_bounds W hg₂ hg₃ ha hm₁ hm₂ he_lo he_hi h1 h2 hB

/-- **Universal real-period upper bound (`Δ > 0`, `Ω = 2 ω`)**:
shifts the integral to `u = X − e > 0`, splits over `(0, a]` and `(a, ∞)`, and doubles. -/
theorem minimalRealPeriod_le_of_shift_bounds_pos (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : 0 < W.Δ)
    {g₂ g₃ : ℝ} (hg₂ : (periodPair W).g₂ = (g₂ : ℂ)) (hg₃ : (periodPair W).g₃ = (g₃ : ℂ))
    {e_lo e_hi a m₁ m₂ B : ℝ} (ha : 0 < a) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (he_lo : 4 * e_lo ^ 3 - g₂ * e_lo - g₃ ≤ 0)
    (he_hi : ∀ X : ℝ, e_hi ≤ X → 0 < 4 * X ^ 3 - g₂ * X - g₃)
    (h1 : ∀ e ∈ Icc e_lo e_hi, ∀ u ∈ Ioc (0 : ℝ) a,
      m₁ ≤ 4 * u ^ 2 + 12 * e * u + (12 * e ^ 2 - g₂))
    (h2 : ∀ e ∈ Icc e_lo e_hi, ∀ u ∈ Ioi a,
      m₂ * u ^ 2 ≤ 4 * u ^ 2 + 12 * e * u + (12 * e ^ 2 - g₂))
    (hB : 8 * √a / √m₁ + 8 / √(m₂ * a) ≤ B) :
    W.minimalRealPeriod ≤ B := by
  set ω : ℝ := (exists_isRealPeriod_periodLattice W).choose
  have hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω :=
    (exists_isRealPeriod_periodLattice W).choose_spec
  have hmin_eq : W.minimalRealPeriod = 2 * ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq_two_mul W hΔ hω.1 hω.2.1 hω.2.2
  rw [hmin_eq]
  have hle := isRealPeriod_le_of_shift_bounds W hg₂ hg₃ ha hm₁ hm₂ he_lo he_hi h1 h2
    (B := B / 2) (by
      have hdiv : 4 * √a / √m₁ + 4 / √(m₂ * a) = (8 * √a / √m₁ + 8 / √(m₂ * a)) / 2 := by ring
      linarith)
  linarith

/-! ## Piecewise-box real-period lower bound (handles near-double-root curves such as `659a1`) -/

private theorem cubic_le_max_endpoints {g₂ g₃ a b X : ℝ}
    (ha0 : 0 ≤ a) (haX : a ≤ X) (hXb : X ≤ b) :
    4 * X ^ 3 - g₂ * X - g₃ ≤ max (4 * a ^ 3 - g₂ * a - g₃) (4 * b ^ 3 - g₂ * b - g₃) := by
  rcases eq_or_lt_of_le (haX.trans hXb) with rfl | hab
  · have hXa : X = a := le_antisymm hXb haX
    rw [hXa]; exact le_max_left _ _
  · set m := max (4 * a ^ 3 - g₂ * a - g₃) (4 * b ^ 3 - g₂ * b - g₃)
    have hma : 4 * a ^ 3 - g₂ * a - g₃ ≤ m := le_max_left _ _
    have hmb : 4 * b ^ 3 - g₂ * b - g₃ ≤ m := le_max_right _ _
    have hba : 0 < b - a := sub_pos.mpr hab
    have hconv : (b - a) * (4 * X ^ 3 - g₂ * X - g₃) ≤
        (b - X) * (4 * a ^ 3 - g₂ * a - g₃) + (X - a) * (4 * b ^ 3 - g₂ * b - g₃) := by
      have hid : ((b - X) * (4 * a ^ 3 - g₂ * a - g₃) + (X - a) * (4 * b ^ 3 - g₂ * b - g₃)) -
          (b - a) * (4 * X ^ 3 - g₂ * X - g₃) =
          4 * (b - a) * (b - X) * (X - a) * (X + a + b) := by ring
      have hnn : 0 ≤ 4 * (b - a) * (b - X) * (X - a) * (X + a + b) := by
        have h1 : 0 ≤ b - X := sub_nonneg.mpr hXb
        have h2 : 0 ≤ X - a := sub_nonneg.mpr haX
        have h3 : 0 ≤ X + a + b := by linarith
        positivity
      linarith
    have hsec : (b - X) * (4 * a ^ 3 - g₂ * a - g₃) + (X - a) * (4 * b ^ 3 - g₂ * b - g₃) ≤
        (b - a) * m := by
      have h1 : 0 ≤ b - X := sub_nonneg.mpr hXb
      have h2 : 0 ≤ X - a := sub_nonneg.mpr haX
      nlinarith
    nlinarith

private theorem lintegral_Ioi_ge_of_boxes {g₂ g₃ : ℝ} :
    ∀ (boxes : List (ℝ × ℝ × ℝ)) (e : ℝ),
      (∀ t ∈ boxes, 0 ≤ t.1 ∧ e ≤ t.1 ∧ t.1 < t.2.1 ∧ 0 ≤ t.2.2 ∧
        t.2.2 ^ 2 * max (4 * t.1 ^ 3 - g₂ * t.1 - g₃) (4 * t.2.1 ^ 3 - g₂ * t.2.1 - g₃) ≤
          4 * (t.2.1 - t.1) ^ 2) →
      boxes.Pairwise (fun t₁ t₂ ↦ t₁.2.1 ≤ t₂.1) →
      (∀ X : ℝ, e < X → 0 < 4 * X ^ 3 - g₂ * X - g₃) →
      ENNReal.ofReal ((boxes.map (fun t ↦ t.2.2)).sum / 2) ≤
        ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ := by
  intro boxes
  induction boxes with
  | nil =>
    intro e _ _ _
    simp
  | cons hd tl ih =>
    intro e hall hpair hpos
    rcases hd with ⟨a, b, r⟩
    have hhd := hall (a, b, r) (by simp)
    have htl_all : ∀ t ∈ tl, 0 ≤ t.1 ∧ b ≤ t.1 ∧ t.1 < t.2.1 ∧ 0 ≤ t.2.2 ∧
        t.2.2 ^ 2 * max (4 * t.1 ^ 3 - g₂ * t.1 - g₃) (4 * t.2.1 ^ 3 - g₂ * t.2.1 - g₃) ≤
          4 * (t.2.1 - t.1) ^ 2 := by
      intro t ht
      have h1 := hall t (List.mem_cons_of_mem _ ht)
      have hle : b ≤ t.1 := (List.pairwise_cons.mp hpair).1 t ht
      exact ⟨h1.1, hle, h1.2.2⟩
    have htl_pair : tl.Pairwise (fun t₁ t₂ ↦ t₁.2.1 ≤ t₂.1) := (List.pairwise_cons.mp hpair).2
    have hdisj : Disjoint (Ioo a b) (Ioi b) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [mem_Ioo] at hx1; rw [mem_Ioi] at hx2; linarith
    have hsub : Ioo a b ∪ Ioi b ⊆ Ioi e :=
      Set.union_subset (fun x hx ↦ lt_of_le_of_lt hhd.2.1 hx.1)
        (fun x hx ↦ lt_of_le_of_lt (hhd.2.1.trans hhd.2.2.1.le) hx)
    have hbox : ENNReal.ofReal (r / 2) ≤
        ∫⁻ X in Ioo a b, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ := by
      set M := max (4 * a ^ 3 - g₂ * a - g₃) (4 * b ^ 3 - g₂ * b - g₃)
      have hMpos : 0 < M :=
        lt_of_lt_of_le (hpos b (lt_of_le_of_lt hhd.2.1 hhd.2.2.1)) (le_max_right _ _)
      have hsqM : 0 < √M := Real.sqrt_pos.mpr hMpos
      have hba : 0 < b - a := sub_pos.mpr hhd.2.2.1
      have hr_le : r / 2 ≤ (b - a) / √M := by
        rw [div_le_div_iff₀ (by norm_num) hsqM]
        have h1 : (r * √M) ^ 2 ≤ (2 * (b - a)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hMpos.le]
          linarith [hhd.2.2.2.2]
        nlinarith [mul_nonneg hhd.2.2.2.1 hsqM.le]
      have hconst : ∫⁻ _ in Ioo a b, ENNReal.ofReal (√M)⁻¹ = ENNReal.ofReal ((b - a) / √M) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqM.le),
          inv_mul_eq_div]
      calc ENNReal.ofReal (r / 2)
          ≤ ENNReal.ofReal ((b - a) / √M) := ENNReal.ofReal_le_ofReal hr_le
        _ = ∫⁻ _ in Ioo a b, ENNReal.ofReal (√M)⁻¹ := hconst.symm
        _ ≤ ∫⁻ X in Ioo a b, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ := by
            refine setLIntegral_mono' measurableSet_Ioo fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
            exact inv_anti₀ (Real.sqrt_pos.mpr (hpos X (lt_of_le_of_lt hhd.2.1 hX.1)))
              (Real.sqrt_le_sqrt (cubic_le_max_endpoints hhd.1 hX.1.le hX.2.le))
    have htail : ENNReal.ofReal ((tl.map (fun t ↦ t.2.2)).sum / 2) ≤
        ∫⁻ X in Ioi b, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ :=
      ih b htl_all htl_pair fun X hX ↦ hpos X (lt_of_le_of_lt (hhd.2.1.trans hhd.2.2.1.le) hX)
    have htl_nn : 0 ≤ (tl.map (fun t ↦ t.2.2)).sum / 2 := by
      have hs : 0 ≤ (tl.map (fun t ↦ t.2.2)).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          exact (htl_all t ht).2.2.2.1
      linarith
    calc ENNReal.ofReal ((((a, b, r) :: tl).map (fun t ↦ t.2.2)).sum / 2)
        = ENNReal.ofReal (r / 2 + (tl.map (fun t ↦ t.2.2)).sum / 2) := by
            simp only [List.map_cons, List.sum_cons, add_div]
      _ = ENNReal.ofReal (r / 2) + ENNReal.ofReal ((tl.map (fun t ↦ t.2.2)).sum / 2) :=
            ENNReal.ofReal_add (by linarith [hhd.2.2.2.1]) htl_nn
      _ ≤ (∫⁻ X in Ioo a b, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹) +
          (∫⁻ X in Ioi b, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹) :=
            add_le_add hbox htail
      _ = ∫⁻ X in Ioo a b ∪ Ioi b, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ :=
            (lintegral_union measurableSet_Ioi hdisj).symm
      _ ≤ ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ :=
            lintegral_mono_set hsub

/-- **Piecewise-box real-period lower bound (`Δ < 0`, `Ω = ω`)**:
for any sorted list of nonnegative boxes `(a, b, r)` above the root `e` (certified by
`∀ X, e_hi ≤ X → 0 < C(X)`) with `r² · max(C(a), C(b)) ≤ 4(b − a)²`, proves
`B ≤ W.minimalRealPeriod` with zero `Real.sqrt` obligations! -/
theorem minimalRealPeriod_ge_of_boxes_neg (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0)
    {g₂ g₃ : ℝ} (hg₂ : (periodPair W).g₂ = (g₂ : ℂ)) (hg₃ : (periodPair W).g₃ = (g₃ : ℂ))
    {e_hi B : ℝ} (boxes : List (ℝ × ℝ × ℝ))
    (he_hi : ∀ X : ℝ, e_hi ≤ X → 0 < 4 * X ^ 3 - g₂ * X - g₃)
    (hall : ∀ t ∈ boxes, 0 ≤ t.1 ∧ e_hi ≤ t.1 ∧ t.1 < t.2.1 ∧ 0 ≤ t.2.2 ∧
      t.2.2 ^ 2 * max (4 * t.1 ^ 3 - g₂ * t.1 - g₃) (4 * t.2.1 ^ 3 - g₂ * t.2.1 - g₃) ≤
        4 * (t.2.1 - t.1) ^ 2)
    (hpair : boxes.Pairwise (fun t₁ t₂ ↦ t₁.2.1 ≤ t₂.1))
    (hB : B ≤ (boxes.map (fun t ↦ t.2.2)).sum) :
    B ≤ W.minimalRealPeriod := by
  set ω : ℝ := (exists_isRealPeriod_periodLattice W).choose
  have hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω :=
    (exists_isRealPeriod_periodLattice W).choose_spec
  have hmin_eq : W.minimalRealPeriod = ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq W hΔ hω.1 hω.2.1 hω.2.2
  rw [hmin_eq]
  have hlat : (periodPair W).lattice = (W.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange W).choose_spec.1
  have hreal : ∀ z ∈ (periodPair W).lattice, z.im = 0 → ∃ n : ℤ, z = n * ω := by
    rw [hlat]; exact hω.2.2
  have hmem : (ω : ℂ) ∈ (periodPair W).lattice := by rw [hlat]; exact hω.2.1
  set e : ℝ := reP (periodPair W) (ω / 2)
  have hroot : 4 * e ^ 3 - g₂ * e - g₃ = 0 := cubic_reP_half _ hω.1 hreal hmem hg₂ hg₃
  have he_le : e ≤ e_hi := by
    by_contra hgt
    exact (he_hi e (not_le.mp hgt).le).ne' hroot
  have hpos_e : ∀ X : ℝ, e < X → 0 < 4 * X ^ 3 - g₂ * X - g₃ :=
    fun X hX ↦ cubic_pos_of_reP_half_lt _ hω.1 hreal hmem hg₂ hg₃ hX
  have hint := setLIntegral_Ioi_inv_sqrt_cubic _ hω.1 hreal hmem hg₂ hg₃
  change ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ =
    ENNReal.ofReal (ω / 2) at hint
  have hsum := lintegral_Ioi_ge_of_boxes (g₂ := g₂) (g₃ := g₃) boxes e
    (fun t ht ↦ let h := hall t ht; ⟨h.1, he_le.trans h.2.1, h.2.2⟩) hpair hpos_e
  rw [hint] at hsum
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith [hω.1] : 0 ≤ ω / 2)).mp hsum
  linarith

/-- **Piecewise-box real-period lower bound (`Δ > 0`, `Ω = 2 ω`)**:
exact `Δ > 0` twin of `minimalRealPeriod_ge_of_boxes_neg` (for near-double-root curves such as
`557a1`), proving `B ≤ 2 * (boxes.map (·.2.2)).sum ≤ 2 ω = W.minimalRealPeriod`. -/
theorem minimalRealPeriod_ge_of_boxes_pos (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : 0 < W.Δ)
    {g₂ g₃ : ℝ} (hg₂ : (periodPair W).g₂ = (g₂ : ℂ)) (hg₃ : (periodPair W).g₃ = (g₃ : ℂ))
    {e_hi B : ℝ} (boxes : List (ℝ × ℝ × ℝ))
    (he_hi : ∀ X : ℝ, e_hi ≤ X → 0 < 4 * X ^ 3 - g₂ * X - g₃)
    (hall : ∀ t ∈ boxes, 0 ≤ t.1 ∧ e_hi ≤ t.1 ∧ t.1 < t.2.1 ∧ 0 ≤ t.2.2 ∧
      t.2.2 ^ 2 * max (4 * t.1 ^ 3 - g₂ * t.1 - g₃) (4 * t.2.1 ^ 3 - g₂ * t.2.1 - g₃) ≤
        4 * (t.2.1 - t.1) ^ 2)
    (hpair : boxes.Pairwise (fun t₁ t₂ ↦ t₁.2.1 ≤ t₂.1))
    (hB : B ≤ 2 * (boxes.map (fun t ↦ t.2.2)).sum) :
    B ≤ W.minimalRealPeriod := by
  set ω : ℝ := (exists_isRealPeriod_periodLattice W).choose
  have hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω :=
    (exists_isRealPeriod_periodLattice W).choose_spec
  have hmin_eq : W.minimalRealPeriod = 2 * ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq_two_mul W hΔ hω.1 hω.2.1 hω.2.2
  rw [hmin_eq]
  have hlat : (periodPair W).lattice = (W.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange W).choose_spec.1
  have hreal : ∀ z ∈ (periodPair W).lattice, z.im = 0 → ∃ n : ℤ, z = n * ω := by
    rw [hlat]; exact hω.2.2
  have hmem : (ω : ℂ) ∈ (periodPair W).lattice := by rw [hlat]; exact hω.2.1
  set e : ℝ := reP (periodPair W) (ω / 2)
  have hroot : 4 * e ^ 3 - g₂ * e - g₃ = 0 := cubic_reP_half _ hω.1 hreal hmem hg₂ hg₃
  have he_le : e ≤ e_hi := by
    by_contra hgt
    exact (he_hi e (not_le.mp hgt).le).ne' hroot
  have hpos_e : ∀ X : ℝ, e < X → 0 < 4 * X ^ 3 - g₂ * X - g₃ :=
    fun X hX ↦ cubic_pos_of_reP_half_lt _ hω.1 hreal hmem hg₂ hg₃ hX
  have hint := setLIntegral_Ioi_inv_sqrt_cubic _ hω.1 hreal hmem hg₂ hg₃
  change ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - g₂ * X - g₃))⁻¹ =
    ENNReal.ofReal (ω / 2) at hint
  have hsum := lintegral_Ioi_ge_of_boxes (g₂ := g₂) (g₃ := g₃) boxes e
    (fun t ht ↦ let h := hall t ht; ⟨h.1, he_le.trans h.2.1, h.2.2⟩) hpair hpos_e
  rw [hint] at hsum
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith [hω.1] : 0 ≤ ω / 2)).mp hsum
  linarith

end TauTrack.PrimeLevel
