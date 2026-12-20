/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Lattice17
public import TauTrack.Corners.ShaAmplitude.TwistOdd
public import TauTrack.RankLadder.Deriv
public import TauTrack.TwistFamily.TwistDeriv
public import TauTrack.GrossPrime.PrimeD
public import TauTrack.CentralValue32.PeterssonNorm

/-!
# Upper bounds for central values, lower bounds for `Ω⁻`, and the Petersson identity at 17 and 19

`Lattice17` reduces the Petersson identity `8π² ⟨f, f⟩ = Ω(E) Ω⁻(E)` at `17a1` and `19a1` to one
inequality `√|D₀| · L(f ⊗ χ_{D₀}, 1) < 2Ω⁻(E)` (`D₀ = −3`, resp. `−4`). This file proves both
inequalities.

**The central value from above.** For a cusp form `F` of weight `2` with root number `+1`, real
coefficients `aₘ` and `|aₘ| ≤ m²`, the series of `RankLadder.Deriv` at `k = 0` reads
`L(F, 1) = 2x Σ aₘ K₀(m x)` with `K₀(y) = e^{−y}/y` (`Kk_zero_eq`), `x = 2π/√N`, i.e.

  `L(F, 1) = 2 Σ aₘ e^{−m x}/m`.

With `m e^{−m x} ≤ (2/x) e^{−m x/2}` (from `1 + y ≤ e^y`) the tail `m > M` is at most
`(4/x) r^{M+1}/(1 − r)`, `r = e^{−x/2}` (`L_one_le_of_series`).

**`Ω⁻` from below.** `realPeriod_ge_of_pieces`: if `0 < Ψ₂Sq ≤ M` on `(r, b)` and
`0 < Ψ₂Sq(x) ≤ C (x − s)³` for `x > b`, then `Ω ≥ 2(b − r)/√M + 4/√(C(b − s))`. This refines
`GenusOneBSD.realPeriod_ge_of_cubic_bounds` by a constant piece and a shift.

**At `17a1`** (`x = 2π/√153 > 1/2`, `M = 20` terms, `Ψ₂Sq` of the twist by `−1` is
`4x³ + 3x² − 2x + 55 = (x + 11/4)(4(x − 1)² + 16)`): `√3 · L(f₁₇ ⊗ χ₋₃, 1) < 3.39 < 4.47 <
2Ω⁻(17a1)` (`hlt17`); the values are `2.74574…` and `5.49148…`.

**At `19a1`** (`x = 2π/√304 > 7/20`, `M = 30` terms, `Ψ₂Sq` of the twist by `−1` is
`4x³ − 4x² − 36x + 59`): `2 · L(f₁₉ ⊗ χ₋₄, 1) < 4.92 < 5.98 < 2Ω⁻(19a1)` (`hlt19`); the values are
`4.12709…` and `8.25418…`.

So, with no hypothesis:

* `petersson17`: **`8π² ⟨f₁₇, f₁₇⟩ = Ω(17a1) · Ω⁻(17a1)`**;
* `petersson19`: **`8π² ⟨f₁₉, f₁₉⟩ = Ω(19a1) · Ω⁻(19a1)`**;
* `sqrt_mul_L_twist17_m3`, `sqrt_mul_L_twist19_m4`: `√3 L(f₁₇ ⊗ χ₋₃, 1) = Ω⁻(17a1)` and
  `2 L(f₁₉ ⊗ χ₋₄, 1) = Ω⁻(19a1)`.

This is D. Zagier's identity (*Modular parametrizations of elliptic curves*, Canad. Math. Bull. 28
(1985)) at these two curves, with modular degree `1` and Manin constant `1`: the lattice of
`f`'s periods `2πi Λ_f` and the period lattice `Λ_E` agree in the imaginary direction. The series
is that of J. Cremona, *Algorithms for modular elliptic curves*, §2.13. No novelty is claimed.
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti MeasureTheory Set Filter
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD peterssonInnerCosetsMF qExpansion_twistChiD_coeff)
open TauTrack.RankLadder (Kk Kk_nonneg HasRootNumber)
open TauTrack.TwistFamily.DerivSeries (xN xN_pos c_zero_of_bound)
open scoped Real ENNReal

namespace TauTrack.Corners.ShaAmplitude

/-! ### 1. The central value as a series, from above -/

section Series

/-- **`K₀(y) = e^{−y}/y`.** -/
theorem Kk_zero_eq {y : ℝ} (hy : 0 < y) : Kk 0 y = Real.exp (-y) / y := by
  simp only [Kk, pow_zero, one_mul]
  rw [integral_exp_mul_Ioi (by linarith : -y < 0) 1, mul_one, neg_div_neg_eq]

/-- `m e^{−m x} ≤ (2/x) e^{−m x/2}`, from `1 + y ≤ e^y` at `y = m x/2`. -/
theorem nat_mul_exp_neg_pow_le {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (m : ℝ) * Real.exp (-x) ^ m ≤ 2 / x * Real.exp (-x / 2) ^ m := by
  have e1 : Real.exp (-x) ^ m = Real.exp (-(m * x / 2)) * Real.exp (-(m * x / 2)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    ring_nf
  have e2 : Real.exp (-x / 2) ^ m = Real.exp (-(m * x / 2)) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [e1, e2]
  set E := Real.exp (-(m * x / 2))
  have hE : 0 < E := Real.exp_pos _
  have h1 := Real.add_one_le_exp (m * x / 2)
  have h2 : Real.exp (m * x / 2) * E = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 := mul_le_mul_of_nonneg_right h1 hE.le
  rw [h2] at h3
  have h4 : (m : ℝ) * x * E ≤ 2 := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hx]
  nlinarith [mul_le_mul_of_nonneg_left h4 hE.le]

variable {c : ℕ → ℝ}

/-- `|aₘ| K₀(m x) ≤ (2/x²) e^{−m x/2}` for `|aₘ| ≤ m²`. -/
theorem abs_mul_Kk_zero_le {x : ℝ} (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ 1 * (m : ℝ) ^ 2)
    (m : ℕ) : |c m| * Kk 0 (m * x) ≤ 2 / x ^ 2 * Real.exp (-x / 2) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [c_zero_of_bound hb, abs_zero, zero_mul]
    positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Kk_zero_eq (mul_pos hm0 hx)]
  have hq : Real.exp (-(m * x)) = Real.exp (-x) ^ m := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  calc |c m| * (Real.exp (-(m * x)) / (m * x))
      ≤ (1 * (m : ℝ) ^ 2) * (Real.exp (-(m * x)) / (m * x)) :=
        mul_le_mul_of_nonneg_right (hb m) (by positivity)
    _ = ((m : ℝ) * Real.exp (-x) ^ m) / x := by
        rw [hq]
        field_simp
    _ ≤ (2 / x * Real.exp (-x / 2) ^ m) / x :=
        div_le_div_of_nonneg_right (nat_mul_exp_neg_pow_le hx m) hx.le
    _ = 2 / x ^ 2 * Real.exp (-x / 2) ^ m := by
        field_simp

/-- **The tail `m > M` is at most `(2/x²) r^{M+1}/(1 − r)`**, `r = e^{−x/2}`. -/
theorem tail_Kk_zero_le {x : ℝ} (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ 1 * (m : ℝ) ^ 2) (M : ℕ) :
    ∑' i : ℕ, c (i + (M + 1)) * Kk 0 (((i + (M + 1) : ℕ) : ℝ) * x) ≤
      2 / x ^ 2 * Real.exp (-x / 2) ^ (M + 1) / (1 - Real.exp (-x / 2)) := by
  have hr0 : 0 ≤ Real.exp (-x / 2) := (Real.exp_pos _).le
  have hr1 : Real.exp (-x / 2) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo : Summable fun m : ℕ ↦ 2 / x ^ 2 * Real.exp (-x / 2) ^ m :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hg : Summable fun i : ℕ ↦ 2 / x ^ 2 * Real.exp (-x / 2) ^ (i + (M + 1)) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ 2 / x ^ 2 * Real.exp (-x / 2) ^ m) (M + 1)).2 hgeo
  have hs : Summable fun i : ℕ ↦ c (i + (M + 1)) * Kk 0 (((i + (M + 1) : ℕ) : ℝ) * x) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ c m * Kk 0 (m * x)) (M + 1)).2
      (TauTrack.RankLadder.summable_c_mul_Kk hx hb 0)
  have hle : ∀ i : ℕ, c (i + (M + 1)) * Kk 0 (((i + (M + 1) : ℕ) : ℝ) * x) ≤
      2 / x ^ 2 * Real.exp (-x / 2) ^ (i + (M + 1)) := fun i ↦ by
    have h1 := abs_mul_Kk_zero_le hx hb (i + (M + 1))
    have h2 := le_abs_self (c (i + (M + 1)) * Kk 0 (((i + (M + 1) : ℕ) : ℝ) * x))
    rw [abs_mul, abs_of_nonneg (Kk_nonneg _ _)] at h2
    linarith
  have hsum : ∑' i : ℕ, 2 / x ^ 2 * Real.exp (-x / 2) ^ (i + (M + 1)) =
      2 / x ^ 2 * Real.exp (-x / 2) ^ (M + 1) / (1 - Real.exp (-x / 2)) := by
    have e : (fun i : ℕ ↦ 2 / x ^ 2 * Real.exp (-x / 2) ^ (i + (M + 1))) =
        fun i : ℕ ↦ (2 / x ^ 2 * Real.exp (-x / 2) ^ (M + 1)) * Real.exp (-x / 2) ^ i := by
      funext i
      ring
    rw [e, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    ring
  rw [← hsum]
  exact hs.tsum_le_tsum hle hg

/-- **`L(F, 1)` from above**: for `F` of root number `+1` with real coefficients `|aₘ| ≤ m²`,
`L(F, 1)` is a real number at most `2 Σ_{m ≤ M} |aₘ| e^{−m x}/m + (4/x) r^{M+1}/(1 − r)`,
`x = 2π/√N`, `r = e^{−x/2}`. -/
theorem L_one_le_of_series {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : CuspForm Γ 2} {N : ℕ} [NeZero N]
    (h : HasRootNumber F N 1) (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (UpperHalfPlane.qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ 1 * (m : ℝ) ^ 2) (M : ℕ) :
    ∃ ℓ : ℝ, ModularForm.L two_pos F 1 = ℓ ∧
      ℓ ≤ 2 * ∑ m ∈ Finset.range (M + 1), |c m| * Real.exp (-xN N) ^ m / m +
        4 / xN N * Real.exp (-xN N / 2) ^ (M + 1) / (1 - Real.exp (-xN N / 2)) := by
  have h' : HasRootNumber F N ((-1) ^ (0 : ℕ)) := by rwa [pow_zero]
  have hL := TauTrack.RankLadder.iteratedDeriv_L_eq_series h' h1 hc hb (by simp)
  rw [iteratedDeriv_zero] at hL
  refine ⟨_, hL, ?_⟩
  have hx : 0 < xN N := xN_pos N
  set x := xN N
  rw [← (TauTrack.RankLadder.summable_c_mul_Kk hx hb 0).sum_add_tsum_nat_add (M + 1)]
  have htail := tail_Kk_zero_le hx hb M
  have hfin : ∀ m ∈ Finset.range (M + 1),
      x * (c m * Kk 0 (m * x)) ≤ |c m| * Real.exp (-x) ^ m / m := fun m _ ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [c_zero_of_bound hb]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Kk_zero_eq (mul_pos hm0 hx)]
    have hq : Real.exp (-(m * x)) = Real.exp (-x) ^ m := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    have e : x * (c m * (Real.exp (-(m * x)) / (m * x))) = c m * Real.exp (-x) ^ m / m := by
      rw [hq]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Real.exp_pos _).le _)) hm0.le
  have hsum := Finset.sum_le_sum hfin
  rw [← Finset.mul_sum] at hsum
  have htail' := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 2 * x)
  have e : 2 * x * (2 / x ^ 2 * Real.exp (-x / 2) ^ (M + 1) / (1 - Real.exp (-x / 2))) =
      4 / x * Real.exp (-x / 2) ^ (M + 1) / (1 - Real.exp (-x / 2)) := by
    field_simp
    ring
  rw [e] at htail'
  nlinarith

end Series

/-! ### 2. The real period, from below -/

section Period

/-- `∫_{a}^{∞} (C y³)^{−1/2} dy = 2/√(C a)` as a lower integral. -/
theorem lintegral_Ioi_inv_sqrt_cube {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∫⁻ y in Ioi a, ENNReal.ofReal (Real.sqrt (C * y ^ 3))⁻¹ =
      ENNReal.ofReal (2 / Real.sqrt (C * a)) := by
  have hfn_eq : ∀ y ∈ Ioi a,
      (Real.sqrt (C * y ^ 3))⁻¹ = (Real.sqrt C)⁻¹ * y ^ (-3 / 2 : ℝ) := by
    intro y (hy : a < y)
    have hy0 : 0 < y := ha.trans hy
    rw [Real.sqrt_mul hC.le, mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast y 3, ← Real.rpow_mul hy0.le,
      ← Real.rpow_neg hy0.le]
    congr 1
    norm_num
  have hint_rpow : IntegrableOn (fun y : ℝ ↦ (Real.sqrt C)⁻¹ * y ^ (-3 / 2 : ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) ha).const_mul _
  have hint_sqrt : IntegrableOn (fun y : ℝ ↦ (Real.sqrt (C * y ^ 3))⁻¹) (Ioi a) :=
    hint_rpow.congr_fun (fun y hy ↦ (hfn_eq y hy).symm) measurableSet_Ioi
  have hboch : ∫ y in Ioi a, (Real.sqrt (C * y ^ 3))⁻¹ = 2 / Real.sqrt (C * a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfn_eq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) ha]
    have ha_pow : a ^ (-3 / 2 + 1 : ℝ) = (Real.sqrt a)⁻¹ := by
      rw [show (-3 / 2 + 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ha.le,
        ← Real.sqrt_eq_rpow]
    rw [ha_pow, Real.sqrt_mul hC.le]
    have hsqC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    field_simp [hsqC, hsqa]
    norm_num
  rw [← hboch]
  exact (ofReal_integral_eq_lintegral_ofReal hint_sqrt
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))).symm

/-- The shifted tail: `∫_{b}^{∞} (C (x − s)³)^{−1/2} dx = 2/√(C (b − s))`. -/
theorem lintegral_Ioi_inv_sqrt_cube_sub {b s C : ℝ} (hsb : s < b) (hC : 0 < C) :
    ∫⁻ x in Ioi b, ENNReal.ofReal (Real.sqrt (C * (x - s) ^ 3))⁻¹ =
      ENNReal.ofReal (2 / Real.sqrt (C * (b - s))) := by
  rw [← lintegral_Ioi_inv_sqrt_cube (sub_pos.2 hsb) hC]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_sub_right_eq_self (μ := volume)
      ((Ioi (b - s)).indicator fun y ↦ ENNReal.ofReal (Real.sqrt (C * y ^ 3))⁻¹) s]
  congr 1
  funext x
  simp only [Set.indicator, Set.mem_Ioi]
  by_cases hx : b < x
  · have hx' : b - s < x - s := by linarith
    simp only [hx, hx', ite_true]
  · have hx' : ¬ b - s < x - s := fun h ↦ hx (by linarith)
    simp only [hx, hx', ite_false]

/-- **The real period from below, by a constant piece and a shifted cube**: if
`0 < Ψ₂Sq ≤ M` on `(r, b)` and `0 < Ψ₂Sq(x) ≤ C (x − s)³` for `x > b`, then
`Ω(W) ≥ 2(b − r)/√M + 4/√(C (b − s))`. -/
theorem realPeriod_ge_of_pieces (W : WeierstrassCurve ℝ) [W.IsElliptic] {r b s M C : ℝ}
    (hrb : r ≤ b) (hsb : s < b) (hM : 0 < M) (hC : 0 < C)
    (hpos₁ : ∀ x, r < x → x < b → 0 < W.Ψ₂Sq.eval x)
    (hle₁ : ∀ x, r < x → x < b → W.Ψ₂Sq.eval x ≤ M)
    (hpos₂ : ∀ x, b < x → 0 < W.Ψ₂Sq.eval x)
    (hle₂ : ∀ x, b < x → W.Ψ₂Sq.eval x ≤ C * (x - s) ^ 3) :
    2 * (b - r) / Real.sqrt M + 4 / Real.sqrt (C * (b - s)) ≤ W.realPeriod := by
  set f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹
  have hdisj : Disjoint (Ioo r b) (Ioi b) :=
    Set.disjoint_left.2 fun x hx hy ↦ by
      rw [Set.mem_Ioo] at hx
      rw [Set.mem_Ioi] at hy
      linarith [hx.2]
  -- the constant piece
  have h₁ : ENNReal.ofReal ((b - r) / Real.sqrt M) ≤ ∫⁻ x in Ioo r b, f x := by
    have hconst : ∫⁻ _ in Ioo r b, ENNReal.ofReal (Real.sqrt M)⁻¹ =
        ENNReal.ofReal ((b - r) / Real.sqrt M) := by
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [← hconst]
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.mem_Ioo] at hx
    exact ENNReal.ofReal_le_ofReal
      (inv_anti₀ (Real.sqrt_pos.mpr (hpos₁ x hx.1 hx.2)) (Real.sqrt_le_sqrt (hle₁ x hx.1 hx.2)))
  -- the shifted cube
  have h₂ : ENNReal.ofReal (2 / Real.sqrt (C * (b - s))) ≤ ∫⁻ x in Ioi b, f x := by
    rw [← lintegral_Ioi_inv_sqrt_cube_sub hsb hC]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x (hx : b < x) ↦ ?_)
    exact ENNReal.ofReal_le_ofReal
      (inv_anti₀ (Real.sqrt_pos.mpr (hpos₂ x hx)) (Real.sqrt_le_sqrt (hle₂ x hx)))
  have hsum : ENNReal.ofReal ((b - r) / Real.sqrt M + 2 / Real.sqrt (C * (b - s))) ≤
      W.realPeriodLIntegral := by
    rw [ENNReal.ofReal_add (by have := sub_nonneg.2 hrb; positivity) (by positivity),
      W.realPeriodLIntegral_eq_lintegral]
    calc ENNReal.ofReal ((b - r) / Real.sqrt M) + ENNReal.ofReal (2 / Real.sqrt (C * (b - s)))
        ≤ (∫⁻ x in Ioo r b, f x) + ∫⁻ x in Ioi b, f x := add_le_add h₁ h₂
      _ = ∫⁻ x in Ioo r b ∪ Ioi b, f x := (lintegral_union measurableSet_Ioi hdisj).symm
      _ ≤ ∫⁻ x, f x := setLIntegral_le_lintegral _ _
  have htoReal : (b - r) / Real.sqrt M + 2 / Real.sqrt (C * (b - s)) ≤
      W.realPeriodLIntegral.toReal := by
    have h := ENNReal.toReal_mono W.realPeriodLIntegral_lt_top.ne hsum
    rwa [ENNReal.toReal_ofReal (by have := sub_nonneg.2 hrb; positivity)] at h
  rw [W.realPeriod_def]
  have e : 2 * (b - r) / Real.sqrt M + 4 / Real.sqrt (C * (b - s)) =
      2 * ((b - r) / Real.sqrt M + 2 / Real.sqrt (C * (b - s))) := by ring
  rw [e]
  linarith

end Period

end TauTrack.Corners.ShaAmplitude
