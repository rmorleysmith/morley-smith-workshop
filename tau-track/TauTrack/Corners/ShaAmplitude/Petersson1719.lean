/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.CentralBound

/-!
# The Petersson identity at `17a1` and `19a1`, unconditionally

The two inequalities left open in `Lattice17` are proved here with the bounds of `CentralBound`:

* `hlt17`: **`√3 · L(f₁₇ ⊗ χ₋₃, 1) < 2Ω⁻(17a1)`**: the series `2 Σ aₘ e^{−m x}/m` with
  `x = 2π/√153 > 1/2`, twenty terms (`aₘ(f₁₇ ⊗ χ₋₃) = χ₋₃(m) aₘ(f₁₇)` from the corpus table of
  `f₁₇`), `e^{−1/2} ≤ 0.6066`, `e^{−1/4} ≤ 0.7789`, gives `√3 L ≤ 3.39`; the pieces
  `(−11/4, 5/4)` (`Ψ₂Sq ≤ 65`) and `x > 5/4` (`Ψ₂Sq ≤ (101/25)(x + 13/10)³`) for the twist by `−1`,
  `Ψ₂Sq = 4x³ + 3x² − 2x + 55`, give `Ω⁻ ≥ 2.238`.
* `hlt19`: **`2 · L(f₁₉ ⊗ χ₋₄, 1) < 2Ω⁻(19a1)`**: `x = 2π/√304 > 7/20`, thirty terms,
  `e^{−7/20} ≤ 0.7047`, `e^{−7/40} ≤ 0.8395`, gives `2L ≤ 4.92`; the pieces `(−16/5, 2)`
  (`Ψ₂Sq ≤ 93`) and `x > 2` (`Ψ₂Sq ≤ (121/25)(x − 11/10)³`) for `Ψ₂Sq = 4x³ − 4x² − 36x + 59` give
  `Ω⁻ ≥ 2.994`.

Hence, with no hypothesis:

* `sqrt_mul_L_twist17_m3`: **`√3 · L(f₁₇ ⊗ χ₋₃, 1) = Ω⁻(17a1)`**;
* `sqrt_mul_L_twist19_m4`: **`2 · L(f₁₉ ⊗ χ₋₄, 1) = Ω⁻(19a1)`**;
* `petersson17`: **`8π² ⟨f₁₇, f₁₇⟩ = Ω(17a1) · Ω⁻(17a1)`**;
* `petersson19`: **`8π² ⟨f₁₉, f₁₉⟩ = Ω(19a1) · Ω⁻(19a1)`**.

Every rational number here was checked first in exact arithmetic (the polynomial identities with
`sympy`, the sums with `fractions`); the Lean checks are `norm_num` and one `decide +kernel` per
coefficient table.
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD peterssonInnerCosetsMF
  qExpansion_twistChiD_coeff)
open TauTrack.RankLadder (HasRootNumber hasRootNumber_one_iff twistChiD_hasRootNumber)
open TauTrack.TwistFamily.DerivSeries (xN xN_pos)
open TauTrack.GrossPrime (eulerChi chiD_natCast_of_neg_prime)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude

/-! ### Bookkeeping -/

/-- `|χ_D(k)| ≤ 1`. -/
theorem abs_chiZ_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (k : ℕ) : |(chiZ hD k : ℝ)| ≤ 1 := by
  rcases fundamentalDiscriminantChar_isQuadratic hD (k : ZMod D.natAbs) with h | h | h <;>
    simp [chiZ, h]

/-- The series bound with rational enclosures `e^{−x} ≤ q'`, `e^{−x/2} ≤ r' < 1`, `1/x ≤ u'`. -/
theorem series_bound_le {c : ℕ → ℝ} (w : List ℤ) (M : ℕ) (hcw : ∀ m ≤ M, c m = w.getD m 0)
    {x q' r' u' : ℝ} (hx : 0 < x) (hq : Real.exp (-x) ≤ q') (hr : Real.exp (-x / 2) ≤ r')
    (hr1 : r' < 1) (hu : x⁻¹ ≤ u') :
    2 * ∑ m ∈ Finset.range (M + 1), |c m| * Real.exp (-x) ^ m / m +
        4 / x * Real.exp (-x / 2) ^ (M + 1) / (1 - Real.exp (-x / 2)) ≤
      2 * ∑ m ∈ Finset.range (M + 1), |((w.getD m 0 : ℤ) : ℝ)| * q' ^ m / m +
        4 * u' * r' ^ (M + 1) / (1 - r') := by
  have hq0 := (Real.exp_pos (-x)).le
  have hr0 := (Real.exp_pos (-x / 2)).le
  have hfin : ∑ m ∈ Finset.range (M + 1), |c m| * Real.exp (-x) ^ m / m ≤
      ∑ m ∈ Finset.range (M + 1), |((w.getD m 0 : ℤ) : ℝ)| * q' ^ m / m := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [hcw m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq m) (abs_nonneg _)) (Nat.cast_nonneg _)
  have hu0 : 0 ≤ u' := (inv_pos.2 hx).le.trans hu
  have h4 : 4 / x ≤ 4 * u' := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  have htail : 4 / x * Real.exp (-x / 2) ^ (M + 1) / (1 - Real.exp (-x / 2)) ≤
      4 * u' * r' ^ (M + 1) / (1 - r') :=
    div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hu0) (pow_nonneg (hr0.trans hr) _))
      (mul_le_mul h4 (pow_le_pow_left₀ hr0 hr _) (pow_nonneg hr0 _)
        (mul_nonneg (by norm_num) hu0))
      (by linarith) (by linarith)
  linarith

theorem exp_neg_le_of_bound {y a q : ℝ} (hy : a ≤ y) (h : Real.exp (-a) ≤ q) :
    Real.exp (-y) ≤ q :=
  (Real.exp_le_exp.2 (by linarith)).trans h

/-! ### `17a1` -/

section Level17

open TauTrack.BSDLadder.Level17
open TauTrack.GrossZagier.GrossDefiniteFormula (isFundamentalDiscr_neg_three)

/-- `f₁₇` has root number `+1`. -/
theorem hasRootNumber_f17 : HasRootNumber cusp17 17 1 :=
  hasRootNumber_one_iff.2 (TauTrack.TwistFamily.halfDiff_cusp_frickeGL_smul data17)

/-- `χ₋₃(n)` by Euler's criterion. -/
theorem chiZ_m3 (n : ℕ) : chiZ isFundamentalDiscr_neg_three n = eulerChi 3 n := by
  have h := chiD_natCast_of_neg_prime (q := 3) (by norm_num) (by norm_num) (D := -(3 : ℤ))
    (by norm_num) isFundamentalDiscr_neg_three n
  rw [chiD, fundamentalDiscriminantCharCast_apply] at h
  exact_mod_cast h

/-- `f₁₇ ⊗ χ₋₃` has root number `χ₋₃(−17) = +1`. -/
theorem hasRootNumber_twist17_m3 :
    HasRootNumber (twistChiD 17 isFundamentalDiscr_neg_three cusp17)
      (17 * (-(3 : ℤ)).natAbs ^ 2) 1 := by
  have h := twistChiD_hasRootNumber isFundamentalDiscr_neg_three hasRootNumber_f17
    (by norm_num : Nat.Coprime 17 (-(3 : ℤ)).natAbs)
  have hm : (-((17 : ℕ) : ZMod (-(3 : ℤ)).natAbs)) = ((1 : ℕ) : ZMod (-(3 : ℤ)).natAbs) := by
    decide
  rw [hm, Nat.cast_one, map_one] at h
  simpa using h

/-- The coefficients `χ₋₃(m) aₘ(17a1)` of `f₁₇ ⊗ χ₋₃`. -/
noncomputable def c17 (m : ℕ) : ℝ :=
  ((chiZ isFundamentalDiscr_neg_three m * E17Q.LFunction m : ℤ) : ℝ)

theorem coeff_twist17_m3 (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (twistChiD 17 isFundamentalDiscr_neg_three cusp17)).coeff m =
      (c17 m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, ← modularity17, c17, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

theorem abs_c17_le (m : ℕ) : |c17 m| ≤ 1 * (m : ℝ) ^ 2 := by
  rw [c17, Int.cast_mul, abs_mul]
  have h1 := abs_chiZ_le isFundamentalDiscr_neg_three m
  have h2 := TauTrack.TwistFamily.abs_LFunction_le_sq E17Q m
  calc _ ≤ 1 * (1 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- `aₘ(f₁₇ ⊗ χ₋₃)`, `m ≤ 20`. -/
def coeffs17m3 : List ℤ := [0, 1, 1, 0, -1, 2, 0, 4, -3, 0, 2, 0, 0, -2, 4, 0, -1, -1, 0, -4, -2]

theorem chi_an17 : ∀ m ≤ 20, eulerChi 3 m * an.getD m 0 = coeffs17m3.getD m 0 := by
  decide +kernel

theorem c17_eq (m : ℕ) (hm : m ≤ 20) : c17 m = coeffs17m3.getD m 0 := by
  have ha : E17Q.LFunction m = an.getD m 0 := by
    have h := (modularity17 m).trans (qExpansion_cusp17_coeff_eq m (by omega))
    exact_mod_cast h
  rw [c17, chiZ_m3, ha, chi_an17 m hm]

/-- `x = 2π/√153 ≥ 1/2`. -/
theorem xN153_ge : (1 / 2 : ℝ) ≤ xN (17 * (-(3 : ℤ)).natAbs ^ 2) := by
  have e : xN (17 * (-(3 : ℤ)).natAbs ^ 2) = 2 * π / Real.sqrt 153 := by
    rw [xN]
    norm_num
  rw [e, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have hs : Real.sqrt 153 < 124 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith [Real.pi_gt_d2]

theorem exp_neg_half_le : Real.exp (-(1 / 2)) ≤ 6066 / 10000 := by
  have h := Real.exp_bound (x := -(1 / 2 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8) (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

theorem exp_neg_quarter_le : Real.exp (-(1 / 4)) ≤ 7789 / 10000 := by
  have h := Real.exp_bound (x := -(1 / 4 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8) (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

/-- **`L(f₁₇ ⊗ χ₋₃, 1) ≤ 1.958`.** -/
theorem L_twist17_m3_le :
    ∃ ℓ : ℝ, ModularForm.L two_pos (twistChiD 17 isFundamentalDiscr_neg_three cusp17) 1 = ℓ ∧
      ℓ ≤ 2 * ∑ m ∈ Finset.range (20 + 1), |((coeffs17m3.getD m 0 : ℤ) : ℝ)| * (6066 / 10000) ^ m / m +
        4 * 2 * (7789 / 10000) ^ (20 + 1) / (1 - 7789 / 10000) := by
  obtain ⟨ℓ, hℓ, hle⟩ := L_one_le_of_series hasRootNumber_twist17_m3
    (one_mem_strictPeriods_Gamma1_map _) coeff_twist17_m3 abs_c17_le 20
  set x := xN (17 * (-(3 : ℤ)).natAbs ^ 2) with hxdef
  have hx : (1 / 2 : ℝ) ≤ x := xN153_ge
  have hx0 : (0 : ℝ) < x := xN_pos _
  have hq : Real.exp (-x) ≤ (6066 / 10000 : ℝ) := exp_neg_le_of_bound hx exp_neg_half_le
  have hr : Real.exp (-x / 2) ≤ (7789 / 10000 : ℝ) := by
    rw [neg_div]
    exact exp_neg_le_of_bound (by linarith : (1 / 4 : ℝ) ≤ x / 2) exp_neg_quarter_le
  have hu : x⁻¹ ≤ (2 : ℝ) := by
    rw [inv_le_comm₀ hx0 (by norm_num)]
    linarith
  have hB := series_bound_le (c := c17) coeffs17m3 20 c17_eq hx0 hq hr (by norm_num) hu
  exact ⟨ℓ, hℓ, hle.trans hB⟩

/-- `Ψ₂Sq` of the twist of `17a1` by `−1`: `4x³ + 3x² − 2x + 55`. -/
theorem Ψ₂Sq_negOne17 (x : ℝ) :
    ((E17Q.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).Ψ₂Sq.eval x =
      4 * x ^ 3 + 3 * x ^ 2 - 2 * x + 55 := by
  simp only [WeierstrassCurve.Ψ₂Sq, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, E17Q,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, eq_intCast, eq_ratCast]
  norm_num
  ring

/-- **`Ω⁻(17a1) ≥ 8/8.063 + 4/3.2097 = 2.238…`** (the value is `2.74574…`). -/
theorem negOnePeriod_E17Q_ge :
    8 / (8063 / 1000 : ℝ) + 4 / (32097 / 10000) ≤ negOnePeriod (E17Q.baseChange ℝ) := by
  have : ((E17Q.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).IsElliptic :=
    (E17Q.baseChange ℝ).isElliptic_quadraticTwistOf 0 (1 / 4) (by norm_num)
  have hfac : ∀ x : ℝ, 4 * x ^ 3 + 3 * x ^ 2 - 2 * x + 55 = (x + 11 / 4) * (4 * (x - 1) ^ 2 + 16) :=
    fun x ↦ by ring
  have h := realPeriod_ge_of_pieces ((E17Q.baseChange ℝ).quadraticTwistOf 0 (1 / 4))
    (r := -11 / 4) (b := 5 / 4) (s := -13 / 10) (M := 65) (C := 101 / 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x h1 _ ↦ by
      rw [Ψ₂Sq_negOne17, hfac]
      exact mul_pos (by linarith) (by positivity))
    (fun x _ h2 ↦ by
      rw [Ψ₂Sq_negOne17]
      have e : 4 * x ^ 3 + 3 * x ^ 2 - 2 * x + 55 - 65 = (x - 5 / 4) * (4 * (x + 1) ^ 2 + 4) := by
        ring
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 4 - x)
        (by positivity : (0 : ℝ) ≤ 4 * (x + 1) ^ 2 + 4)])
    (fun x h1 ↦ by
      rw [Ψ₂Sq_negOne17, hfac]
      exact mul_pos (by linarith) (by positivity))
    (fun x h1 ↦ by
      rw [Ψ₂Sq_negOne17]
      have hy : 0 < x - 5 / 4 := by linarith
      have e : 101 / 25 * (x - -13 / 10) ^ 3 - (4 * x ^ 3 + 3 * x ^ 2 - 2 * x + 55) =
          1 / 25 * (x - 5 / 4) ^ 3 + 6453 / 500 * (x - 5 / 4) ^ 2 +
            545603 / 10000 * (x - 5 / 4) + 397751 / 200000 := by ring
      have : 0 ≤ 1 / 25 * (x - 5 / 4) ^ 3 + 6453 / 500 * (x - 5 / 4) ^ 2 +
          545603 / 10000 * (x - 5 / 4) + 397751 / 200000 := by positivity
      linarith)
  have hs1 : Real.sqrt 65 < 8063 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs2 : Real.sqrt (101 / 25 * (5 / 4 - -13 / 10)) < 32097 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp1 : 0 < Real.sqrt 65 := Real.sqrt_pos.2 (by norm_num)
  have hp2 : 0 < Real.sqrt (101 / 25 * (5 / 4 - -13 / 10)) := Real.sqrt_pos.2 (by norm_num)
  have e1 : 8 / (8063 / 1000 : ℝ) ≤ 2 * (5 / 4 - -11 / 4) / Real.sqrt 65 := by
    rw [show (2 : ℝ) * (5 / 4 - -11 / 4) = 8 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) hp1 hs1.le
  have e2 : 4 / (32097 / 10000 : ℝ) ≤ 4 / Real.sqrt (101 / 25 * (5 / 4 - -13 / 10)) :=
    div_le_div_of_nonneg_left (by norm_num) hp2 hs2.le
  have h' : 8 / (8063 / 1000 : ℝ) + 4 / (32097 / 10000) ≤
      ((E17Q.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).realPeriod := by linarith
  exact h'

/-- **`√3 · L(f₁₇ ⊗ χ₋₃, 1) < 2Ω⁻(17a1)`.** -/
theorem hlt17 :
    (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ).re *
        (ModularForm.L two_pos (twistChiD 17 isFundamentalDiscr_neg_three cusp17) 1).re <
      2 * negOnePeriod (E17Q.baseChange ℝ) := by
  obtain ⟨ℓ, hℓ, hle⟩ := L_twist17_m3_le
  rw [hℓ, ofReal_re, ofReal_re]
  have hΩ := negOnePeriod_E17Q_ge
  have hs3 : Real.sqrt ((-3 : ℤ).natAbs : ℝ) < 17321 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs0 : 0 ≤ Real.sqrt ((-3 : ℤ).natAbs : ℝ) := Real.sqrt_nonneg _
  have hnum : (17321 / 10000 : ℝ) * (2 * ∑ m ∈ Finset.range (20 + 1),
      |((coeffs17m3.getD m 0 : ℤ) : ℝ)| * (6066 / 10000) ^ m / m +
        4 * 2 * (7789 / 10000) ^ (20 + 1) / (1 - 7789 / 10000)) <
      2 * (8 / (8063 / 1000 : ℝ) + 4 / (32097 / 10000)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeffs17m3]
    norm_num
  have hB0 : (0 : ℝ) ≤ 2 * ∑ m ∈ Finset.range (20 + 1),
      |((coeffs17m3.getD m 0 : ℤ) : ℝ)| * (6066 / 10000) ^ m / m +
        4 * 2 * (7789 / 10000) ^ (20 + 1) / (1 - 7789 / 10000) := by
    have : (0 : ℝ) ≤ ∑ m ∈ Finset.range (20 + 1),
        |((coeffs17m3.getD m 0 : ℤ) : ℝ)| * (6066 / 10000) ^ m / m :=
      Finset.sum_nonneg fun m _ ↦ by positivity
    have h2 : (0 : ℝ) ≤ 4 * 2 * (7789 / 10000) ^ (20 + 1) / (1 - 7789 / 10000) := by norm_num
    linarith
  set B := 2 * ∑ m ∈ Finset.range (20 + 1), |((coeffs17m3.getD m 0 : ℤ) : ℝ)| * (6066 / 10000) ^ m / m +
    4 * 2 * (7789 / 10000) ^ (20 + 1) / (1 - 7789 / 10000)
  calc Real.sqrt ((-3 : ℤ).natAbs : ℝ) * ℓ ≤ Real.sqrt ((-3 : ℤ).natAbs : ℝ) * B :=
        mul_le_mul_of_nonneg_left hle hs0
    _ ≤ 17321 / 10000 * B := mul_le_mul_of_nonneg_right hs3.le hB0
    _ < 2 * (8 / (8063 / 1000 : ℝ) + 4 / (32097 / 10000)) := hnum
    _ ≤ 2 * negOnePeriod (E17Q.baseChange ℝ) := by linarith

/-- **`√3 · L(f₁₇ ⊗ χ₋₃, 1) = Ω⁻(17a1)`**, with no hypothesis. -/
theorem sqrt_mul_L_twist17_m3 :
    (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 17 isFundamentalDiscr_neg_three cusp17) 1 =
      (negOnePeriod (E17Q.baseChange ℝ) : ℂ) :=
  sqrt_mul_L_twist17_m3_eq_of_lt hlt17

/-- **The Petersson identity at `17a1`**, with no hypothesis:
`8π² ⟨f₁₇, f₁₇⟩ = Ω(17a1) · Ω⁻(17a1)`. -/
theorem petersson17 :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp17 (CuspForm.toModularFormₗ cusp17) =
      ((1 * E17Q.minimalRealPeriod * negOnePeriod (E17Q.baseChange ℝ) : ℝ) : ℂ) :=
  petersson17_of_lt hlt17

end Level17

/-! ### `19a1` -/

section Level19

open TauTrack.BSDLadder.Level19
open TauTrack.CentralValue32 (isFundamentalDiscr_neg_four chi4Int chiD_neg_four_natCast)

/-- `f₁₉` has root number `+1`. -/
theorem hasRootNumber_f19 : HasRootNumber cusp19 19 1 :=
  hasRootNumber_one_iff.2 (TauTrack.TwistFamily.halfDiff_cusp_frickeGL_smul data19)

theorem chiZ_m4 (n : ℕ) : chiZ isFundamentalDiscr_neg_four n = chi4Int n := by
  have h := chiD_neg_four_natCast n
  rw [chiD, fundamentalDiscriminantCharCast_apply] at h
  exact_mod_cast h

/-- `f₁₉ ⊗ χ₋₄` has root number `χ₋₄(−19) = +1`. -/
theorem hasRootNumber_twist19_m4 :
    HasRootNumber (twistChiD 19 isFundamentalDiscr_neg_four cusp19)
      (19 * (-4 : ℤ).natAbs ^ 2) 1 := by
  have h := twistChiD_hasRootNumber isFundamentalDiscr_neg_four hasRootNumber_f19
    (by norm_num : Nat.Coprime 19 (-4 : ℤ).natAbs)
  have hm : (-((19 : ℕ) : ZMod (-4 : ℤ).natAbs)) = ((1 : ℕ) : ZMod (-4 : ℤ).natAbs) := by
    decide
  rw [hm, Nat.cast_one, map_one] at h
  simpa using h

/-- The coefficients `χ₋₄(m) aₘ(19a1)` of `f₁₉ ⊗ χ₋₄`. -/
noncomputable def c19 (m : ℕ) : ℝ :=
  ((chiZ isFundamentalDiscr_neg_four m * E19Q.LFunction m : ℤ) : ℝ)

theorem coeff_twist19_m4 (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (twistChiD 19 isFundamentalDiscr_neg_four cusp19)).coeff m =
      (c19 m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, ← modularity19, c19, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

theorem abs_c19_le (m : ℕ) : |c19 m| ≤ 1 * (m : ℝ) ^ 2 := by
  rw [c19, Int.cast_mul, abs_mul]
  have h1 := abs_chiZ_le isFundamentalDiscr_neg_four m
  have h2 := TauTrack.TwistFamily.abs_LFunction_le_sq E19Q m
  calc _ ≤ 1 * (1 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- `aₘ(f₁₉ ⊗ χ₋₄)`, `m ≤ 30`. -/
def coeffs19m4 : List ℤ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 1, 0, -3, 0, -4, 0, 6, 0, -3, 0, -1, 0, 2, 0, 0, 0,
  4, 0, -4, 0, 6, 0]

theorem chi_an19 : ∀ m ≤ 30, chi4Int m * an.getD m 0 = coeffs19m4.getD m 0 := by
  decide +kernel

theorem c19_eq (m : ℕ) (hm : m ≤ 30) : c19 m = coeffs19m4.getD m 0 := by
  have ha : E19Q.LFunction m = an.getD m 0 := by
    have h := (modularity19 m).trans (qExpansion_cusp19_coeff_eq m (by omega))
    exact_mod_cast h
  rw [c19, chiZ_m4, ha, chi_an19 m hm]

/-- `x = 2π/√304 ≥ 7/20`. -/
theorem xN304_ge : (7 / 20 : ℝ) ≤ xN (19 * (-4 : ℤ).natAbs ^ 2) := by
  have e : xN (19 * (-4 : ℤ).natAbs ^ 2) = 2 * π / Real.sqrt 304 := by
    rw [xN]
    norm_num
  rw [e, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have hs : Real.sqrt 304 < 1744 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith [Real.pi_gt_d2]

theorem exp_neg_seven_twentieths_le : Real.exp (-(7 / 20)) ≤ 7047 / 10000 := by
  have h := Real.exp_bound (x := -(7 / 20 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8) (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

theorem exp_neg_seven_fortieths_le : Real.exp (-(7 / 40)) ≤ 8395 / 10000 := by
  have h := Real.exp_bound (x := -(7 / 40 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8) (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

/-- **`L(f₁₉ ⊗ χ₋₄, 1) ≤ 2.457`.** -/
theorem L_twist19_m4_le :
    ∃ ℓ : ℝ, ModularForm.L two_pos (twistChiD 19 isFundamentalDiscr_neg_four cusp19) 1 = ℓ ∧
      ℓ ≤ 2 * ∑ m ∈ Finset.range (30 + 1), |((coeffs19m4.getD m 0 : ℤ) : ℝ)| * (7047 / 10000) ^ m / m +
        4 * (20 / 7) * (8395 / 10000) ^ (30 + 1) / (1 - 8395 / 10000) := by
  obtain ⟨ℓ, hℓ, hle⟩ := L_one_le_of_series hasRootNumber_twist19_m4
    (one_mem_strictPeriods_Gamma1_map _) coeff_twist19_m4 abs_c19_le 30
  set x := xN (19 * (-4 : ℤ).natAbs ^ 2) with hxdef
  have hx : (7 / 20 : ℝ) ≤ x := xN304_ge
  have hx0 : (0 : ℝ) < x := xN_pos _
  have hq : Real.exp (-x) ≤ (7047 / 10000 : ℝ) := exp_neg_le_of_bound hx exp_neg_seven_twentieths_le
  have hr : Real.exp (-x / 2) ≤ (8395 / 10000 : ℝ) := by
    rw [neg_div]
    exact exp_neg_le_of_bound (by linarith : (7 / 40 : ℝ) ≤ x / 2) exp_neg_seven_fortieths_le
  have hu : x⁻¹ ≤ (20 / 7 : ℝ) := by
    rw [inv_le_comm₀ hx0 (by norm_num)]
    linarith
  have hB := series_bound_le (c := c19) coeffs19m4 30 c19_eq hx0 hq hr (by norm_num) hu
  exact ⟨ℓ, hℓ, hle.trans hB⟩

/-- `Ψ₂Sq` of the twist of `19a1` by `−1`: `4x³ − 4x² − 36x + 59`. -/
theorem Ψ₂Sq_negOne19 (x : ℝ) :
    ((E19Q.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).Ψ₂Sq.eval x =
      4 * x ^ 3 - 4 * x ^ 2 - 36 * x + 59 := by
  simp only [WeierstrassCurve.Ψ₂Sq, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, E19Q,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, eq_intCast, eq_ratCast]
  norm_num
  ring

/-- **`Ω⁻(19a1) ≥ 10.4/9.644 + 4/2.0872 = 2.994…`** (the value is `4.12709…`). -/
theorem negOnePeriod_E19Q_ge :
    (52 / 5) / (9644 / 1000 : ℝ) + 4 / (20872 / 10000) ≤ negOnePeriod (E19Q.baseChange ℝ) := by
  have : ((E19Q.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).IsElliptic :=
    (E19Q.baseChange ℝ).isElliptic_quadraticTwistOf 0 (1 / 4) (by norm_num)
  have hfac : ∀ x : ℝ, 4 * x ^ 3 - 4 * x ^ 2 - 36 * x + 59 =
      (x + 16 / 5) * (4 * (x - 21 / 10) ^ 2 + 3 / 25) + 271 / 125 := fun x ↦ by ring
  have hpos : ∀ x : ℝ, -16 / 5 < x → 0 < 4 * x ^ 3 - 4 * x ^ 2 - 36 * x + 59 := fun x hx ↦ by
    rw [hfac]
    have : 0 < (x + 16 / 5) * (4 * (x - 21 / 10) ^ 2 + 3 / 25) :=
      mul_pos (by linarith) (by positivity)
    linarith
  have h := realPeriod_ge_of_pieces ((E19Q.baseChange ℝ).quadraticTwistOf 0 (1 / 4))
    (r := -16 / 5) (b := 2) (s := 11 / 10) (M := 93) (C := 121 / 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x h1 _ ↦ by rw [Ψ₂Sq_negOne19]; exact hpos x h1)
    (fun x h1 h2 ↦ by
      rw [Ψ₂Sq_negOne19]
      have e : 93 - (4 * x ^ 3 - 4 * x ^ 2 - 36 * x + 59) =
          4 * (x + 10 / 7) ^ 2 * (27 / 7 - x) + (4 / 49 * x + 862 / 343) := by ring
      have h3 : 0 ≤ 4 * (x + 10 / 7) ^ 2 * (27 / 7 - x) :=
        mul_nonneg (by positivity) (by linarith)
      have h4 : 0 ≤ 4 / 49 * x + 862 / 343 := by linarith
      linarith)
    (fun x h1 ↦ by rw [Ψ₂Sq_negOne19]; exact hpos x (by linarith))
    (fun x h1 ↦ by
      rw [Ψ₂Sq_negOne19]
      have hy : 0 < x - 2 := by linarith
      have e : 121 / 25 * (x - 11 / 10) ^ 3 - (4 * x ^ 3 - 4 * x ^ 2 - 36 * x + 59) =
          (x - 2) * (21 / 25 * (x - 2 - 1733 / 420) ^ 2) + (306563 / 210000 * (x - 2) +
            13209 / 25000) := by ring
      have h3 : 0 ≤ (x - 2) * (21 / 25 * (x - 2 - 1733 / 420) ^ 2) :=
        mul_nonneg hy.le (by positivity)
      have h4 : 0 ≤ 306563 / 210000 * (x - 2) + 13209 / 25000 := by linarith
      linarith)
  have hs1 : Real.sqrt 93 < 9644 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs2 : Real.sqrt (121 / 25 * (2 - 11 / 10)) < 20872 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp1 : 0 < Real.sqrt 93 := Real.sqrt_pos.2 (by norm_num)
  have hp2 : 0 < Real.sqrt (121 / 25 * (2 - 11 / 10)) := Real.sqrt_pos.2 (by norm_num)
  have e1 : (52 / 5) / (9644 / 1000 : ℝ) ≤ 2 * (2 - -16 / 5) / Real.sqrt 93 := by
    rw [show (2 : ℝ) * (2 - -16 / 5) = 52 / 5 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) hp1 hs1.le
  have e2 : 4 / (20872 / 10000 : ℝ) ≤ 4 / Real.sqrt (121 / 25 * (2 - 11 / 10)) :=
    div_le_div_of_nonneg_left (by norm_num) hp2 hs2.le
  have h' : (52 / 5) / (9644 / 1000 : ℝ) + 4 / (20872 / 10000) ≤
      ((E19Q.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).realPeriod := by linarith
  exact h'

/-- **`2 · L(f₁₉ ⊗ χ₋₄, 1) < 2Ω⁻(19a1)`.** -/
theorem hlt19 :
    (Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℂ).re * (ModularForm.L two_pos
        (twistChiD 19 isFundamentalDiscr_neg_four cusp19) 1).re <
      2 * negOnePeriod (E19Q.baseChange ℝ) := by
  obtain ⟨ℓ, hℓ, hle⟩ := L_twist19_m4_le
  rw [hℓ, ofReal_re, ofReal_re]
  have hΩ := negOnePeriod_E19Q_ge
  have hs4 : Real.sqrt ((-4 : ℤ).natAbs : ℝ) = 2 := by
    rw [show (((-4 : ℤ).natAbs : ℕ) : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs4]
  have hnum : (2 * ∑ m ∈ Finset.range (30 + 1),
      |((coeffs19m4.getD m 0 : ℤ) : ℝ)| * (7047 / 10000) ^ m / m +
        4 * (20 / 7) * (8395 / 10000) ^ (30 + 1) / (1 - 8395 / 10000)) <
      (52 / 5) / (9644 / 1000 : ℝ) + 4 / (20872 / 10000) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeffs19m4]
    norm_num
  linarith

/-- **`2 · L(f₁₉ ⊗ χ₋₄, 1) = Ω⁻(19a1)`**, with no hypothesis. -/
theorem sqrt_mul_L_twist19_m4 :
    (Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos
        (twistChiD 19 isFundamentalDiscr_neg_four cusp19) 1 =
      (negOnePeriod (E19Q.baseChange ℝ) : ℂ) :=
  sqrt_mul_L_twist19_m4_eq_of_lt hlt19

/-- **The Petersson identity at `19a1`**, with no hypothesis:
`8π² ⟨f₁₉, f₁₉⟩ = Ω(19a1) · Ω⁻(19a1)`. -/
theorem petersson19 :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp19 (CuspForm.toModularFormₗ cusp19) =
      ((1 * E19Q.minimalRealPeriod * negOnePeriod (E19Q.baseChange ℝ) : ℝ) : ℂ) :=
  petersson19_of_lt hlt19

end Level19

end TauTrack.Corners.ShaAmplitude
