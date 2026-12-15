/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Bridge37b.Bridge

/-!
# `1/2 < L(f_b, 1) < 41/50`

With `f_b ∣₂ W₃₇ = −f_b`, `L(f_b, 1) = 2·𝓔_f(i/√37) = 2 Σ_{m ≥ 1} (aₘ/m) qᵐ` with
`q = e^{−2π/√37}` (`L_one_eq_two_mul_eichler` and TauCeti's `hasSum_eichlerIntegral`). Then
`1/3 ≤ q ≤ e^{−1}`, the terms `2 ≤ m ≤ 40` contribute at most `q/10` in absolute value (exact
rational arithmetic, `finBoundDivQ`), and the tail at most `q/1000` (`abs_cR_mul_pow_le`).

## Main results

* `hasSum_eichler_re`: `Re 𝓔_f(i/√37) = Σ (aₘ/m) qᵐ`.
* `L37b_re_gt`, `L37b_re_lt`: **`1/2 < L(f_b, 1) < 41/50`**.

(Numerically `L(f_b, 1) = 0.72568106…`, `q = 0.35595…`; not asserted.)
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology PowerSeries TauCeti

noncomputable section

namespace TauTrack.Bridge37b

open TauTrack.S52 TauTrack.EichlerFricke TauTrack.BSDLadder.Rank37b

/-- `q = e^{−2π/√37}`, the value of `e^{2πiτ}` at the Fricke fixed point `τ = i/√37`. -/
def q37 : ℝ := Real.exp (-(2 * π * (1 / √(37 : ℝ))))

theorem q37_pos : 0 < q37 := Real.exp_pos _

/-- `Re 𝓔_f(i/√37) = Σ_{m ≥ 1} (aₘ/m) qᵐ`. -/
theorem hasSum_eichler_re :
    HasSum (fun m : ℕ ↦ cR m / m * q37 ^ m)
      (eichler cusp37b (GenusOneBSD.frickeFixedPoint 37)).re := by
  have hsum := TauCeti.hasSum_eichlerIntegral (f := cusp37b) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex cusp37b
      (TauCeti.one_mem_strictPeriods_Gamma0_map 37))
    (ModularFormClass.holo cusp37b) (ModularFormClass.bdd_at_infty cusp37b) 1
    (GenusOneBSD.frickeFixedPoint 37)
  have hre := ((Complex.hasSum_iff _ _).mp hsum).1
  refine hre.congr_fun fun m ↦ ?_
  have h1 : (GenusOneBSD.frickeFixedPoint 37 : ℂ) = Complex.I * ((1 / √(37 : ℝ) : ℝ) : ℂ) := by
    rw [GenusOneBSD.coe_frickeFixedPoint]
    push_cast
    ring
  have hq : Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint 37 : ℂ) ^ m =
      ((q37 ^ m : ℝ) : ℂ) := by
    rw [h1, qParam_pow_eq]
    rfl
  symm
  change (((1 : ℂ) / (m : ℂ)) ^ 1 * (qExpansion 1 cusp37b).coeff m *
    Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint 37 : ℂ) ^ m).re = _
  rw [pow_one, coeff_eq_cR m, hq]
  have hterm : (1 : ℂ) / (m : ℂ) * (cR m : ℂ) * ((q37 ^ m : ℝ) : ℂ) =
      ((cR m / m * q37 ^ m : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

theorem L37b_re_eq : L37b.re = 2 * (eichler cusp37b (GenusOneBSD.frickeFixedPoint 37)).re := by
  have h := congrArg Complex.re (L_one_eq_two_mul_eichler cusp37b frickeEigen_cusp37b)
  rw [h]
  simp

/-- `1/3 ≤ q ≤ e^{−1}`: `1 ≤ 2π/√37 ≤ 26/25` and `e^{26/25} < 3`. -/
theorem q37_bounds : 1 / 3 ≤ q37 ∧ q37 ≤ Real.exp (-1) := by
  have hs0 : 0 < √(37 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : (608 / 100 : ℝ) < √(37 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2 : √(37 : ℝ) < 6083 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(37 : ℝ)) = 2 * π / √(37 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(37 : ℝ) ≤ 26 / 25 := by
      rw [div_le_iff₀ hs0]
      nlinarith
    have he : Real.exp (26 / 25 : ℝ) < 3 := by
      have h1 := Real.exp_one_lt_d9
      have h2 := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 25 : ℝ)) (by norm_num)
        (by norm_num)
      have e : Real.exp (26 / 25 : ℝ) = Real.exp 1 * Real.exp (1 / 25) := by
        rw [← Real.exp_add]
        norm_num
      rw [e]
      have h0 := Real.exp_pos (1 / 25 : ℝ)
      calc Real.exp 1 * Real.exp (1 / 25) < 2.7182818286 * (1 / (1 - 1 / 25)) :=
            mul_lt_mul'' h1 h2 (Real.exp_pos 1).le h0.le
        _ < 3 := by norm_num
    have hle : Real.exp (2 * π / √(37 : ℝ)) ≤ 3 :=
      ((Real.exp_le_exp.mpr harg).trans he.le)
    rw [q37, ha, Real.exp_neg]
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    simpa using hle
  · rw [q37, ha, Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ hs0]
    nlinarith

/-- `Σ_{m=2}^{40} (|aₘ|/m)·(46/125)^{m−1} ≤ 1/10`, in exact rational arithmetic. -/
theorem finBoundDivQ : ∑ i ∈ Finset.range 39, ((BSDLadder.Rank37b.coeffs37b.getD (i + 1 + 1) 0).natAbs : ℚ) /
    ((i + 1 + 1 : ℕ) : ℚ) * (46 / 125 : ℚ) ^ (i + 1) ≤ 1 / 10 := by
  decide +kernel

theorem finBoundDivR : ∑ i ∈ Finset.range 39, ((BSDLadder.Rank37b.coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ) /
    ((i + 1 + 1 : ℕ) : ℝ) * (46 / 125 : ℝ) ^ (i + 1) ≤ 1 / 10 := by
  have h := (Rat.cast_le (K := ℝ)).2 finBoundDivQ
  push_cast at h ⊢
  exact h

/-- **The series against its first term**: `|Σ (aₘ/m) qᵐ − q| ≤ (101/1000)·q` for
`0 < q ≤ e^{−1}`. -/
theorem abs_sub_le_of_hasSum {q : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-1)) {S : ℝ}
    (h : HasSum (fun m : ℕ ↦ cR m / m * q ^ m) S) : |S - q| ≤ q * (101 / 1000) := by
  have hq' : q ≤ 46 / 125 := hq.trans exp_neg_one_le
  have hs := h.summable
  rw [← h.tsum_eq, ← hs.sum_add_tsum_nat_add 41, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : cR 0 / ((0 : ℕ) : ℝ) * q ^ 0 = 0 := by simp
  have h1 : cR (0 + 1) / ((0 + 1 : ℕ) : ℝ) * q ^ (0 + 1) = q := by
    rw [zero_add, cR_one]
    simp
  rw [h0, h1]
  -- the terms `2 ≤ m ≤ 40`
  have hfin : |∑ i ∈ Finset.range 39, cR (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ) * q ^ (i + 1 + 1)| ≤
      q * (1 / 10) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range 39,
        |cR (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ) * q ^ (i + 1 + 1)| ≤
          q * (((BSDLadder.Rank37b.coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ) / ((i + 1 + 1 : ℕ) : ℝ) *
            (46 / 125 : ℝ) ^ (i + 1)) := fun i hi ↦ by
      have hi' : i + 1 + 1 < 41 := by
        rw [Finset.mem_range] at hi
        omega
      have hc : |cR (i + 1 + 1)| = ((BSDLadder.Rank37b.coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ) := by
        rw [cR_eq _ hi', Nat.cast_natAbs, Int.cast_abs]
      have hp : q ^ (i + 1) ≤ (46 / 125 : ℝ) ^ (i + 1) := pow_le_pow_left₀ hq0.le hq' _
      have hm : (0 : ℝ) < ((i + 1 + 1 : ℕ) : ℝ) := by positivity
      rw [abs_mul, abs_div, abs_of_pos hm, abs_of_nonneg (pow_nonneg hq0.le _), hc, pow_succ q (i + 1)]
      have hA : (0 : ℝ) ≤ ((BSDLadder.Rank37b.coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ) / ((i + 1 + 1 : ℕ) : ℝ) := by
        positivity
      have := mul_le_mul_of_nonneg_left hp (mul_nonneg hq0.le hA)
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left finBoundDivR hq0.le
  -- the tail `m ≥ 41`
  have htail : |∑' i : ℕ, cR (i + 41) / ((i + 41 : ℕ) : ℝ) * q ^ (i + 41)| ≤
      q * (1492992 * (1 / 2 : ℝ) ^ 40) := by
    have e : (fun i : ℕ ↦ q * (1492992 * (1 / 2 : ℝ) ^ (i + 41))) =
        fun i : ℕ ↦ (q * (1492992 * (1 / 2 : ℝ) ^ 41)) * (1 / 2 : ℝ) ^ i := by
      funext i
      ring
    have hg : Summable fun i : ℕ ↦ q * (1492992 * (1 / 2 : ℝ) ^ (i + 41)) := by
      rw [e]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ i : ℕ, ‖cR (i + 41) / ((i + 41 : ℕ) : ℝ) * q ^ (i + 41)‖ ≤
        q * (1492992 * (1 / 2 : ℝ) ^ (i + 41)) := fun i ↦ by
      have h1 := abs_cR_mul_pow_le hq0 hq (i + 40)
      have hm1 : (1 : ℝ) ≤ ((i + 41 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 41)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((i + 41 : ℕ) : ℝ)),
        abs_of_nonneg (pow_nonneg hq0.le _)]
      have h2 : |cR (i + 41)| / ((i + 41 : ℕ) : ℝ) ≤ |cR (i + 41)| :=
        div_le_self (abs_nonneg _) hm1
      exact (mul_le_mul_of_nonneg_right h2 (pow_nonneg hq0.le _)).trans h1
    have hsum_g : ∑' i : ℕ, q * (1492992 * (1 / 2 : ℝ) ^ (i + 41)) =
        q * (1492992 * (1 / 2 : ℝ) ^ 40) := by
      rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
      ring
    rw [← hsum_g, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hg.hasSum hle
  have hnum : (1492992 : ℝ) * (1 / 2) ^ 40 < 1 / 1000 := by norm_num
  have hq1 : q * (1492992 * (1 / 2 : ℝ) ^ 40) < q * (1 / 1000) := mul_lt_mul_of_pos_left hnum hq0
  generalize ∑ i ∈ Finset.range 39, cR (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ) * q ^ (i + 1 + 1) = A
    at hfin ⊢
  generalize ∑' i : ℕ, cR (i + 41) / ((i + 41 : ℕ) : ℝ) * q ^ (i + 41) = B at htail ⊢
  have e : A + q + 0 + B - q = A + B := by ring
  rw [e]
  refine (abs_add_le A B).trans ?_
  linarith

/-- **`1/2 < L(f_b, 1)`.** -/
theorem L37b_re_gt : 1 / 2 < L37b.re := by
  obtain ⟨h1, h2⟩ := q37_bounds
  have h := abs_sub_le_of_hasSum q37_pos h2 hasSum_eichler_re
  rw [L37b_re_eq]
  have := (abs_le.mp h).1
  nlinarith

/-- **`L(f_b, 1) < 41/50`.** -/
theorem L37b_re_lt : L37b.re < 41 / 50 := by
  obtain ⟨h1, h2⟩ := q37_bounds
  have h3 := h2.trans exp_neg_one_le
  have h := abs_sub_le_of_hasSum q37_pos h2 hasSum_eichler_re
  rw [L37b_re_eq]
  have := (abs_le.mp h).2
  nlinarith

end TauTrack.Bridge37b
