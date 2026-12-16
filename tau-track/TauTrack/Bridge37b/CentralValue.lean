/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Bridge37b.PeriodBounds
import TauTrack.PeriodBridge.CentralValue

/-!
# `L(37b1, 1) = Ω/3`

Through the bridge `X₀(37) → 37b1` (`Bridge.lean`), `exp_W(L(f_b, 1)) = T₀` with `3T₀ = O`, and
`2·3·L(f_b, 1) = k·Ω` with `k` prime to `3` (`two_mul_mul_L_one_eq_of_bounds`, `Δ = 37³ > 0`,
`Ω = 2ω`). The bounds `1/2 < L(f_b, 1) < 41/50` (`LBounds.lean`) and `5/6 ≤ ω ≤ 3/2`
(`PeriodBounds.lean`) give `0 < L(f_b, 1) < ω`, so `T₀ ≠ O`, and `Ω < 6L(f_b, 1) < 4Ω`, so
`k = 2`.

## Main results

* `isGlobalMinimal_E37bQ`: `y² + y = x³ + x² − 23x − 50` is a global minimal model
  (`c₄ = 1120` is prime to `Δ = 37³`).
* `minimalRealPeriod_E37bQ_eq`: `Ω(37b1) = 2ω`.
* `T₀37b_ne_zero`, `addOrderOf_T₀37b`, `T₀37b_eq`: **`T₀ = ±(8, 18)` has order three.**
* `L_cusp37b_one_eq_period_div_three`: **`L(f_b, 1) = Ω/3`.**
* `continuation_E37bQ_one_eq_period_div_three`: **every continuation of `L(37b1, s)` takes the
  value `Ω/3` at `s = 1`**, and `exists_isContinuationOn_univ_E37bQ'`: there is one on all of `ℂ`.
-/

open Complex Real Set Filter Topology TauCeti WeierstrassCurve
open scoped PeriodPair

noncomputable section

namespace TauTrack.Bridge37b

open TauTrack.BSDLadder.EichlerShimura37b TauTrack.HeegnerBridge.Instances TauTrack.HeegnerBridge
open TauTrack.PeriodBridge TauTrack.Szpiro.RealPeriod

/-! ### The minimal model and its real period -/

theorem c₄_curve37b1 : curve37b1.c₄ = 1120 := by
  simp [c₄, b₂, b₄]

theorem isCoprime_c₄_Δ_curve37b1 : IsCoprime curve37b1.c₄ curve37b1.Δ := by
  rw [c₄_curve37b1, Δ_curve37b1, Int.isCoprime_iff_gcd_eq_one]
  norm_num

/-- **`y² + y = x³ + x² − 23x − 50` is a global minimal model.** -/
theorem isGlobalMinimal_E37bQ : WeierstrassCurve.IsGlobalMinimal ℤ E37bQ :=
  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve37b1
    isCoprime_c₄_Δ_curve37b1.symm

theorem Δ_E37bQ : E37bQ.Δ = 37 ^ 3 := by
  simp only [E37bQ, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_curve37b1]
  norm_num

/-- The least positive real period `ω` of 37b1. -/
def ω37b : ℝ := (exists_isRealPeriod_periodLattice E37bQ).choose

theorem isRealPeriod_ω37b :
    S51.IsRealPeriod (E37bQ.baseChange ℂ).periodLattice.toAddSubgroup ω37b :=
  (exists_isRealPeriod_periodLattice E37bQ).choose_spec

/-- **`Ω(37b1) = 2ω`**: two real components. -/
theorem minimalRealPeriod_E37bQ_eq : E37bQ.minimalRealPeriod = 2 * ω37b := by
  rw [isGlobalMinimal_E37bQ.minimalRealPeriod_eq]
  exact realPeriod_baseChange_eq_two_mul E37bQ (by rw [Δ_E37bQ]; norm_num)
    isRealPeriod_ω37b.1 isRealPeriod_ω37b.2.1 isRealPeriod_ω37b.2.2

/-! ### The point `T₀` -/

/-- `L(f_b, 1)` is not a period: `0 < L(f_b, 1) < ω`. -/
theorem L37b_notMem : L37b ∉ (E37bQ.baseChange ℂ).periodLattice := by
  intro h
  rw [L37b_eq_re] at h
  obtain ⟨n, hn⟩ := isRealPeriod_ω37b.2.2 _ h (Complex.ofReal_im _)
  have hn' : L37b.re = n * ω37b := by exact_mod_cast hn
  have h1 := L37b_re_gt
  have h2 := L37b_re_lt
  have h3 := omega37b_ge isRealPeriod_ω37b
  have a : (0 : ℝ) < n := by
    by_contra h
    nlinarith [not_lt.mp h]
  have b : (n : ℝ) < 1 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have a' : (0 : ℤ) < n := by exact_mod_cast a
  have b' : n < 1 := by exact_mod_cast b
  omega

theorem T₀37b_ne_zero : T₀37b ≠ 0 := by
  intro h
  apply L37b_notMem
  rw [← GenusOneBSD.expCurve_eq_zero_iff, expCurve_L_one, h]
  rfl

/-- **`T₀` has order three.** -/
theorem addOrderOf_T₀37b : addOrderOf T₀37b = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact addOrderOf_eq_prime three_nsmul_T₀37b T₀37b_ne_zero

/-- **`T₀ = ±(8, 18)`.** -/
theorem T₀37b_eq : T₀37b = P8 ∨ T₀37b = -P8 :=
  T₀37b_cases.resolve_left T₀37b_ne_zero

theorem addOrderOf_P8 : addOrderOf P8 = 3 := by
  rcases T₀37b_eq with h | h
  · rw [← h, addOrderOf_T₀37b]
  · rw [← addOrderOf_neg, ← h, addOrderOf_T₀37b]

/-! ### The central value -/

/-- **`L(f_b, 1) = Ω/3`.** -/
theorem L_cusp37b_one_eq_period_div_three :
    L37b = ((E37bQ.minimalRealPeriod / 3 : ℝ) : ℂ) := by
  have hΩ := minimalRealPeriod_E37bQ_eq
  have h1 := L37b_re_gt
  have h2 := L37b_re_lt
  have h3 := omega37b_ge isRealPeriod_ω37b
  have h4 := omega37b_le isRealPeriod_ω37b
  have hm : (addOrderOf fricke37b.T₀ : ℝ) = 3 := by
    rw [fricke37b_T₀, addOrderOf_T₀37b]
    norm_num
  have hL : ModularForm.L two_pos bridge37b.f 1 = L37b := rfl
  have h := fricke37b.two_mul_mul_L_one_eq_of_bounds isGlobalMinimal_E37bQ
    (by rw [Δ_E37bQ]; norm_num) (a := 1) (b := 4) (k₀ := 2)
    (by rw [hm, hL, hΩ]; nlinarith) (by rw [hm, hL, hΩ]; nlinarith)
    (fun k hk ha hb ↦ by
      rw [fricke37b_T₀, addOrderOf_T₀37b] at hk
      have ha' : (1 : ℤ) < k := by exact_mod_cast ha
      have hb' : k < 4 := by exact_mod_cast hb
      have hk3 : k ≠ 3 := by
        rintro rfl
        rw [Int.isCoprime_iff_gcd_eq_one] at hk
        norm_num at hk
      omega)
  rw [hm, hL] at h
  rw [L37b_eq_re]
  congr 1
  push_cast at h
  linarith

/-- **`L(37b1, 1) = Ω/3`** for every continuation of `L(37b1, s)` to a domain containing `1`. -/
theorem continuation_E37bQ_one_eq_period_div_three ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37bQ.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((E37bQ.minimalRealPeriod / 3 : ℝ) : ℂ) := by
  rw [bridge37b.eqOn_L hF h₁]
  exact L_cusp37b_one_eq_period_div_three

/-- `L(37b1, s)` continues to all of `ℂ`, with value `Ω/3` at `s = 1`. -/
theorem exists_isContinuationOn_univ_E37bQ' :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E37bQ.LFunction) F Set.univ ∧
      F 1 = ((E37bQ.minimalRealPeriod / 3 : ℝ) : ℂ) := by
  obtain ⟨F, hF⟩ := bridge37b.exists_isContinuationOn_univ
  exact ⟨F, hF, continuation_E37bQ_one_eq_period_div_three hF (Set.mem_univ _)⟩

end TauTrack.Bridge37b
