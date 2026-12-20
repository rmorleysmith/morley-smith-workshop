/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.GridCert
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The constants of a grid certificate

`GridCert.seriesK_pos_of_grid` takes enclosures of `1/x`, of `e^{−x/D}` and of the logarithms
`log((D + k)/D)`, `0 ≤ k < D`. This file reduces them to kernel checks:

* `consts_of_check`: for `x = 2π/√N`, from `s² ≤ N ≤ s'²`, the twenty-digit enclosure of `π`
  (`Real.pi_gt_d20`, `Real.pi_lt_d20`) and the Taylor bound for `exp` (`Real.exp_bound`).
* `logs_of_check`: `log r = −log(1 − y)`, `y = 1 − 1/r`, by the partial sums of `Σ yⁱ/i` with
  Mathlib's remainder bound (`Real.abs_log_sub_add_sum_range_le`).
-/

@[expose] public section

open Real Finset
open TauTrack.TwistFamily.DerivSeries (xN xN_pos)

namespace TauTrack.RankTwoTwist.Grid

/-! ### Logarithms -/

/-- `Σ_{i<n} y^{i+1}/(i+1)`. -/
def logSeries (y : ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, y ^ (i + 1) / (i + 1)

/-- The remainder bound `y^{n+1}/(1 − y)`. -/
def logErr (y : ℚ) (n : ℕ) : ℚ := y ^ (n + 1) / (1 - y)

theorem log_mem_of_series {r : ℚ} (hr : 1 ≤ r) (n : ℕ) :
    ((logSeries (1 - 1 / r) n - logErr (1 - 1 / r) n : ℚ) : ℝ) ≤ log r ∧
      log r ≤ ((logSeries (1 - 1 / r) n + logErr (1 - 1 / r) n : ℚ) : ℝ) := by
  have hr0 : (0 : ℝ) < r := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set y : ℝ := 1 - 1 / (r : ℝ) with hy
  have hy0 : 0 ≤ y := by
    rw [hy, sub_nonneg, div_le_one hr0]
    exact_mod_cast hr
  have hy1 : y < 1 := by
    rw [hy]
    have : 0 < 1 / (r : ℝ) := by positivity
    linarith
  have habs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have h := Real.abs_log_sub_add_sum_range_le habs n
  have hlog : log (1 - y) = -log r := by
    rw [hy, sub_sub_cancel, one_div, Real.log_inv]
  rw [hlog, abs_of_nonneg hy0, abs_le] at h
  have hS : ((logSeries (1 - 1 / r) n : ℚ) : ℝ) = ∑ i ∈ range n, y ^ (i + 1) / (i + 1) := by
    simp [logSeries, hy]
  have hE : ((logErr (1 - 1 / r) n : ℚ) : ℝ) = y ^ (n + 1) / (1 - y) := by
    simp [logErr, hy]
  push_cast
  rw [hS, hE]
  constructor <;> linarith [h.1, h.2]

/-- The check of the logarithm enclosures `LR`. -/
def checkLogs (D n : ℕ) (LR : List (ℚ × ℚ)) : Bool :=
  (List.range D).all fun k ↦
    decide ((LR.getD k (0, 0)).1 ≤
        logSeries (1 - 1 / ((D + k : ℕ) / D : ℚ)) n - logErr (1 - 1 / ((D + k : ℕ) / D : ℚ)) n) &&
      decide (logSeries (1 - 1 / ((D + k : ℕ) / D : ℚ)) n +
        logErr (1 - 1 / ((D + k : ℕ) / D : ℚ)) n ≤ (LR.getD k (0, 0)).2)

theorem logs_of_check {D n : ℕ} (hD : 0 < D) {LR : List (ℚ × ℚ)} (h : checkLogs D n LR = true) :
    ∀ k < D, ((LR.getD k (0, 0)).1 : ℝ) ≤ log (((D + k : ℕ) : ℝ) / D) ∧
      log (((D + k : ℕ) : ℝ) / D) ≤ (LR.getD k (0, 0)).2 := by
  intro k hk
  simp only [checkLogs, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h k hk
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hr : (1 : ℚ) ≤ ((D + k : ℕ) / D : ℚ) := by
    rw [le_div_iff₀ hDq, one_mul]
    exact_mod_cast Nat.le_add_right D k
  have hm := log_mem_of_series hr n
  have hcast : ((((D + k : ℕ) / D : ℚ)) : ℝ) = ((D + k : ℕ) : ℝ) / D := by push_cast; ring
  rw [hcast] at hm
  constructor
  · exact le_trans (by exact_mod_cast h1) hm.1
  · exact le_trans hm.2 (by exact_mod_cast h2)

/-! ### `1/x` and `e^{−x/D}` -/

/-- The lower end of `π` (`Real.pi_gt_d20`). -/
def piLo : ℚ := 314159265358979323846 / 10 ^ 20

/-- The upper end of `π` (`Real.pi_lt_d20`). -/
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

theorem piLo_lt : (piLo : ℝ) < π := by
  have := Real.pi_gt_d20
  simp only [piLo]
  push_cast
  norm_num at this ⊢
  linarith

theorem lt_piHi : π < (piHi : ℝ) := by
  have := Real.pi_lt_d20
  simp only [piHi]
  push_cast
  norm_num at this ⊢
  linarith

/-- The Taylor polynomial `Σ_{i<n} tⁱ/i!`. -/
def expTaylor (t : ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, t ^ i / (Nat.factorial i : ℚ)

/-- The remainder bound `|t|ⁿ (n + 1)/(n! n)`. -/
def expErr (t : ℚ) (n : ℕ) : ℚ := |t| ^ n * ((n + 1 : ℕ) / ((Nat.factorial n : ℚ) * n))

theorem exp_mem_of_taylor {t : ℚ} (ht : |t| ≤ 1) {n : ℕ} (hn : 0 < n) :
    ((expTaylor t n - expErr t n : ℚ) : ℝ) ≤ exp t ∧ exp t ≤ ((expTaylor t n + expErr t n : ℚ) : ℝ) := by
  have ht' : |(t : ℝ)| ≤ 1 := by exact_mod_cast ht
  have h := Real.exp_bound ht' hn
  rw [abs_le] at h
  have hT : ((expTaylor t n : ℚ) : ℝ) = ∑ m ∈ range n, (t : ℝ) ^ m / (m.factorial : ℝ) := by
    simp [expTaylor]
  have hE : ((expErr t n : ℚ) : ℝ) = |(t : ℝ)| ^ n * ((n.succ : ℝ) / (n.factorial * n)) := by
    simp [expErr]
  push_cast
  rw [hT, hE]
  constructor <;> linarith [h.1, h.2]

/-- **The check of the constants**: `s² ≤ N ≤ s'²`, `ul ≤ s/(2π) `, `s'/(2π) ≤ uh`, and the
Taylor enclosures of `e^{−t}` at the ends `t = 2π/(D s')`, `2π/(D s)` of `x/D`. -/
def checkConsts (N D P : ℕ) (s s' : ℚ) (n : ℕ) (ul uh : ℚ) (wl wh : ℕ) : Bool :=
  let tl := 2 * piLo / (D * s')
  let th := 2 * piHi / (D * s)
  decide (0 < s) && decide (0 < s') && decide (s ^ 2 ≤ N) && decide ((N : ℚ) ≤ s' ^ 2) &&
    decide (0 < D) &&
    decide (ul ≤ s / (2 * piHi)) && decide (s' / (2 * piLo) ≤ uh) && decide (th ≤ 1) &&
    decide (0 < n) && decide (vq P wl ≤ expTaylor (-th) n - expErr (-th) n) &&
    decide (expTaylor (-tl) n + expErr (-tl) n ≤ vq P wh)

theorem consts_of_check {N D P : ℕ} [NeZero N] {s s' : ℚ} {n : ℕ} {ul uh : ℚ} {wl wh : ℕ}
    (h : checkConsts N D P s s' n ul uh wl wh = true) :
    (ul : ℝ) ≤ (xN N)⁻¹ ∧ (xN N)⁻¹ ≤ uh ∧ val P wl ≤ exp (-xN N / D) ∧
      exp (-xN N / D) ≤ val P wh := by
  simp only [checkConsts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hs'0⟩, hsN⟩, hNs⟩, hD⟩, hul⟩, huh⟩, hth⟩, hn⟩, hwl⟩, hwh⟩ := h
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hs'R : (0 : ℝ) < s' := by exact_mod_cast hs'0
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hsq : (s : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by exact_mod_cast hsN)
  have hsq' : Real.sqrt N ≤ s' := by
    calc Real.sqrt N ≤ Real.sqrt ((s' : ℝ) ^ 2) := Real.sqrt_le_sqrt (by exact_mod_cast hNs)
      _ = s' := Real.sqrt_sq hs'R.le
  have hsqN : 0 < Real.sqrt N := hsR.trans_le hsq
  have hpl := piLo_lt
  have hph := lt_piHi
  have hpl0 : (0 : ℝ) < piLo := by norm_num [piLo]
  have hpl0q : (0 : ℚ) < piLo := by norm_num [piLo]
  have hxinv : (xN N)⁻¹ = Real.sqrt N / (2 * π) := by rw [xN, inv_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hxinv]
    calc (ul : ℝ) ≤ s / (2 * piHi) := by exact_mod_cast hul
      _ ≤ Real.sqrt N / (2 * π) := div_le_div₀ hsqN.le hsq (by positivity) (by linarith)
  · rw [hxinv]
    calc Real.sqrt N / (2 * π) ≤ s' / (2 * piLo) :=
          div_le_div₀ hs'R.le hsq' (by positivity) (by linarith)
      _ ≤ uh := by exact_mod_cast huh
  · -- `x/D ≤ th`
    have hxD : xN N / D ≤ ((2 * piHi / (D * s) : ℚ) : ℝ) := by
      rw [xN]
      push_cast
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : π * s ≤ piHi * Real.sqrt N := mul_le_mul hph.le hsq hsR.le (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * D)
      linarith
    have hth' : |(-(2 * piHi / (D * s)) : ℚ)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (div_nonneg (by norm_num [piHi])
        (mul_nonneg (Nat.cast_nonneg D) hs.le))]
      exact hth
    have hm := (exp_mem_of_taylor hth' hn).1
    calc val P wl = ((vq P wl : ℚ) : ℝ) := (cast_vq P wl).symm
      _ ≤ ((expTaylor (-(2 * piHi / (D * s))) n - expErr (-(2 * piHi / (D * s))) n : ℚ) : ℝ) := by
          exact_mod_cast hwl
      _ ≤ exp ((-(2 * piHi / (D * s)) : ℚ) : ℝ) := hm
      _ ≤ exp (-xN N / D) := by
          apply exp_le_exp.2
          push_cast at hxD ⊢
          rw [neg_div]
          linarith
  · -- `tl ≤ x/D`
    have hxD : ((2 * piLo / (D * s') : ℚ) : ℝ) ≤ xN N / D := by
      rw [xN]
      push_cast
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : piLo * Real.sqrt N ≤ π * s' := mul_le_mul hpl.le hsq' hsqN.le (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * D)
      linarith
    have htl : |(-(2 * piLo / (D * s')) : ℚ)| ≤ 1 := by
      have hDq : (0 : ℚ) < D := by exact_mod_cast hD
      rw [abs_neg, abs_of_nonneg (div_nonneg (by norm_num [piLo])
        (mul_nonneg (Nat.cast_nonneg D) hs'0.le))]
      refine le_trans ?_ hth
      have hss' : s ≤ s' := by exact_mod_cast hsq.trans hsq'
      have hpp : piLo ≤ piHi := by norm_num [piLo, piHi]
      exact div_le_div₀ (by norm_num [piHi]) (by linarith) (mul_pos hDq hs)
        (mul_le_mul_of_nonneg_left hss' hDq.le)
    have hm := (exp_mem_of_taylor htl hn).2
    calc exp (-xN N / D) ≤ exp ((-(2 * piLo / (D * s')) : ℚ) : ℝ) := by
          apply exp_le_exp.2
          push_cast at hxD ⊢
          rw [neg_div]
          linarith
      _ ≤ ((expTaylor (-(2 * piLo / (D * s'))) n + expErr (-(2 * piLo / (D * s'))) n : ℚ) : ℝ) :=
          hm
      _ ≤ ((vq P wh : ℚ) : ℝ) := by exact_mod_cast hwh
      _ = val P wh := cast_vq P wh

end TauTrack.RankTwoTwist.Grid
