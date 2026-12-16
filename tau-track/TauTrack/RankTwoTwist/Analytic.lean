/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.SecondDeriv
import TauTrack.RankTwoTwist.Coeffs
import TauTrack.RankTwoTwist.Fricke
import TauTrack.TwistFamily.TwistDeriv

/-!
# `L″(E, 1) ≠ 0` for `E = 19a1 ⊗ χ₋₂₃`: the certificate at level `10051`

`F = f₁₉ ⊗ χ₋₂₃` (`formT`) satisfies `F(−1/(N′z)) = −N′ z² F(z)`, `N′ = 10051` (`Fricke.lean`), its
coefficients are those of `E` (`Twist.lean`), and `|aₘ| ≤ m²`. So (`SecondDeriv.lean`), when
`L(F, 1) = 0`,

  `L″(F, 1) = 2x Σ aₘ K(m x)`,  `x = 2π/√10051 = 0.062672…`,  `K(y) = ∫₁^∞ log² t · e^{−yt} dt`,

and this file certifies `Σ aₘ K(m x) > 0` in exact rational arithmetic (numerically
`Σ aₘ K(m x) = 51.872…`):

* `xT_gt`, `xT_lt`, `inv_xT_ge`, `inv_xT_le`, `exp_neg_xT_ge`, `exp_neg_xT_le`: enclosures of `x`,
  `1/x`, `e^{−x}` (Mathlib's `π` and `log 2` bounds, Taylor with remainder).
* `K_xT_ge`: **`K(x) ≥ 98.13`** (eight dyadic chords of `log` on `[1, 256]`; the value is
  `100.97…`). `K_mul_xT_le`: `K(m x) ≤ Uₘ` by the tangent of `log` at `2^{kₘ}`.
* `certT`: the tail `m > 100` is at most `2.37`, the negative terms `m ≤ 100` at most `78.40`,
  against `98.13` (recomputed by `scripts/numerics/rank_two_twist/certificate.py`).
* `seriesT_pos`: **`Σ aₘ K(m x) > 0`**.
* `analyticOrderAt_L_formT_eq_two`: **if `L(F, 1) = 0`, then `L(F, s)` vanishes to order exactly
  two at `s = 1`**, and `deriv_deriv_L_formT_pos`: `L″(F, 1) > 0`.

The method is that of J. Buhler, B. Gross, D. Zagier (Math. Comp. 44 (1985)) and J. Cremona
(*Algorithms for modular elliptic curves*, §2.13); the template is `TwistFamily/Deriv19.lean`.
-/

open UpperHalfPlane hiding I
open Real WeierstrassCurve TauCeti ModularForm CongruenceSubgroup
open TauTrack.TwistFamily.DerivSeries (xN xN_pos)
open TauTrack.BSDLadder.Rank389 (K)

namespace TauTrack.RankTwoTwist

instance neZero_levelT : NeZero (19 * (-23 : ℤ).natAbs ^ 2) := ⟨by decide⟩

/-! ### Enclosures of `x = 2π/√10051`, `1/x`, `e^{−x}` -/

/-- `x = 2π/√10051`, the argument of the series at level `10051 = 19 · 23²`. -/
noncomputable abbrev xT : ℝ := xN (19 * (-23 : ℤ).natAbs ^ 2)

theorem xT_eq : xT = 2 * π / Real.sqrt 10051 := by
  rw [xT, xN]
  norm_num

theorem sqrt10051_gt : (1002546757 / 10000000 : ℝ) < Real.sqrt 10051 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt10051_lt : Real.sqrt 10051 < 1002546758 / 10000000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem xT_pos : 0 < xT := xN_pos _

theorem xT_gt : (62672228 / 1000000000 : ℝ) < xT := by
  rw [xT_eq, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_gt_d6, sqrt10051_lt]

theorem xT_lt : xT < 62672250 / 1000000000 := by
  rw [xT_eq, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_lt_d6, sqrt10051_gt]

/-- Lower end of `1/x`. -/
def uT : ℚ := 15956025 / 1000000
/-- Upper end of `1/x`. -/
def uT' : ℚ := 15956031 / 1000000
/-- Lower end of `e^{−x}`. -/
def qT : ℚ := 9392512 / 10000000
/-- Upper end of `e^{−x}`. -/
def qT' : ℚ := 9392514 / 10000000
/-- Lower end of `log 2`. -/
def lT : ℚ := 6931471803 / 10000000000
/-- Upper end of `log 2`. -/
def lT' : ℚ := 6931471808 / 10000000000

theorem inv_xT_ge : (uT : ℝ) ≤ xT⁻¹ := by
  rw [le_inv_comm₀ (by norm_num [uT]) xT_pos]
  have := xT_lt
  norm_num [uT] at this ⊢
  linarith

theorem inv_xT_le : xT⁻¹ ≤ uT' := by
  rw [inv_le_comm₀ xT_pos (by norm_num [uT'])]
  have := xT_gt
  norm_num [uT'] at this ⊢
  linarith

theorem exp_neg_xT_ge : (qT : ℝ) ≤ Real.exp (-xT) := by
  have h := Real.exp_bound (x := -(62672250 / 1000000000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 6)
    (by norm_num)
  have h2 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-(250689 / 4000000 : ℝ)) ≤ Real.exp (-xT) :=
    Real.exp_le_exp.2 (by have := xT_lt; linarith)
  have h4 : ((qT : ℚ) : ℝ) = 9392512 / 10000000 := by norm_num [qT]
  rw [h4]
  linarith

theorem exp_neg_xT_le : Real.exp (-xT) ≤ qT' := by
  have h := Real.exp_bound (x := -(62672228 / 1000000000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 6)
    (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-xT) ≤ Real.exp (-(15668057 / 250000000 : ℝ)) :=
    Real.exp_le_exp.2 (by have := xT_gt; linarith)
  have h4 : ((qT' : ℚ) : ℝ) = 9392514 / 10000000 := by norm_num [qT']
  rw [h4]
  linarith

theorem lT_le : (lT : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num [lT] at this ⊢
  linarith

theorem le_lT' : Real.log 2 ≤ lT' := by
  have := Real.log_two_lt_d9
  norm_num [lT'] at this ⊢
  linarith

/-! ### Bounds for `K` -/

/-- The chord lower bound for `K(x)`, in exact arithmetic. -/
def ellT : ℚ := lT ^ 2 * ∑ j ∈ Finset.range 8, chordLowK uT uT' qT qT' j

theorem chordT_nonneg : 0 ≤ ∑ j ∈ Finset.range 8, chordLowK uT uT' qT qT' j := by
  decide +kernel

/-- **`K(x) ≥ 98.13`** (`ellT = 98.1337…`). -/
theorem K_xT_ge : (ellT : ℝ) ≤ K xT :=
  le_K_of_bounds xT_pos 8 (by norm_num [uT]) inv_xT_ge inv_xT_le (by norm_num [qT])
    exp_neg_xT_ge exp_neg_xT_le (by norm_num [lT]) lT_le chordT_nonneg

/-- The tangent points `2^{kₘ}` for the `m ≤ 100` with `aₘ < 0`. -/
def ksT : List ℕ :=
  [0, 0, 0, 3, 3, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0,
    0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]

/-- The upper bound `Uₘ ≥ K(m x)` (tangent of `log` at `2^{kₘ}`). -/
def UT (m : ℕ) : ℚ := tanU (ksT.getD m 0) lT' uT' qT' m

theorem K_mul_xT_le (m : ℕ) (h2 : 2 ≤ m) (_hm : m ≤ 100) (_hneg : vT.getD m 0 < 0) :
    K (m * xT) ≤ UT m :=
  K_mul_le_tanU xT_pos (by omega) _ inv_xT_le exp_neg_xT_le le_lT'

/-- **The certificate**: tail `≤ 2.37`, negative terms `≤ 78.40`, against `K(x) ≥ 98.13`. -/
theorem certT : 2 * (1 : ℚ) * uT' ^ 3 * qT' ^ (100 + 1) / (((100 : ℕ) + 1) * (1 - qT')) -
    ∑ m ∈ Finset.Ico 2 (100 + 1), (min (vT.getD m 0 : ℚ) 0) * UT m < ellT := by
  decide +kernel

/-- `aₘ(E)` as a real number. -/
noncomputable abbrev cT (m : ℕ) : ℝ := (ETQ.LFunction m : ℝ)

/-- **`Σ aₘ K(m x) > 0`**, `x = 2π/√10051`. -/
theorem seriesT_pos : 0 < ∑' m : ℕ, cT m * K (m * xT) :=
  seriesK_pos_of_certificate xT_pos (TauTrack.TwistFamily.abs_LFunction_le_sq ETQ) 100
    (by norm_num) vT (fun m hm ↦ by rw [cT, LFunction_ETQ_eq_vT m hm]) rfl ellT K_xT_ge UT
    K_mul_xT_le uT' qT' 1 inv_xT_le exp_neg_xT_le (by norm_num [qT']) le_rfl certT

/-! ### The order of vanishing -/

theorem coeff_formT_real (m : ℕ) : (qExpansion 1 formT).coeff m = (cT m : ℂ) := by
  rw [← coeff_formT m]
  push_cast
  rfl

/-- **`L″(F, 1) = 2x Σ aₘ K(m x)`** when `L(F, 1) = 0`. -/
theorem deriv_deriv_L_formT (hL : ModularForm.L two_pos formT 1 = 0) :
    deriv (deriv (ModularForm.L two_pos formT)) 1 =
      ((2 * xT * ∑' m : ℕ, cT m * K (m * xT) : ℝ) : ℂ) :=
  SecondDeriv.deriv_deriv_L_eq_series formT_fricke (one_mem_strictPeriods_Gamma1_map _)
    coeff_formT_real (TauTrack.TwistFamily.abs_LFunction_le_sq ETQ) hL

/-- **`L″(F, 1) > 0`** when `L(F, 1) = 0`. -/
theorem deriv_deriv_L_formT_pos (hL : ModularForm.L two_pos formT 1 = 0) :
    0 < (deriv (deriv (ModularForm.L two_pos formT)) 1).re := by
  rw [deriv_deriv_L_formT hL, Complex.ofReal_re]
  exact mul_pos (mul_pos two_pos xT_pos) seriesT_pos

/-- **If `L(F, 1) = 0`, then `L(F, s)` vanishes to order exactly two at `s = 1`.** -/
theorem analyticOrderAt_L_formT_eq_two (hL : ModularForm.L two_pos formT 1 = 0) :
    analyticOrderAt (ModularForm.L two_pos formT) 1 = 2 :=
  SecondDeriv.analyticOrderAt_L_eq_two formT_fricke (one_mem_strictPeriods_Gamma1_map _)
    coeff_formT_real (TauTrack.TwistFamily.abs_LFunction_le_sq ETQ) hL seriesT_pos.ne'

end TauTrack.RankTwoTwist
