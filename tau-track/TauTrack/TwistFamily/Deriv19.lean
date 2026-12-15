/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.TwistDeriv
import TauTrack.TwistFamily.LFunction19

/-!
# `L′(M19, 1) ≠ 0`, and weak BSD for `M19` with no hypothesis

`M19 : y² = x³ − 2x² − 36x + 118` has `L(M19, s) = L(f₁₉ ⊗ χ₋₈, s)` (`LFunction19.lean`), with
`f₁₉ ⊗ χ₋₈ = twist19` a cusp form on `Γ₁(1216)`, `1216 = 19 · 8²`, fixed by the normalised Fricke
involution `W₁₂₁₆` (`twistEight_fricke`). So (`TwistDeriv.lean`)

  `L′(M19, 1) = 2x Σ aₘ J(m x)`,  `x = 2π/√1216 = 0.18018…`,  `J(y) = E₁(y)/y`,

and this file certifies `Σ aₘ J(m x) > 0` in exact rational arithmetic:

* `LFunction_M19_eq_v19`: **`aₘ(M19)` for `m ≤ 25`** from point counts over `𝔽_p`, `p ≤ 23`
  (`decide +kernel`, one prime per declaration), the Hecke recursion and multiplicativity;
  `aₘ = 0` for even `m` (additive reduction at `2`).
* `x19_gt`, `x19_lt`, `inv_x19_ge`, `inv_x19_le`, `exp_neg_x19_ge`, `exp_neg_x19_le`: enclosures
  of `x`, `1/x` and `e^{−x}` (Mathlib's `π` and `log 2` bounds, Taylor with remainder).
* `J_x19_ge`: **`J(x) ≥ 7.0175`** (five dyadic chords of `log` on `[1, 32]`; the value is
  `7.2646…`). `J_mul_x19_le`: `J(m x)` at the four `m ≤ 25` with `aₘ < 0` (`m = 3, 5, 17, 21`), by
  tangents of `log` at `4, 2, 1, 1`.
* `cert19`: the tail `m > 25` (`|aₘ| ≤ m²`) is at most `1.73`, the negative terms at most `3.40`,
  against `7.0175`.
* `deriv_L_twist19_ne_zero`: **`L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0`** (numerically `1.7390246…`).
* `analyticOrderAt_L_twist19`: `L(f₁₉ ⊗ χ₋₈, s)` has a simple zero at `s = 1`.
* `weakBSD_M19`: **`FormalConjectures.WeakBSD (M19⁄ℚ).toAffine`**, unconditionally.
-/

open UpperHalfPlane hiding I
open Real WeierstrassCurve TauCeti ModularForm
open TauTrack.HeegnerBridge.Instances TauTrack.BSDLadder.Level19
open TauTrack.BSDLadder.Rank37 (J)
open TauTrack.TwistFamily.DerivSeries

namespace TauTrack.TwistFamily.Deriv19

/-! ### Point counts and the coefficients `aₘ(M19)`, `m ≤ 25` -/

theorem M19_equation_iff (p : ℕ) (x y : ZMod p) :
    (M19.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - 2 * x ^ 2 - 36 * x + 118 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- The affine points of `y² = x³ − 2x² − 36x + 118` over `ℤ/p`. -/
abbrev Pts19 (p : ℕ) : Type :=
  {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 - 2 * q.1 ^ 2 - 36 * q.1 + 118}

/-- `a_p = p − #{(x, y) ∈ 𝔽_p² : y² = x³ − 2x² − 36x + 118}` (also at a bad prime). -/
theorem frobeniusTrace_M19 (p : ℕ) [Fact p.Prime] :
    (M19.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) - Nat.card (Pts19 p) := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      M19_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem card19_three : Nat.card (Pts19 3) = 5 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card19_five : Nat.card (Pts19 5) = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card19_seven : Nat.card (Pts19 7) = 6 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card19_eleven : Nat.card (Pts19 11) = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card19_thirteen : Nat.card (Pts19 13) = 9 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card19_seventeen : Nat.card (Pts19 17) = 20 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card19_nineteen : Nat.card (Pts19 19) = 18 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card19_twentythree : Nat.card (Pts19 23) = 23 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem a19_prime {p : ℕ} [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ M19.Δ) {n : ℕ}
    (hn : Nat.card (Pts19 p) = n) : (M19⁄ℚ).LFunction p = p - n := by
  rw [LFunction_baseChange_prime M19 p hΔ, frobeniusTrace_M19, hn]

theorem a19_one : (M19⁄ℚ).LFunction 1 = 1 := (M19⁄ℚ).isMultiplicative_LFunction.map_one

theorem a19_three : (M19⁄ℚ).LFunction 3 = -2 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [a19_prime (by rw [Δ_M19]; norm_num) card19_three]; norm_num

theorem a19_five : (M19⁄ℚ).LFunction 5 = -3 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [a19_prime (by rw [Δ_M19]; norm_num) card19_five]; norm_num

theorem a19_seven : (M19⁄ℚ).LFunction 7 = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [a19_prime (by rw [Δ_M19]; norm_num) card19_seven]; norm_num

theorem a19_eleven : (M19⁄ℚ).LFunction 11 = 3 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [a19_prime (by rw [Δ_M19]; norm_num) card19_eleven]; norm_num

theorem a19_thirteen : (M19⁄ℚ).LFunction 13 = 4 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [a19_prime (by rw [Δ_M19]; norm_num) card19_thirteen]; norm_num

theorem a19_seventeen : (M19⁄ℚ).LFunction 17 = -3 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [a19_prime (by rw [Δ_M19]; norm_num) card19_seventeen]; norm_num

theorem a19_twentythree : (M19⁄ℚ).LFunction 23 = 0 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  rw [a19_prime (by rw [Δ_M19]; norm_num) card19_twentythree]; norm_num

/-- `a₁₉ = 1` (split multiplicative reduction). -/
theorem a19_nineteen : (M19⁄ℚ).LFunction 19 = 1 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h := LFunction_baseChange_prime_pow_of_dvd M19 19 (by rw [Δ_M19]; norm_num)
    (by rw [Δ_M19]; norm_num) 1
  rw [pow_one, pow_one, frobeniusTrace_M19, card19_nineteen] at h
  rw [h]
  norm_num

theorem a19_sq {p : ℕ} [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ M19.Δ) {n : ℕ}
    (hn : Nat.card (Pts19 p) = n) :
    (M19⁄ℚ).LFunction (p ^ 2) = (p - n) ^ 2 - p := by
  have h := LFunction_baseChange_prime_pow_add_two M19 p hΔ 0
  rw [frobeniusTrace_M19, hn, zero_add, pow_one, pow_zero,
    (M19⁄ℚ).isMultiplicative_LFunction.map_one, a19_prime hΔ hn] at h
  rw [h]
  ring

theorem a19_nine : (M19⁄ℚ).LFunction 9 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [show 9 = 3 ^ 2 by rfl, a19_sq (by rw [Δ_M19]; norm_num) card19_three]; norm_num

theorem a19_twentyfive : (M19⁄ℚ).LFunction 25 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [show 25 = 5 ^ 2 by rfl, a19_sq (by rw [Δ_M19]; norm_num) card19_five]; norm_num

theorem a19_fifteen : (M19⁄ℚ).LFunction 15 = 6 := by
  rw [show 15 = 3 * 5 by rfl,
    (M19⁄ℚ).isMultiplicative_LFunction.map_mul_of_coprime (by norm_num), a19_three, a19_five]
  norm_num

theorem a19_twentyone : (M19⁄ℚ).LFunction 21 = -2 := by
  rw [show 21 = 3 * 7 by rfl,
    (M19⁄ℚ).isMultiplicative_LFunction.map_mul_of_coprime (by norm_num), a19_three, a19_seven]
  norm_num

private theorem c₄_M19' : M19.c₄ = 1792 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

/-- `a_{2^{e+1}}(M19) = 0` (additive reduction at `2`). -/
theorem a19_two_pow (e : ℕ) : (M19⁄ℚ).LFunction (2 ^ (e + 1)) = 0 :=
  LFunction_baseChange_prime_pow_succ_of_additive M19 2 Nat.prime_two
    (by rw [Δ_M19]; norm_num) (by rw [c₄_M19']; norm_num) (by rw [Δ_M19]; norm_num) e

theorem a19_even {m : ℕ} (hm : 2 ∣ m) : (M19⁄ℚ).LFunction m = 0 :=
  LFunction_eq_zero_of_two_dvd a19_two_pow hm

/-- `aₘ(M19)` for `m = 0, …, 25`. -/
def v19 : List ℤ := [0, 1, 0, -2, 0, -3, 0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 0, -3, 0, 1, 0, -2, 0, 0, 0, 4]

theorem LFunction_M19_eq_v19 (m : ℕ) (hm : m ≤ 25) : (M19⁄ℚ).LFunction m = v19.getD m 0 := by
  interval_cases m
  · exact a19_even (by norm_num)
  · exact a19_one
  · exact a19_even (by norm_num)
  · exact a19_three
  · exact a19_even (by norm_num)
  · exact a19_five
  · exact a19_even (by norm_num)
  · exact a19_seven
  · exact a19_even (by norm_num)
  · exact a19_nine
  · exact a19_even (by norm_num)
  · exact a19_eleven
  · exact a19_even (by norm_num)
  · exact a19_thirteen
  · exact a19_even (by norm_num)
  · exact a19_fifteen
  · exact a19_even (by norm_num)
  · exact a19_seventeen
  · exact a19_even (by norm_num)
  · exact a19_nineteen
  · exact a19_even (by norm_num)
  · exact a19_twentyone
  · exact a19_even (by norm_num)
  · exact a19_twentythree
  · exact a19_even (by norm_num)
  · exact a19_twentyfive

/-! ### Enclosures of `x = 2π/√1216`, `1/x`, `e^{−x}` -/

/-- `x = 2π/√1216`, the argument of the series at level `1216 = 19 · 8²`. -/
noncomputable abbrev x19 : ℝ := xN (19 * (-8 : ℤ).natAbs ^ 2)

theorem x19_eq : x19 = 2 * π / Real.sqrt 1216 := by
  rw [x19, xN]
  norm_num

theorem sqrt1216_gt : (3487119 / 100000 : ℝ) < Real.sqrt 1216 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt1216_lt : Real.sqrt 1216 < 348712 / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem x19_pos : 0 < x19 := xN_pos _

theorem x19_gt : (1801826 / 10000000 : ℝ) < x19 := by
  rw [x19_eq, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_gt_d6, sqrt1216_lt]

theorem x19_lt : x19 < 1801828 / 10000000 := by
  rw [x19_eq, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_lt_d6, sqrt1216_gt]

/-- Lower end of `1/x`. -/
def u19 : ℚ := 554991 / 100000
/-- Upper end of `1/x`. -/
def u19' : ℚ := 554993 / 100000
/-- Lower end of `e^{−x}`. -/
def q19 : ℚ := 835116 / 1000000
/-- Upper end of `e^{−x}`. -/
def q19' : ℚ := 835119 / 1000000

theorem inv_x19_ge : (u19 : ℝ) ≤ x19⁻¹ := by
  rw [le_inv_comm₀ (by norm_num [u19]) x19_pos]
  have := x19_lt
  norm_num [u19] at this ⊢
  linarith

theorem inv_x19_le : x19⁻¹ ≤ u19' := by
  rw [inv_le_comm₀ x19_pos (by norm_num [u19'])]
  have := x19_gt
  norm_num [u19'] at this ⊢
  linarith

theorem exp_neg_x19_ge : (q19 : ℝ) ≤ Real.exp (-x19) := by
  have h := Real.exp_bound (x := -(1801828 / 10000000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-(450457 / 2500000 : ℝ)) ≤ Real.exp (-x19) :=
    Real.exp_le_exp.2 (by have := x19_lt; linarith)
  have h4 : ((q19 : ℚ) : ℝ) = 835116 / 1000000 := by norm_num [q19]
  rw [h4]
  linarith

theorem exp_neg_x19_le : Real.exp (-x19) ≤ q19' := by
  have h := Real.exp_bound (x := -(1801826 / 10000000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-x19) ≤ Real.exp (-(900913 / 5000000 : ℝ)) :=
    Real.exp_le_exp.2 (by have := x19_gt; linarith)
  have h4 : ((q19' : ℚ) : ℝ) = 835119 / 1000000 := by norm_num [q19']
  rw [h4]
  linarith

/-! ### Bounds for `J` -/

/-- A lower bound for `log 2`. -/
def l2 : ℚ := 693147 / 1000000

theorem l2_le : (l2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num [l2] at this ⊢
  linarith

/-- The chord lower bound for `J(x)`, in exact arithmetic. -/
def ell19 : ℚ := l2 * ∑ k ∈ Finset.range 5, chordLow u19 u19' q19 q19' k

theorem chordLow19_nonneg : 0 ≤ ∑ k ∈ Finset.range 5, chordLow u19 u19' q19 q19' k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chordLow, u19, u19', q19, q19']
  norm_num

/-- **`J(x) ≥ 7.0175`** (`ell19 = 7.01753…`). -/
theorem J_x19_ge : (ell19 : ℝ) ≤ J x19 :=
  le_J_of_bounds x19_pos (by norm_num [u19]) inv_x19_ge inv_x19_le (by norm_num [q19])
    exp_neg_x19_ge exp_neg_x19_le l2_le chordLow19_nonneg

/-- `A₄ ≥ log 4 − 1 + 1/4` and `A₂ ≥ log 2 − 1 + 1/2`. -/
def A4 : ℚ := 636295 / 1000000
def A2 : ℚ := 193148 / 1000000

theorem A4_ge : Real.log ((4 : ℚ) : ℝ) - 1 + ((4 : ℚ) : ℝ)⁻¹ ≤ A4 := by
  have h4 : Real.log ((4 : ℚ) : ℝ) = 2 * Real.log 2 := by
    rw [show ((4 : ℚ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  rw [h4]
  norm_num [A4] at this ⊢
  linarith

theorem A2_ge : Real.log ((2 : ℚ) : ℝ) - 1 + ((2 : ℚ) : ℝ)⁻¹ ≤ A2 := by
  have := Real.log_two_lt_d9
  norm_num [A2] at this ⊢
  linarith

theorem A1_ge : Real.log ((1 : ℚ) : ℝ) - 1 + ((1 : ℚ) : ℝ)⁻¹ ≤ (0 : ℚ) := by
  norm_num

/-- The upper bounds `Uₘ ≥ J(m x)` at `m = 3, 5, 17, 21` (tangents at `4, 2, 1, 1`). -/
def U19 : List ℚ :=
  [0, 0, 0, q19' ^ 3 * (A4 * u19' / ((3 : ℕ) : ℚ) + u19' ^ 2 / (4 * ((3 : ℕ) : ℚ) ^ 2)), 0,
    q19' ^ 5 * (A2 * u19' / ((5 : ℕ) : ℚ) + u19' ^ 2 / (2 * ((5 : ℕ) : ℚ) ^ 2)), 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0,
    q19' ^ 17 * (0 * u19' / ((17 : ℕ) : ℚ) + u19' ^ 2 / (1 * ((17 : ℕ) : ℚ) ^ 2)), 0, 0, 0,
    q19' ^ 21 * (0 * u19' / ((21 : ℕ) : ℚ) + u19' ^ 2 / (1 * ((21 : ℕ) : ℚ) ^ 2)), 0, 0, 0, 0]

theorem J_mul_x19_le (m : ℕ) (h2 : 2 ≤ m) (hm : m ≤ 25) (hneg : v19.getD m 0 < 0) :
    J (m * x19) ≤ U19.getD m 0 := by
  interval_cases m
  all_goals try exact absurd hneg (by decide)
  · exact J_mul_le_of_bounds x19_pos (by norm_num) inv_x19_le exp_neg_x19_le (by norm_num) A4_ge
  · exact J_mul_le_of_bounds x19_pos (by norm_num) inv_x19_le exp_neg_x19_le (by norm_num) A2_ge
  · exact J_mul_le_of_bounds x19_pos (by norm_num) inv_x19_le exp_neg_x19_le (by norm_num) A1_ge
  · exact J_mul_le_of_bounds x19_pos (by norm_num) inv_x19_le exp_neg_x19_le (by norm_num) A1_ge

/-- **The certificate**: tail `≤ 1.73`, negative terms `≤ 3.40`, against `J(x) ≥ 7.0175`. -/
theorem cert19 : 1 * u19' ^ 2 * q19' ^ (25 + 1) / (1 - q19') -
    ∑ m ∈ Finset.Ico 2 (25 + 1), (min (v19.getD m 0 : ℚ) 0) * U19.getD m 0 < ell19 := by
  simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, v19,
    U19, ell19, chordLow, u19, u19', q19, q19', l2, A4, A2]
  norm_num

/-! ### `L′(M19, 1) ≠ 0` and weak BSD -/

private theorem coprime_nineteen : Nat.Coprime 19 (-8 : ℤ).natAbs := by decide

/-- **`L′(f₁₉ ⊗ χ₋₈, 1) ≠ 0`.** -/
theorem deriv_L_twist19_ne_zero : deriv (ModularForm.L two_pos twist19) 1 ≠ 0 :=
  deriv_L_twistEight_ne_zero_of_certificate data19 qExpansion_twist19_coeff coprime_nineteen
    chi8_neg_19 25 (by norm_num) v19 LFunction_M19_eq_v19 rfl ell19 J_x19_ge U19 J_mul_x19_le
    u19' q19' inv_x19_le exp_neg_x19_le (by norm_num [q19']) cert19

/-- **`L′(f₁₉ ⊗ χ₋₈, 1) = 2x Σ aₘ(M19) J(m x)`**, `x = 2π/√1216`. -/
theorem deriv_L_twist19_eq : deriv (ModularForm.L two_pos twist19) 1 =
    ((2 * x19 * ∑' m : ℕ, ((M19⁄ℚ).LFunction m : ℝ) * J (m * x19) : ℝ) : ℂ) :=
  deriv_L_twistEight_eq data19 qExpansion_twist19_coeff coprime_nineteen chi8_neg_19

/-- **`L(f₁₉ ⊗ χ₋₈, s)` has a simple zero at `s = 1`.** -/
theorem analyticOrderAt_L_twist19 : analyticOrderAt (ModularForm.L two_pos twist19) 1 = 1 :=
  analyticOrderAt_L_twistEight_eq_one data19 L_twist19_one_eq_zero deriv_L_twist19_ne_zero

/-- **Weak BSD for `M19 : y² = x³ − 2x² − 36x + 118`**: `L(M19, s)` has an entire continuation
whose order at `s = 1` is `1 = rank M19(ℚ)`. No hypothesis. -/
theorem weakBSD_M19 : TauTrack.BSDBridge.FormalConjectures.WeakBSD (M19⁄ℚ).toAffine :=
  weakBSD_M19_of_deriv_ne_zero deriv_L_twist19_ne_zero

end TauTrack.TwistFamily.Deriv19
