/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.TwistDeriv
import TauTrack.TwistFamily.Minimal17

/-!
# `L′(M17, 1) ≠ 0`, and weak BSD for `M17` with no hypothesis

`M17 : y² = x³ − 44x + 7120` has `L(M17, s) = L(f₁₇ ⊗ χ₋₈, s)` (`Minimal17.lean`, where the
minimality of `M17` at `2` gives `a_{2^{e+1}} = 0`), with `f₁₇ ⊗ χ₋₈ = twist17` a cusp form on
`Γ₁(1088)`, `1088 = 17 · 8²`, fixed by the normalised Fricke involution `W₁₀₈₈`
(`twistEight_fricke`). So (`TwistDeriv.lean`)

  `L′(M17, 1) = 2x Σ aₘ J(m x)`,  `x = 2π/√1088 = 0.19048…`,  `J(y) = E₁(y)/y`,

and this file certifies `Σ aₘ J(m x) > 0` in exact rational arithmetic:

* `LFunction_M17_eq_v17`: **`aₘ(M17)` for `m ≤ 25`** from point counts over `𝔽_p`, `p ≤ 23`
  (`decide +kernel`, one prime per declaration), the Hecke recursion and multiplicativity;
  `aₘ = 0` for even `m`.
* `x17_gt`, `x17_lt`, `inv_x17_ge`, `inv_x17_le`, `exp_neg_x17_ge`, `exp_neg_x17_le`: enclosures
  of `x`, `1/x` and `e^{−x}`.
* `J_x17_ge`: **`J(x) ≥ 6.4138`** (five dyadic chords of `log` on `[1, 32]`; the value is
  `6.6290…`). `J_mul_x17_le`: `J(m x)` at the five `m ≤ 25` with `aₘ < 0` (`m = 7, 9, 19, 23, 25`),
  by tangents of `log` at `2, 2, 1, 1, 1`.
* `cert17`: the tail `m > 25` (`|aₘ| ≤ m²`) is at most `1.13`, the negative terms at most `0.62`,
  against `6.4138`.
* `deriv_L_twist17_ne_zero`: **`L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0`** (numerically `2.5250261…`).
* `analyticOrderAt_L_twist17`: `L(f₁₇ ⊗ χ₋₈, s)` has a simple zero at `s = 1`.
* `weakBSD_M17`: **`FormalConjectures.WeakBSD (M17⁄ℚ).toAffine`**, unconditionally.
-/

open UpperHalfPlane hiding I
open Real WeierstrassCurve TauCeti ModularForm
open TauTrack.HeegnerBridge.Instances TauTrack.BSDLadder.Level17
open TauTrack.BSDLadder.Rank37 (J)
open TauTrack.TwistFamily.DerivSeries

namespace TauTrack.TwistFamily.Deriv17

/-! ### Point counts and the coefficients `aₘ(M17)`, `m ≤ 25` -/

theorem M17_equation_iff (p : ℕ) (x y : ZMod p) :
    (M17.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 - 44 * x + 7120 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- The affine points of `y² = x³ − 44x + 7120` over `ℤ/p`. -/
abbrev Pts17 (p : ℕ) : Type :=
  {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 - 44 * q.1 + 7120}

/-- `a_p = p − #{(x, y) ∈ 𝔽_p² : y² = x³ − 44x + 7120}` (also at a bad prime). -/
theorem frobeniusTrace_M17 (p : ℕ) [Fact p.Prime] :
    (M17.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) - Nat.card (Pts17 p) := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      M17_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

theorem card17_three : Nat.card (Pts17 3) = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card17_five : Nat.card (Pts17 5) = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card17_seven : Nat.card (Pts17 7) = 11 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card17_eleven : Nat.card (Pts17 11) = 11 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card17_thirteen : Nat.card (Pts17 13) = 11 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card17_seventeen : Nat.card (Pts17 17) = 16 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card17_nineteen : Nat.card (Pts17 19) = 23 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem card17_twentythree : Nat.card (Pts17 23) = 27 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem a17_prime {p : ℕ} [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ M17.Δ) {n : ℕ}
    (hn : Nat.card (Pts17 p) = n) : (M17⁄ℚ).LFunction p = p - n := by
  rw [LFunction_baseChange_prime M17 p hΔ, frobeniusTrace_M17, hn]

theorem a17_one : (M17⁄ℚ).LFunction 1 = 1 := (M17⁄ℚ).isMultiplicative_LFunction.map_one

theorem a17_three : (M17⁄ℚ).LFunction 3 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [a17_prime (by rw [Δ_M17]; norm_num) card17_three]; norm_num

theorem a17_five : (M17⁄ℚ).LFunction 5 = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [a17_prime (by rw [Δ_M17]; norm_num) card17_five]; norm_num

theorem a17_seven : (M17⁄ℚ).LFunction 7 = -4 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [a17_prime (by rw [Δ_M17]; norm_num) card17_seven]; norm_num

theorem a17_eleven : (M17⁄ℚ).LFunction 11 = 0 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [a17_prime (by rw [Δ_M17]; norm_num) card17_eleven]; norm_num

theorem a17_thirteen : (M17⁄ℚ).LFunction 13 = 2 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [a17_prime (by rw [Δ_M17]; norm_num) card17_thirteen]; norm_num

theorem a17_nineteen : (M17⁄ℚ).LFunction 19 = -4 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [a17_prime (by rw [Δ_M17]; norm_num) card17_nineteen]; norm_num

theorem a17_twentythree : (M17⁄ℚ).LFunction 23 = -4 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  rw [a17_prime (by rw [Δ_M17]; norm_num) card17_twentythree]; norm_num

/-- `a₁₇ = 1` (split multiplicative reduction). -/
theorem a17_seventeen : (M17⁄ℚ).LFunction 17 = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h := LFunction_baseChange_prime_pow_of_dvd M17 17 (by rw [Δ_M17]; norm_num)
    (by rw [Δ_M17]; norm_num) 1
  rw [pow_one, pow_one, frobeniusTrace_M17, card17_seventeen] at h
  rw [h]
  norm_num

theorem a17_sq {p : ℕ} [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ M17.Δ) {n : ℕ}
    (hn : Nat.card (Pts17 p) = n) :
    (M17⁄ℚ).LFunction (p ^ 2) = (p - n) ^ 2 - p := by
  have h := LFunction_baseChange_prime_pow_add_two M17 p hΔ 0
  rw [frobeniusTrace_M17, hn, zero_add, pow_one, pow_zero,
    (M17⁄ℚ).isMultiplicative_LFunction.map_one, a17_prime hΔ hn] at h
  rw [h]
  ring

theorem a17_nine : (M17⁄ℚ).LFunction 9 = -3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [show 9 = 3 ^ 2 by rfl, a17_sq (by rw [Δ_M17]; norm_num) card17_three]; norm_num

theorem a17_twentyfive : (M17⁄ℚ).LFunction 25 = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [show 25 = 5 ^ 2 by rfl, a17_sq (by rw [Δ_M17]; norm_num) card17_five]; norm_num

theorem a17_fifteen : (M17⁄ℚ).LFunction 15 = 0 := by
  rw [show 15 = 3 * 5 by rfl,
    (M17⁄ℚ).isMultiplicative_LFunction.map_mul_of_coprime (by norm_num), a17_three, a17_five]
  norm_num

theorem a17_twentyone : (M17⁄ℚ).LFunction 21 = 0 := by
  rw [show 21 = 3 * 7 by rfl,
    (M17⁄ℚ).isMultiplicative_LFunction.map_mul_of_coprime (by norm_num), a17_three, a17_seven]
  norm_num

theorem a17_even {m : ℕ} (hm : 2 ∣ m) : (M17⁄ℚ).LFunction m = 0 :=
  LFunction_eq_zero_of_two_dvd LFunction_M17_two_pow hm

/-- `aₘ(M17)` for `m = 0, …, 25`. -/
def v17 : List ℤ := [0, 1, 0, 0, 0, 2, 0, -4, 0, -3, 0, 0, 0, 2, 0, 0, 0, 1, 0, -4, 0, 0, 0, -4, 0, -1]

theorem LFunction_M17_eq_v17 (m : ℕ) (hm : m ≤ 25) : (M17⁄ℚ).LFunction m = v17.getD m 0 := by
  interval_cases m
  · exact a17_even (by norm_num)
  · exact a17_one
  · exact a17_even (by norm_num)
  · exact a17_three
  · exact a17_even (by norm_num)
  · exact a17_five
  · exact a17_even (by norm_num)
  · exact a17_seven
  · exact a17_even (by norm_num)
  · exact a17_nine
  · exact a17_even (by norm_num)
  · exact a17_eleven
  · exact a17_even (by norm_num)
  · exact a17_thirteen
  · exact a17_even (by norm_num)
  · exact a17_fifteen
  · exact a17_even (by norm_num)
  · exact a17_seventeen
  · exact a17_even (by norm_num)
  · exact a17_nineteen
  · exact a17_even (by norm_num)
  · exact a17_twentyone
  · exact a17_even (by norm_num)
  · exact a17_twentythree
  · exact a17_even (by norm_num)
  · exact a17_twentyfive

/-! ### Enclosures of `x = 2π/√1088`, `1/x`, `e^{−x}` -/

/-- `x = 2π/√1088`, the argument of the series at level `1088 = 17 · 8²`. -/
noncomputable abbrev x17 : ℝ := xN (17 * (-8 : ℤ).natAbs ^ 2)

theorem x17_eq : x17 = 2 * π / Real.sqrt 1088 := by
  rw [x17, xN]
  norm_num

theorem sqrt1088_gt : (3298484 / 100000 : ℝ) < Real.sqrt 1088 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt1088_lt : Real.sqrt 1088 < 3298485 / 100000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem x17_pos : 0 < x17 := xN_pos _

theorem x17_gt : (1904869 / 10000000 : ℝ) < x17 := by
  rw [x17_eq, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_gt_d6, sqrt1088_lt]

theorem x17_lt : x17 < 1904871 / 10000000 := by
  rw [x17_eq, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_lt_d6, sqrt1088_gt]

/-- Lower end of `1/x`. -/
def u17 : ℚ := 524969 / 100000
/-- Upper end of `1/x`. -/
def u17' : ℚ := 524971 / 100000
/-- Lower end of `e^{−x}`. -/
def q17 : ℚ := 826555 / 1000000
/-- Upper end of `e^{−x}`. -/
def q17' : ℚ := 826558 / 1000000

theorem inv_x17_ge : (u17 : ℝ) ≤ x17⁻¹ := by
  rw [le_inv_comm₀ (by norm_num [u17]) x17_pos]
  have := x17_lt
  norm_num [u17] at this ⊢
  linarith

theorem inv_x17_le : x17⁻¹ ≤ u17' := by
  rw [inv_le_comm₀ x17_pos (by norm_num [u17'])]
  have := x17_gt
  norm_num [u17'] at this ⊢
  linarith

theorem exp_neg_x17_ge : (q17 : ℝ) ≤ Real.exp (-x17) := by
  have h := Real.exp_bound (x := -(1904871 / 10000000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-(1904871 / 10000000 : ℝ)) ≤ Real.exp (-x17) :=
    Real.exp_le_exp.2 (by have := x17_lt; linarith)
  have h4 : ((q17 : ℚ) : ℝ) = 826555 / 1000000 := by norm_num [q17]
  rw [h4]
  linarith

theorem exp_neg_x17_le : Real.exp (-x17) ≤ q17' := by
  have h := Real.exp_bound (x := -(1904869 / 10000000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-x17) ≤ Real.exp (-(1904869 / 10000000 : ℝ)) :=
    Real.exp_le_exp.2 (by have := x17_gt; linarith)
  have h4 : ((q17' : ℚ) : ℝ) = 826558 / 1000000 := by norm_num [q17']
  rw [h4]
  linarith

/-! ### Bounds for `J` -/

/-- A lower bound for `log 2`. -/
def l2 : ℚ := 693147 / 1000000

theorem l2_le : (l2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num [l2] at this ⊢
  linarith

/-- `A₂ ≥ log 2 − 1 + 1/2`. -/
def A2 : ℚ := 193148 / 1000000

theorem A2_ge : Real.log ((2 : ℚ) : ℝ) - 1 + ((2 : ℚ) : ℝ)⁻¹ ≤ A2 := by
  have := Real.log_two_lt_d9
  norm_num [A2] at this ⊢
  linarith

theorem A1_ge : Real.log ((1 : ℚ) : ℝ) - 1 + ((1 : ℚ) : ℝ)⁻¹ ≤ (0 : ℚ) := by
  norm_num

/-- The chord lower bound for `J(x)`, in exact arithmetic. -/
def ell17 : ℚ := l2 * ∑ k ∈ Finset.range 5, chordLow u17 u17' q17 q17' k

theorem chordLow17_nonneg : 0 ≤ ∑ k ∈ Finset.range 5, chordLow u17 u17' q17 q17' k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, chordLow, u17, u17', q17, q17']
  norm_num

/-- **`J(x) ≥ 6.4138`** (`ell17 = 6.41381…`). -/
theorem J_x17_ge : (ell17 : ℝ) ≤ J x17 :=
  le_J_of_bounds x17_pos (by norm_num [u17]) inv_x17_ge inv_x17_le (by norm_num [q17])
    exp_neg_x17_ge exp_neg_x17_le l2_le chordLow17_nonneg

/-- The upper bounds `Uₘ ≥ J(m x)` at `m = 7, 9, 19, 23, 25` (tangents at `2, 2, 1, 1, 1`). -/
def U17 : List ℚ :=
  [0, 0, 0, 0, 0, 0, 0,
    q17' ^ 7 * (A2 * u17' / ((7 : ℕ) : ℚ) + u17' ^ 2 / (2 * ((7 : ℕ) : ℚ) ^ 2)), 0,
    q17' ^ 9 * (A2 * u17' / ((9 : ℕ) : ℚ) + u17' ^ 2 / (2 * ((9 : ℕ) : ℚ) ^ 2)),
    0, 0, 0, 0, 0, 0, 0, 0, 0,
    q17' ^ 19 * (0 * u17' / ((19 : ℕ) : ℚ) + u17' ^ 2 / (1 * ((19 : ℕ) : ℚ) ^ 2)), 0, 0, 0,
    q17' ^ 23 * (0 * u17' / ((23 : ℕ) : ℚ) + u17' ^ 2 / (1 * ((23 : ℕ) : ℚ) ^ 2)), 0,
    q17' ^ 25 * (0 * u17' / ((25 : ℕ) : ℚ) + u17' ^ 2 / (1 * ((25 : ℕ) : ℚ) ^ 2))]

theorem J_mul_x17_le (m : ℕ) (h2 : 2 ≤ m) (hm : m ≤ 25) (hneg : v17.getD m 0 < 0) :
    J (m * x17) ≤ U17.getD m 0 := by
  interval_cases m
  all_goals try exact absurd hneg (by decide)
  · exact J_mul_le_of_bounds x17_pos (by norm_num) inv_x17_le exp_neg_x17_le (by norm_num)
      A2_ge
  · exact J_mul_le_of_bounds x17_pos (by norm_num) inv_x17_le exp_neg_x17_le (by norm_num)
      A2_ge
  · exact J_mul_le_of_bounds x17_pos (by norm_num) inv_x17_le exp_neg_x17_le (by norm_num)
      A1_ge
  · exact J_mul_le_of_bounds x17_pos (by norm_num) inv_x17_le exp_neg_x17_le (by norm_num)
      A1_ge
  · exact J_mul_le_of_bounds x17_pos (by norm_num) inv_x17_le exp_neg_x17_le (by norm_num)
      A1_ge

/-- **The certificate**: tail `≤ 1.13`, negative terms `≤ 0.62`, against `J(x) ≥ 6.4138`. -/
theorem cert17 : 1 * u17' ^ 2 * q17' ^ (25 + 1) / (1 - q17') -
    ∑ m ∈ Finset.Ico 2 (25 + 1), (min (v17.getD m 0 : ℚ) 0) * U17.getD m 0 < ell17 := by
  simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, v17,
    U17, ell17, chordLow, u17, u17', q17, q17', l2, A2]
  norm_num

/-! ### `L′(M17, 1) ≠ 0` and weak BSD -/

private theorem coprime_seventeen : Nat.Coprime 17 (-8 : ℤ).natAbs := by decide

/-- **`L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0`.** -/
theorem deriv_L_twist17_ne_zero : deriv (ModularForm.L two_pos twist17) 1 ≠ 0 :=
  deriv_L_twistEight_ne_zero_of_certificate data17 qExpansion_twist17_coeff' coprime_seventeen
    chi8_neg_17 25 (by norm_num) v17 LFunction_M17_eq_v17 rfl ell17 J_x17_ge U17 J_mul_x17_le
    u17' q17' inv_x17_le exp_neg_x17_le (by norm_num [q17']) cert17

/-- **`L′(f₁₇ ⊗ χ₋₈, 1) = 2x Σ aₘ(M17) J(m x)`**, `x = 2π/√1088`. -/
theorem deriv_L_twist17_eq : deriv (ModularForm.L two_pos twist17) 1 =
    ((2 * x17 * ∑' m : ℕ, ((M17⁄ℚ).LFunction m : ℝ) * J (m * x17) : ℝ) : ℂ) :=
  deriv_L_twistEight_eq data17 qExpansion_twist17_coeff' coprime_seventeen chi8_neg_17

/-- **`L(f₁₇ ⊗ χ₋₈, s)` has a simple zero at `s = 1`.** -/
theorem analyticOrderAt_L_twist17 : analyticOrderAt (ModularForm.L two_pos twist17) 1 = 1 :=
  analyticOrderAt_L_twistEight_eq_one data17
    (L_twistEight_one_eq_zero data17 coprime_seventeen chi8_neg_17) deriv_L_twist17_ne_zero

/-- **Weak BSD for `M17 : y² = x³ − 44x + 7120`**: `L(M17, s)` has an entire continuation whose
order at `s = 1` is `1 = rank M17(ℚ)`. No hypothesis. -/
theorem weakBSD_M17 : TauTrack.BSDBridge.FormalConjectures.WeakBSD (M17⁄ℚ).toAffine :=
  weakBSD_M17_of_deriv_ne_zero deriv_L_twist17_ne_zero

end TauTrack.TwistFamily.Deriv17
