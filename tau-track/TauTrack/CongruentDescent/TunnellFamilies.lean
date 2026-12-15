/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.TernaryCount
import TauTrack.CentralValue32.TunnellAllN

/-!
# Tunnell's coefficient for `n = p ≡ 3` and `n = 2p`, `p ≡ 5 (mod 8)`

For odd `n`, `2 c = 2 #{x² + 2m y² + 32 z² = n} - #{x² + 2m y² + 8 z² = n}`
(`two_mul_coeff_tunnellSeries`; `m = 1` gives `c(n)`, `m = 2` gives `c(2n)`). When every solution
has `x, y ≠ 0` (a congruence condition modulo `8`), the sign changes count each ternary set as
`4 r₀ + 8 r₁` with `r₀ = #{x, y > 0 : x² + 2m y² = n}` (`ncard_ternary_eq`), so

  `c ≡ 2 r₀ (mod 4)`   (`coeff_tunnellSeries_mod_four`).

For a prime `n = p` the representation `p = a² + 2m b²` is unique and exists in the two classes
below, so `r₀ = 1` and `c ≡ 2 (mod 4)`:

* **`tunnellCoeff_mod_four_of_prime_three_mod_eight`**: `c(p) ≡ 2 (mod 4)` for `p ≡ 3 (mod 8)`;
* **`tunnellCoeff_two_mul_mod_four_of_prime_five_mod_eight`**: `c(2p) ≡ 2 (mod 4)` for
  `p ≡ 5 (mod 8)`.

This is the classical parity argument for Tunnell's coefficients (Koblitz, *Introduction to Elliptic
Curves and Modular Forms*, IV.4, recalled).
-/

open PowerSeries
open TauTrack.Siegel.Tunnell TauTrack.CentralValue32

namespace TauTrack.CongruentDescent

/-- Reduction modulo `8`: if `c ≡ 0`, neither `k y² ≡ n` nor `x² ≡ n` is soluble, every solution
of `x² + k y² + c z² = n` has `x, y ≠ 0`. -/
theorem ternary_ne_zero_of_mod_eight {k c n : ℤ} (hc : (c : ZMod 8) = 0)
    (h₀ : ∀ y : ZMod 8, (k : ZMod 8) * y ^ 2 ≠ n) (h₁ : ∀ x : ZMod 8, x ^ 2 ≠ n) :
    ∀ x y z : ℤ, x ^ 2 + k * y ^ 2 + c * z ^ 2 = n → x ≠ 0 ∧ y ≠ 0 := by
  intro x y z h
  have h' := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h'
  rw [hc, zero_mul, add_zero] at h'
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact h₀ y (by simpa using h')
  · rintro rfl
    exact h₁ x (by simpa using h')

/-- **Tunnell's coefficient modulo 4**: if all solutions of `x² + 2m y² + c z² = n`, `c = 8, 32`,
have `x, y ≠ 0`, then `coeff_n ≡ 2 r₀ (mod 4)`, `r₀ = #{x, y > 0 : x² + 2m y² = n}`. -/
theorem coeff_tunnellSeries_mod_four (m : ℕ) [NeZero m] {n : ℕ} (hn : Odd n)
    (h₈ : ∀ x y z : ℤ, x ^ 2 + 2 * m * y ^ 2 + 8 * z ^ 2 = n → x ≠ 0 ∧ y ≠ 0)
    (h₃₂ : ∀ x y z : ℤ, x ^ 2 + 2 * m * y ^ 2 + 32 * z ^ 2 = n → x ≠ 0 ∧ y ≠ 0) :
    coeff n (tunnellSeries m) % 4 =
      2 * ({w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 2 * m * w.2 ^ 2 = n}.ncard : ℤ) % 4 := by
  have hm : (0 : ℤ) < 2 * m := by have := NeZero.ne m; positivity
  have h := two_mul_coeff_tunnellSeries m hn
  rw [finsum_mem_one_int (finite_ternary hm (by norm_num)),
    finsum_mem_one_int (finite_ternary hm (by norm_num)),
    ncard_ternary_eq hm (by norm_num) h₈, ncard_ternary_eq hm (by norm_num) h₃₂] at h
  push_cast at h
  omega

/-- `(p : ZMod 8)` from `p % 8`. -/
theorem natCast_zmod_eight {p r : ℕ} (h : p % 8 = r) : (p : ZMod 8) = r := by
  rw [← ZMod.natCast_mod, h]

/-- **F1, analytic side**: `c(p) ≡ 2 (mod 4)` for a prime `p ≡ 3 (mod 8)`. -/
theorem tunnellCoeff_mod_four_of_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    tunnellCoeff p % 4 = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp8 : ((p : ℤ) : ZMod 8) = 3 := by rw [Int.cast_natCast, natCast_zmod_eight h8]; rfl
  have hne : ∀ c : ℤ, (c : ZMod 8) = 0 →
      ∀ x y z : ℤ, x ^ 2 + 2 * ((1 : ℕ) : ℤ) * y ^ 2 + c * z ^ 2 = p → x ≠ 0 ∧ y ≠ 0 :=
    fun c hc ↦ ternary_ne_zero_of_mod_eight hc (by rw [hp8]; push_cast; decide)
      (by rw [hp8]; decide)
  have hc := coeff_tunnellSeries_mod_four 1 hodd (hne 8 (by decide)) (hne 32 (by decide))
  have h1 : {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 2 * ((1 : ℕ) : ℤ) * w.2 ^ 2 = p}.ncard = 1 := by
    have := ncard_sq_add_mul_sq_eq_one hp (k := 2) le_rfl
      (exists_sq_add_two_sq (by omega) ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (by omega)))
    simpa using this
  rw [h1] at hc
  rw [tunnellCoeff, ite_eq_left (Nat.odd_iff.mp hodd)]
  omega

/-- **F1**: `c(p) ≠ 0` for a prime `p ≡ 3 (mod 8)`. -/
theorem tunnellCoeff_ne_zero_of_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    tunnellCoeff p ≠ 0 := fun h ↦ by
  have := tunnellCoeff_mod_four_of_prime_three_mod_eight hp h8
  rw [h] at this
  norm_num at this

/-- **F2, analytic side**: `c(2p) ≡ 2 (mod 4)` for a prime `p ≡ 5 (mod 8)`. -/
theorem tunnellCoeff_two_mul_mod_four_of_prime_five_mod_eight {p : ℕ} (hp : p.Prime)
    (h8 : p % 8 = 5) : tunnellCoeff (2 * p) % 4 = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp8 : ((p : ℤ) : ZMod 8) = 5 := by rw [Int.cast_natCast, natCast_zmod_eight h8]; rfl
  have hne : ∀ c : ℤ, (c : ZMod 8) = 0 →
      ∀ x y z : ℤ, x ^ 2 + 2 * ((2 : ℕ) : ℤ) * y ^ 2 + c * z ^ 2 = p → x ≠ 0 ∧ y ≠ 0 :=
    fun c hc ↦ ternary_ne_zero_of_mod_eight hc (by rw [hp8]; push_cast; decide)
      (by rw [hp8]; decide)
  have hc := coeff_tunnellSeries_mod_four 2 hodd (hne 8 (by decide)) (hne 32 (by decide))
  have h1 : {w : ℤ × ℤ | 0 < w.1 ∧ 0 < w.2 ∧ w.1 ^ 2 + 2 * ((2 : ℕ) : ℤ) * w.2 ^ 2 = p}.ncard = 1 := by
    have := ncard_sq_add_mul_sq_eq_one hp (k := 4) (by norm_num)
      (exists_sq_add_four_sq (by omega))
    norm_num at this ⊢
    exact this
  rw [h1] at hc
  rw [tunnellCoeff, ite_eq_right (by omega), Nat.mul_div_cancel_left p two_pos]
  omega

/-- **F2**: `c(2p) ≠ 0` for a prime `p ≡ 5 (mod 8)`. -/
theorem tunnellCoeff_two_mul_ne_zero_of_prime_five_mod_eight {p : ℕ} (hp : p.Prime)
    (h8 : p % 8 = 5) : tunnellCoeff (2 * p) ≠ 0 := fun h ↦ by
  have := tunnellCoeff_two_mul_mod_four_of_prime_five_mod_eight hp h8
  rw [h] at this
  norm_num at this

end TauTrack.CongruentDescent
