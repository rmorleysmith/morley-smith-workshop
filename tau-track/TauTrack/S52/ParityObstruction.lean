import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# The parity obstruction for the 2-descent of 11a3

Let `β` be a root of `X³ − 2X² + 2` and `η = 1 − β`, a unit of norm 1. For `s = U + Vβ + Wβ²`,

`(1 − β)·s² = iii − ii·β − i·β²`, with

* `i   = V² + 2UV + 2UW + 4VW + 2W²`,
* `ii  = U² − 2UV − 4VW − 2W²`,
* `iii = U² + 2V² + 4W² + 4UW + 4VW`.

So "`x − β/2 = η·s²` for a rational `x`" says `i = 0` and `ii = 1/2`, and "`1 = η·s²`" says
`i = 0`, `ii = 0`, `iii = 1`. Neither system has a rational solution:

* `no_rat_point`: `i = 0`, `ii = 2` has no rational solution (after scaling `s` by 2);
* `no_rat_one`: `i = 0`, `ii = 0`, `iii = 1` has no rational solution.

Both are infinite descents at 2: in integers `(a, b, c, d)` with a common denominator `d`, the
equations modulo 4 force `a`, `b`, `c`, `d` all even. No completion of `ℚ` is used; the local
image at 2 of the construction sheet CS-R1 is replaced by these two lemmas.

S52 step 1 (`docs/S52-PROGRESS.md`).
-/

namespace TauTrack.S52

/-- Modulo 4, the equations of a point force every coordinate to be even. -/
private theorem even_of_point_mod_four : ∀ a b c d : ZMod 4,
    b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 →
    a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 2 * d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

/-- Modulo 4, the equations of the trivial class force every coordinate to be even. -/
private theorem even_of_one_mod_four : ∀ a b c d : ZMod 4,
    b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 →
    a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 0 →
    a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 + 4 * a * c + 4 * b * c = d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

/-- `2a ≡ 0 (mod 4)` means `a` is even. -/
private theorem exists_eq_two_mul {a : ℤ} (h : (2 : ZMod 4) * (a : ZMod 4) = 0) :
    ∃ a' : ℤ, a = 2 * a' := by
  have h4 : ((2 * a : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) 4).mp h4
  exact ⟨k, by omega⟩

/-- **The descent for a point.** In integers, `i = 0` and `ii = 2d²` force `d = 0`. -/
theorem int_point_descent : ∀ (n : ℕ) (a b c d : ℤ), d.natAbs = n →
    b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 →
    a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 2 * d ^ 2 → d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn h1 h2
    by_contra hd
    have e1 := congrArg (Int.cast : ℤ → ZMod 4) h1
    have e2 := congrArg (Int.cast : ℤ → ZMod 4) h2
    push_cast at e1 e2
    obtain ⟨ha, hb, hc, hd'⟩ := even_of_point_mod_four _ _ _ _ e1 e2
    obtain ⟨a', rfl⟩ := exists_eq_two_mul ha
    obtain ⟨b', rfl⟩ := exists_eq_two_mul hb
    obtain ⟨c', rfl⟩ := exists_eq_two_mul hc
    obtain ⟨d', rfl⟩ := exists_eq_two_mul hd'
    have hd0 : d' ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
    have hlt : d'.natAbs < n := by
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [← hn, Int.natAbs_mul, h2]
      have := Int.natAbs_pos.mpr hd0
      omega
    refine hd0 (ih _ hlt a' b' c' d' rfl ?_ ?_)
    · linarith
    · linarith

/-- **The descent for the trivial class.** In integers, `i = 0`, `ii = 0` and `iii = d²` force
`d = 0`. -/
theorem int_one_descent : ∀ (n : ℕ) (a b c d : ℤ), d.natAbs = n →
    b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 →
    a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 0 →
    a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 + 4 * a * c + 4 * b * c = d ^ 2 → d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn h1 h2 h3
    by_contra hd
    have e1 := congrArg (Int.cast : ℤ → ZMod 4) h1
    have e2 := congrArg (Int.cast : ℤ → ZMod 4) h2
    have e3 := congrArg (Int.cast : ℤ → ZMod 4) h3
    push_cast at e1 e2 e3
    obtain ⟨ha, hb, hc, hd'⟩ := even_of_one_mod_four _ _ _ _ e1 e2 e3
    obtain ⟨a', rfl⟩ := exists_eq_two_mul ha
    obtain ⟨b', rfl⟩ := exists_eq_two_mul hb
    obtain ⟨c', rfl⟩ := exists_eq_two_mul hc
    obtain ⟨d', rfl⟩ := exists_eq_two_mul hd'
    have hd0 : d' ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
    have hlt : d'.natAbs < n := by
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [← hn, Int.natAbs_mul, h2]
      have := Int.natAbs_pos.mpr hd0
      omega
    refine hd0 (ih _ hlt a' b' c' d' rfl ?_ ?_ ?_)
    · linarith
    · linarith
    · linarith

/-- Three rationals over a common non-zero integer denominator. -/
theorem exists_common_denominator (U V W : ℚ) : ∃ a b c d : ℤ, d ≠ 0 ∧
    (a : ℚ) = U * d ∧ (b : ℚ) = V * d ∧ (c : ℚ) = W * d := by
  refine ⟨U.num * V.den * W.den, V.num * U.den * W.den, W.num * U.den * V.den,
    U.den * V.den * W.den, ?_, ?_, ?_, ?_⟩
  · have hU := U.den_pos
    have hV := V.den_pos
    have hW := W.den_pos
    positivity
  · push_cast
    linear_combination -(V.den : ℚ) * W.den * Rat.mul_den_eq_num U
  · push_cast
    linear_combination -(U.den : ℚ) * W.den * Rat.mul_den_eq_num V
  · push_cast
    linear_combination -(U.den : ℚ) * V.den * Rat.mul_den_eq_num W

/-- **No rational point has class `η`**: the system `i = 0`, `ii = 2` has no rational solution. -/
theorem no_rat_point (U V W : ℚ)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2 = 0)
    (h2 : U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2 = 2) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := exists_common_denominator U V W
  refine hd (int_point_descent _ a b c d rfl ?_ ?_)
  · have : ((b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h1
    exact_mod_cast this
  · have : ((a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 : ℤ) : ℚ) = ((2 * d ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h2
    exact_mod_cast this

/-- **`η` is not a square**: the system `i = 0`, `ii = 0`, `iii = 1` has no rational solution. -/
theorem no_rat_one (U V W : ℚ)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2 = 0)
    (h2 : U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2 = 0)
    (h3 : U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W = 1) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := exists_common_denominator U V W
  refine hd (int_one_descent _ a b c d rfl ?_ ?_ ?_)
  · have : ((b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h1
    exact_mod_cast this
  · have : ((a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h2
    exact_mod_cast this
  · have : ((a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 + 4 * a * c + 4 * b * c : ℤ) : ℚ) = ((d ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h3
    exact_mod_cast this

end TauTrack.S52
