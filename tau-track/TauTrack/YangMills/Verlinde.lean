import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Verlinde numbers of `SU(2)` at level `k` (S77, 7 Dec 2026)

A toy model, the quantum counterpart of `Partition`. The Verlinde formula (Verlinde 1988;
proofs by Tsuchiya–Ueno–Yamada, Faltings, Beauville–Laszlo, and for `SU(2)` by Thaddeus
[memory]) gives the dimension of the space of conformal blocks of `SU(2)` at level `k` on a
surface of genus `g`, equivalently of the space of level-`k` theta functions on the moduli space:
`V_g(k) = ((k+2)/2)^{g−1} ∑_{j=1}^{k+1} sin(πj/(k+2))^{2−2g}` (`verlinde`; the sum is over
`j + 1` for `j < k + 1`).

* `verlinde_succ`: for `g = m + 1`, `V_g(k) = ((k+2)/2)^m ∑_j (sin²(πj/(k+2)))^{−m}`.
* `verlinde_one`: **`V_1(k) = k + 1`**, the number of integrable representations at level `k`.
* `verlinde_level_one`: **`V_g(1) = 2^g`**, for every `g`.
* `verlinde_level_two`: **`V_{m+1}(2) = 2^{2m+1} + 2^m`**, and `V_0(2) = 1`.
* `verlinde_level_four`: **`V_{m+1}(4) = 2·12^m + 2·4^m + 3^m`**, and `V_0(4) = 1`.

So `V_g(k)` is a natural number for `k ∈ {1, 2, 4}` and every `g`, and for `g = 1` and every
`k`. These levels are the ones where `sin(π/(k+2))` is in Mathlib's table (`π/3`, `π/4`,
`π/6`).

Reading (stated, not formalised): as `k → ∞` only `j` and `k + 2 − j` small contribute, with
`sin(πj/(k+2)) ~ πj/(k+2)`, and for `g ≥ 2`
`V_g(k) ~ 2 ((k+2)/2)^{g−1} ((k+2)/π)^{2g−2} ζ(2g − 2) = (k+2)^{3g−3} · 2ζ(2g−2)/(2π²)^{g−1}`.
The growth `k^{3g−3} = k^{dim M_g / 2}` and the coefficient `2ζ(2g−2)/(2π²)^{g−1}`, Witten's
symplectic volume of the moduli space `M_g` of flat `SU(2)` connections [memory], are the
semiclassical limit of the quantum count; the same `ζ(2g − 2)` is the weak-coupling limit of the
Yang–Mills partition function `Z_g(t)` (`Partition.tendsto_partitionFn_zeta`).
-/

open Real
open scoped Real

namespace TauTrack.YangMills

/-- `sin²(π(j+1)/(k+2))`. -/
noncomputable def sinSq (k j : ℕ) : ℝ := Real.sin (π * ((j : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2

/-- **The Verlinde number** of `SU(2)` at level `k` on a surface of genus `g`:
`V_g(k) = ((k+2)/2)^{g−1} ∑_{j=1}^{k+1} sin(πj/(k+2))^{2−2g}`. -/
noncomputable def verlinde (g k : ℕ) : ℝ :=
  (((k : ℝ) + 2) / 2) ^ ((g : ℤ) - 1) *
    ∑ j ∈ Finset.range (k + 1), Real.sin (π * ((j : ℝ) + 1) / ((k : ℝ) + 2)) ^ (2 - 2 * (g : ℤ))

/-- For `g = m + 1`: `V_g(k) = ((k+2)/2)^m ∑_j (sin²(πj/(k+2)))^{−m}`. -/
theorem verlinde_succ (m k : ℕ) :
    verlinde (m + 1) k =
      (((k : ℝ) + 2) / 2) ^ m * ∑ j ∈ Finset.range (k + 1), (sinSq k j)⁻¹ ^ m := by
  unfold verlinde sinSq
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, zpow_natCast]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (2 - 2 * ((m + 1 : ℕ) : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast, pow_mul, inv_pow]

/-- For `g = 0`: `V_0(k) = (2/(k+2)) ∑_j sin²(πj/(k+2))`. -/
theorem verlinde_zero (k : ℕ) :
    verlinde 0 k = 2 / ((k : ℝ) + 2) * ∑ j ∈ Finset.range (k + 1), sinSq k j := by
  unfold verlinde sinSq
  norm_num

/-- **`V_1(k) = k + 1`**, the number of integrable representations of `SU(2)` at level `k`. -/
theorem verlinde_one (k : ℕ) : verlinde 1 k = k + 1 := by
  simp [verlinde]

/-! ### The sine table at levels `1`, `2`, `4` -/

theorem sinSq_one_zero : sinSq 1 0 = 3 / 4 := by
  norm_num [sinSq, div_pow]

theorem sinSq_one_one : sinSq 1 1 = 3 / 4 := by
  rw [sinSq, show π * (((1 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = π - π / 3 by push_cast; ring,
    Real.sin_pi_sub]
  norm_num [div_pow]

theorem sinSq_two_zero : sinSq 2 0 = 1 / 2 := by
  norm_num [sinSq, div_pow]

theorem sinSq_two_one : sinSq 2 1 = 1 := by
  rw [sinSq, show π * (((1 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2) = π / 2 by push_cast; ring]
  norm_num

theorem sinSq_two_two : sinSq 2 2 = 1 / 2 := by
  rw [sinSq, show π * (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2) = π - π / 4 by push_cast; ring,
    Real.sin_pi_sub]
  norm_num [div_pow]

theorem sinSq_four_zero : sinSq 4 0 = 1 / 4 := by
  norm_num [sinSq, div_pow]

theorem sinSq_four_one : sinSq 4 1 = 3 / 4 := by
  rw [sinSq, show π * (((1 : ℕ) : ℝ) + 1) / (((4 : ℕ) : ℝ) + 2) = π / 3 by push_cast; ring]
  norm_num [div_pow]

theorem sinSq_four_two : sinSq 4 2 = 1 := by
  rw [sinSq, show π * (((2 : ℕ) : ℝ) + 1) / (((4 : ℕ) : ℝ) + 2) = π / 2 by push_cast; ring]
  norm_num

theorem sinSq_four_three : sinSq 4 3 = 3 / 4 := by
  rw [sinSq, show π * (((3 : ℕ) : ℝ) + 1) / (((4 : ℕ) : ℝ) + 2) = π - π / 3 by push_cast; ring,
    Real.sin_pi_sub]
  norm_num [div_pow]

theorem sinSq_four_four : sinSq 4 4 = 1 / 4 := by
  rw [sinSq, show π * (((4 : ℕ) : ℝ) + 1) / (((4 : ℕ) : ℝ) + 2) = π - π / 6 by push_cast; ring,
    Real.sin_pi_sub]
  norm_num [div_pow]

/-! ### Closed forms -/

/-- **Level one: `V_g(1) = 2^g`.** -/
theorem verlinde_level_one (g : ℕ) : verlinde g 1 = ((2 ^ g : ℕ) : ℝ) := by
  rcases g with _ | m
  · rw [verlinde_zero]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sinSq_one_zero,
      sinSq_one_one]
    norm_num
  · rw [verlinde_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sinSq_one_zero,
      sinSq_one_one]
    rw [← two_mul, mul_left_comm, ← mul_pow]
    push_cast
    norm_num
    ring

/-- **Level two: `V_{m+1}(2) = 2^{2m+1} + 2^m`.** -/
theorem verlinde_level_two (m : ℕ) : verlinde (m + 1) 2 = ((2 ^ (2 * m + 1) + 2 ^ m : ℕ) : ℝ) := by
  rw [verlinde_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sinSq_two_zero,
    sinSq_two_one, sinSq_two_two]
  push_cast
  norm_num
  ring

theorem verlinde_zero_level_two : verlinde 0 2 = 1 := by
  rw [verlinde_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sinSq_two_zero,
    sinSq_two_one, sinSq_two_two]
  norm_num

/-- **Level four: `V_{m+1}(4) = 2·12^m + 2·4^m + 3^m`.** -/
theorem verlinde_level_four (m : ℕ) :
    verlinde (m + 1) 4 = ((2 * 12 ^ m + 2 * 4 ^ m + 3 ^ m : ℕ) : ℝ) := by
  rw [verlinde_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sinSq_four_zero,
    sinSq_four_one, sinSq_four_two, sinSq_four_three, sinSq_four_four]
  push_cast
  norm_num
  rw [show (12 : ℝ) = 3 * 4 by norm_num, mul_pow, div_pow]
  field_simp
  ring

theorem verlinde_zero_level_four : verlinde 0 4 = 1 := by
  rw [verlinde_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sinSq_four_zero,
    sinSq_four_one, sinSq_four_two, sinSq_four_three, sinSq_four_four]
  norm_num

end TauTrack.YangMills
