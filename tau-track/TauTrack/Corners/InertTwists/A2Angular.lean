/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Star.Basic

/-! Odd powers of a trace, paired from the two ends of the binomial expansion.
The summation variable j indexes the angular order r = k - 2j. -/
open Finset

namespace TauTrack.Corners.InertTwists.Angular
variable {R : Type*} [CommRing R]

private theorem tracePow (x y : R) (k : ℕ) (hk : Odd k) :
    (x+y)^k = ∑ j ∈ range (k/2+1),
      (k.choose j : R) * (x*y)^j * (x^(k-2*j) + y^(k-2*j)) := by
  obtain ⟨l, rfl⟩ := hk
  let k := 2*l+1
  let f := fun i => x^i * y^(k-i) * (k.choose i : R)
  rw [add_pow]
  change ∑ i ∈ range (k+1), f i = _
  rw [show k+1 = l+1+(l+1) by unfold k; omega, sum_range_add,
    ← sum_range_reflect (fun i => f (l+1+i)) (l+1), ← sum_add_distrib,
    show (2*l+1)/2+1 = l+1 by omega]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  change f j + f _ = (k.choose j : R) * _ * (x^(k-2*j) + y^(k-2*j))
  have he : l+1+(l+1-1-j) = k-j := by unfold k; omega
  have hjk : j ≤ k := by unfold k; omega
  have hj' : k-j = j+(k-2*j) := by unfold k; omega
  dsimp only [f]
  rw [he, Nat.choose_symm hjk, Nat.sub_sub_self hjk, hj', pow_add, pow_add, mul_pow]
  ring

variable [StarRing R]
variable {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → R) (b : κ → R)

def moment (s : Finset ι) (a : ι → R) (r : ℕ) := ∑ i ∈ s, a i ^ r

/-- Conjugation-stable moments and threefold symmetry select precisely the
orders congruent to three modulo six. -/
theorem pairSum (m n : R)
    (ha : ∀ i ∈ s, a i * star (a i) = m) (hb : ∀ i ∈ t, b i * star (b i) = n)
    (sa : ∀ r, (∑ i ∈ s, star (a i) ^ r) = moment s a r)
    (sb : ∀ r, (∑ i ∈ t, star (b i) ^ r) = moment t b r)
    (rot : ∀ r, ¬ 3 ∣ r → moment s a r = 0)
    (k : ℕ) (hk : Odd k) :
    ∑ i ∈ s, ∑ l ∈ t, (a i * star (b l) + star (a i) * b l)^k =
    ∑ j ∈ (range (k/2+1)).filter (fun j => (k-2*j)%6 = 3),
      2 * (k.choose j : R) * (m*n)^j * moment s a (k-2*j) * moment t b (k-2*j) := by
  simp_rw [fun x y => tracePow x y k hk]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  have hx (i) (hi : i ∈ s) (l) (hl : l ∈ t) :
      a i * star (b l) * (star (a i) * b l) = m*n := by
    rw [← ha i hi, ← hb l hl]
    ring
  simp_rw [sum_congr rfl (fun i hi => sum_congr rfl (fun l hl =>
    congrArg (fun z => (k.choose j : R)*z^j*((a i * star (b l))^(k-2*j) +
      (star (a i)*b l)^(k-2*j))) (hx i hi l hl)))]
  simp only [← mul_sum, mul_pow, sum_add_distrib]
  simp only [← sum_mul, sa, sb]
  rw [show (∑ i ∈ s, a i ^ (k-2*j)) = moment s a (k-2*j) from rfl,
    show (∑ i ∈ t, b i ^ (k-2*j)) = moment t b (k-2*j) from rfl]
  have := mem_range.mp hj
  split
  · ring
  · have hd : ¬3 ∣ k-2*j := by obtain ⟨w, hw⟩ := hk; omega
    simp [rot _ hd]

end TauTrack.Corners.InertTwists.Angular
