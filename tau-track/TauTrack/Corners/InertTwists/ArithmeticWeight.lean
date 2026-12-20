/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.CauchyDirichlet.LogDerivation

/-!
# The arithmetic derivative and the Dirichlet derivation with weight 1/q
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists


open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The completely additive weight with value 1/q on primes. -/
def primeLogWeight (n : ℕ) : ℚ :=
  n.factorization.sum fun q e => (e : ℚ) / q

theorem primeLogWeight_additive : CompletelyAdditive primeLogWeight := by
  intro m n hm hn
  rw [primeLogWeight,primeLogWeight,primeLogWeight,Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_div])

def arithmeticDirichlet : Derivation ℚ (ArithmeticFunction ℚ) (ArithmeticFunction ℚ) :=
  ellDerivation primeLogWeight_additive

/-- Barbeau's arithmetic derivative. We use an integral formula,
including value zero at zero. -/
def arithmeticDerivative (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors, n.factorization q * (n / q)

theorem arithmeticDerivative_eq (n : ℕ) :
    (arithmeticDerivative n : ℚ) = n * primeLogWeight n := by
  unfold arithmeticDerivative primeLogWeight Finsupp.sum
  rw [Nat.cast_sum,Nat.support_factorization,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hq
  have eq : ((n/q : ℕ) : ℚ) * q = n := by exact_mod_cast Nat.div_mul_cancel div
  rw [Nat.cast_mul,← mul_div_assoc,eq_div_iff (Nat.cast_ne_zero.mpr pr.ne_zero)]
  rw [mul_assoc,eq,mul_comm]

theorem arithmeticDerivative_prime {q : ℕ} (hq : q.Prime) :
    arithmeticDerivative q = 1 := by
  apply Nat.cast_injective (R := ℚ)
  rw [arithmeticDerivative_eq,primeLogWeight,hq.factorization,Finsupp.sum_single_index (by simp)]
  simp [hq.ne_zero]

theorem arithmeticDerivative_mul (m n : ℕ) :
    arithmeticDerivative (m*n) = arithmeticDerivative m * n + m * arithmeticDerivative n := by
  by_cases hm : m = 0
  · simp [hm,arithmeticDerivative]
  by_cases hn : n = 0
  · simp [hn,arithmeticDerivative]
  apply Nat.cast_injective (R := ℚ)
  rw [arithmeticDerivative_eq,primeLogWeight_additive m n hm hn,Nat.cast_add,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_mul,arithmeticDerivative_eq,arithmeticDerivative_eq]
  ring

theorem arithmeticDirichlet_apply (f : ArithmeticFunction ℚ) {n : ℕ} (hn : n ≠ 0) :
    arithmeticDirichlet f n = (arithmeticDerivative n : ℚ) / n * f n := by
  rw [arithmeticDerivative_eq,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]
  rfl

end TauTrack.Corners.InertTwists
