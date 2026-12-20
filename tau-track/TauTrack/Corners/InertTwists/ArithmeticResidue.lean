/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ArithmeticWeight

/-!
# The logarithmic derivative modulo an auxiliary prime power
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists


open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

variable {M : ℕ}

theorem auxiliary_inverse {q : ℕ} (h : M ∣ q+1) :
    (q : ZMod M) = -1 ∧ (q : ZMod M)⁻¹ = -1 := by
  have e : (q : ZMod M) = -1 := by
    rw [eq_neg_iff_add_eq_zero,← Nat.cast_one,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    exact h
  exact ⟨e,by rw [e]; simp⟩

/-- The indices may repeat a prime. Thus the count in the formula
is Ω, with multiplicity. No division in the residue ring is required. -/
theorem auxiliary_product {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (pr : ∀ i ∈ s, (q i).Prime) (aux : ∀ i ∈ s, M ∣ q i + 1) :
    let n := ∏ i ∈ s, q i
    Ω n = s.card ∧ (n : ZMod M) = (-1)^s.card ∧
      (arithmeticDerivative n : ZMod M) = -(s.card : ZMod M) * (-1)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [arithmeticDerivative]
  | @insert a s ha ih =>
    obtain ⟨ho,hn,hd⟩ := ih (fun _ h => pr _ (mem_insert_of_mem h))
      (fun _ h => aux _ (mem_insert_of_mem h))
    have hq := pr a (mem_insert_self _ _)
    have eq := (auxiliary_inverse (aux a (mem_insert_self _ _))).1
    have nz : ∏ i ∈ s, q i ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun i hi => (pr i (mem_insert_of_mem hi)).ne_zero)
    dsimp only
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,
      cardFactors_mul hq.ne_zero nz,cardFactors_eq_one_iff_prime.mpr hq,ho,
      arithmeticDerivative_mul,arithmeticDerivative_prime hq]
    simp only [Nat.cast_add,Nat.cast_mul,eq,hn,hd,Nat.cast_succ,pow_succ]
    exact ⟨Nat.add_comm _ _,by ring,by ring⟩

theorem auxiliary_log {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (pr : ∀ i ∈ s, (q i).Prime) (aux : ∀ i ∈ s, M ∣ q i + 1) :
    let n := ∏ i ∈ s, q i
    (arithmeticDerivative n : ZMod M) * (n : ZMod M)⁻¹ = -(Ω n : ZMod M) := by
  obtain ⟨ho,hn,hd⟩ := auxiliary_product s q pr aux
  dsimp only
  rw [ho,hd,hn,mul_assoc,ZMod.mul_inv_of_unit _ ((isUnit_one.neg).pow _),mul_one]

end TauTrack.Corners.InertTwists
