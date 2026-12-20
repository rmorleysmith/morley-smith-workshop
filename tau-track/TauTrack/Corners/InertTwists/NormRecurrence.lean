/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormPolynomial

/-!
# The first possible boundary term in a product of cyclic norms
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists

open Polynomial Finset TauCeti

variable {R : Type*} [CommRing R] {ι : Type*}


variable {p N m : ℕ}

/-- The only possible loss at index k is the p-part of k. -/
theorem divides_choose_times (hm : p^N ∣ m) (k : ℕ) :
    p^N ∣ m.choose k * k := by
  cases k with
  | zero => simp
  | succ k =>
    cases m with
    | zero => simp
    | succ m =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hm _

theorem binomial_start (hp : p.Prime) (hm : p^N ∣ m) (ch : ((p^N : ℕ) : R) = 0) :
    (X : R[X])^p ∣ (1-X)^m - 1 := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub,shift_power,coeff_one]
  by_cases h : k = 0
  · simp [h]
  have div := ((Nat.coprime_of_lt_prime h hk hp).pow_left N).dvd_of_dvd_mul_right
    (divides_choose_times hm k)
  obtain ⟨a,ha⟩ := div
  rw [ha,Nat.cast_mul,ch,zero_mul,mul_zero,ite_eq_right h,sub_zero]

theorem product_boundary (s : Finset ι) [DecidableEq ι] {i : ι} (hi : i ∈ s)
    (f : ι → R[X]) (hf : ∀ j ∈ s, (f j).coeff 0 = 0)
    (z : R) (hz : z^m = 1) (e : f i = shiftedNorm z m)
    (hp : p.Prime) (hm : p^N ∣ m) (ch : ((p^N : ℕ) : R) = 0) :
    let B := (C z * (1-X) - 1) * ∏ j ∈ s, f j
    (∀ k < (s.erase i).card + p, B.coeff k = 0) ∧
    B.coeff ((s.erase i).card + p) =
      (-1 : R)^p * m.choose p * ∏ j ∈ s.erase i, (f j).coeff 1 := by
  dsimp only
  rw [← Finset.mul_prod_erase s f hi,← mul_assoc,e,shiftedNorm_geom z m hz]
  obtain ⟨g,hg⟩ := binomial_start hp hm ch
  obtain ⟨low,top⟩ := product_first (s.erase i) f (fun j hj => hf j (mem_of_mem_erase hj))
  obtain ⟨u,hu⟩ := X_pow_dvd_iff.mpr low
  have eg := congrArg (fun P : R[X] => P.coeff p) hg
  rw [coeff_sub,shift_power,coeff_one,ite_eq_right hp.ne_zero,sub_zero,coeff_X_pow_mul',
    ite_eq_left le_rfl,Nat.sub_self] at eg
  rw [hu,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at top
  rw [hg,hu,show X^p * g * (X^(s.erase i).card * u) =
    X^((s.erase i).card+p) * (g*u) by rw [pow_add]; ring]
  refine ⟨X_pow_dvd_iff.mp (dvd_mul_right _ _),?_⟩
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,eval_mul,
    ← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,top,eg]

theorem boundary_step (z : R) (P : R[X]) (k : ℕ) :
    ((C z * (1-X) - 1) * P).coeff (k+1) =
      z * (P.coeff (k+1) - P.coeff k) - P.coeff (k+1) := by
  rw [sub_mul,one_mul,mul_assoc,sub_mul,one_mul,coeff_sub,coeff_C_mul,coeff_sub,coeff_X_mul]

end TauTrack.Corners.InertTwists
