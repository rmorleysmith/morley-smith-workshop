/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormDerivative

/-!
# A single parameter for all cyclic norms
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists

open Polynomial Finset TauCeti

variable {R : Type*} [CommRing R] {ι : Type*}


/-- The lift −1 represents every inverse auxiliary prime at the
working modulus. The shift is made before imposing the cyclic relation. -/
def shiftedNorm (z : R) (m : ℕ) : R[X] :=
  ∑ j ∈ range m, C (z^j) * (1-X)^j

theorem shift_power (R : Type*) [CommRing R] (j k : ℕ) :
    ((1-X : R[X])^j).coeff k = (-1 : R)^k * j.choose k := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero,coeff_one]
    cases k <;> simp
  | succ j ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub]
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [coeff_mul_X,ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

theorem shiftedNorm_coeff (z : R) (m k : ℕ) :
    (shiftedNorm z m).coeff k = (-1 : R)^k * ∑ j ∈ range m, (j.choose k) • z^j := by
  unfold shiftedNorm
  rw [finsetSum_coeff,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul,shift_power,nsmul_eq_mul]
  ring

theorem shiftedNorm_geom (z : R) (m : ℕ) (hz : z^m = 1) :
    (C z * (1-X) - 1) * shiftedNorm z m = (1-X)^m - 1 := by
  have h := mul_geom_sum (C z * (1-X)) m
  rw [mul_pow,← map_pow,hz,map_one,one_mul] at h
  simpa only [shiftedNorm,mul_pow,map_pow] using h

/-- After killing all constant terms, every factor contributes its
linear coefficient at the first possible degree. -/
theorem product_first (s : Finset ι) (f : ι → R[X]) (h : ∀ i ∈ s, (f i).coeff 0 = 0) :
    (∀ k < s.card, (∏ i ∈ s, f i).coeff k = 0) ∧
    (∏ i ∈ s, f i).coeff s.card = ∏ i ∈ s, (f i).coeff 1 := by
  classical
  choose g hg using fun i hi => X_dvd_iff.mpr (h i hi)
  let u (i : ι) := if hi : i ∈ s then g i hi else 0
  have e (i : ι) (hi : i ∈ s) : f i = X * u i := by simp [u,hi,hg i hi]
  have eq : ∏ i ∈ s, f i = X^s.card * ∏ i ∈ s, u i := by
    rw [Finset.prod_congr rfl e,Finset.prod_mul_distrib,Finset.prod_const]
  rw [eq]
  refine ⟨X_pow_dvd_iff.mp (dvd_mul_right _ _),?_⟩
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,eval_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [e i hi,coeff_X_mul _ 0,coeff_zero_eq_eval_zero]

end TauTrack.Corners.InertTwists
