/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EtaShear
public import TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative

/-!
# The Euler derivative before evaluation in the group ring
-/

@[expose] public section

noncomputable section
namespace TauTrack.Corners.InertTwists

open Polynomial Finset TauCeti

/-- The polynomial before imposing the cyclic relation X^n = 1. -/
def normPolynomial (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ j ∈ range n, X ^ j

def normMoment {R : Type*} [CommRing R] (n : ℕ) (z : R) : R :=
  (X * derivative (normPolynomial R n)).eval z

theorem normMoment_sum {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    normMoment n z = ∑ j ∈ range n, j • z^j := by
  unfold normMoment normPolynomial
  rw [derivative_sum, Finset.mul_sum,eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_X_pow_succ,eval_mul,eval_mul,eval_X,eval_C,eval_pow,eval_X,
      nsmul_eq_mul,pow_succ,Nat.cast_succ]
    ring

/-- The integer group ring element is the very operator used in
HeegnerSystem.derivativePoint, with Tau Ceti's indexing. -/
theorem normMoment_generator {Γ : Type*} [CommGroup Γ] (σ : Γ) (n : ℕ) :
    normMoment n (MonoidAlgebra.of ℤ Γ σ) = kolyvaginDerivative ℤ σ n := by
  rw [normMoment_sum,kolyvaginDerivative]
  simp only [map_pow]

/-- At a nontrivial root of unity the norm cancels and its Euler
derivative retains the boundary term. -/
theorem normMoment_root {n : ℕ} {z : ℂ} (hz : z^n = 1) (hne : z ≠ 1) :
    (z-1) * normMoment n z = n := by
  have hp : (X-1) * normPolynomial ℂ n = X^n - 1 := mul_geom_sum _ _
  have he := congrArg (fun P : ℂ[X] => (derivative P).eval z) hp
  have hg : (normPolynomial ℂ n).eval z = 0 := by
    unfold normPolynomial
    rw [eval_finsetSum]
    simp only [eval_pow,eval_X]
    exact (mul_eq_zero.mp ((mul_geom_sum z n).trans (by rw [hz,sub_self]))).resolve_left
      (sub_ne_zero.mpr hne)
  cases n with
  | zero => simp [normMoment,normPolynomial]
  | succ n =>
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_one,derivative_X_pow_succ,
      eval_add,eval_mul,eval_sub,eval_X,eval_one,eval_zero,eval_C,eval_pow,hg] at he
    unfold normMoment
    rw [eval_mul,eval_X]
    rw [pow_succ] at hz
    rw [Nat.cast_succ]
    linear_combination z * he + ((n : ℂ)+1) * hz


end TauTrack.Corners.InertTwists
