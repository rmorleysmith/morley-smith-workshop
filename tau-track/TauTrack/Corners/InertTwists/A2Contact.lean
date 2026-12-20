/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.A2Transverse

/-! Cubic contact and the fifth derivative on the full diagonal. -/
open Complex Finset TauTrack.S56
open scoped ComplexConjugate Real
noncomputable section
namespace TauTrack.Corners.InertTwists.Angular

open UpperHalfPlane hiding I
open ModularForm

lemma single_jet (k : ℕ) (h : Odd k) (x y : ℂ) :
    iteratedDeriv k (fun z => y * (exp (c*x*z) - exp (-(c*x)*z))) 0 =
      (2*c^k*y)*x^k := by
  rw [iteratedDeriv_const_mul _ (by fun_prop)]
  change _ * iteratedDeriv k ((fun z => exp (c*x*z)) - (fun z => exp (-(c*x)*z))) 0 = _
  rw [iteratedDeriv_sub (by fun_prop) (by fun_prop), iteratedDeriv_cexp_const_mul,
    iteratedDeriv_cexp_const_mul]
  simp only [mul_zero, exp_zero, mul_one, h.neg_pow, mul_pow]
  ring

lemma block_jet (k : ℕ) (h : Odd k) (t u : ℍ) (m n : ℕ) :
    iteratedDeriv k (block t u (m,n)) 0 =
      (2*c^k*(Q m t*Q n u))*S k m n := by
  unfold block S
  dsimp only
  rw [iteratedDeriv_fun_sum (by intros; fun_prop), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_fun_sum (by intros; fun_prop), mul_sum]
  exact sum_congr rfl fun j _ => single_jet k h _ _

lemma shape3 (m n : ℕ) : S 3 m n = 2 * R 3 m * R 3 n := by
  rw [shells 3 m n (by decide), show (range (3/2+1)).filter
    (fun j => (3-2*j)%6 = 3) = {0} by decide]
  norm_num

lemma shape5 (m n : ℕ) : S 5 m n = 10 * (m : ℂ) * n * R 3 m * R 3 n := by
  rw [shells 5 m n (by decide), show (range (5/2+1)).filter
    (fun j => (5-2*j)%6 = 3) = {1} by decide]
  norm_num [Nat.choose]
  ring_nf
  simp

private lemma separate {f g : ℕ → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b)
    (t u : ℍ) (k : ℕ) (r : ℂ)
    (p : ∀ m n, iteratedDeriv k (block t u (m,n)) 0 = r * (f m * g n)) :
    iteratedDeriv k (gap t u) 0 = r * (a*b) := by
  have hs := (hf.mul hg (summable_mul_of_summable_norm hf.summable.norm
    hg.summable.norm)).mul_left r
  exact (gap_series t u k).unique (hs.congr_fun fun ⟨m,n⟩ => p m n)

/-- Cubic derivative of Θ₊₊ − Θ₊₋ with off-diagonal entry z. -/
theorem third (t u : ℍ) : iteratedDeriv 3 (gap t u) 0 =
    36 * c^3 * ModularForm.eta t ^ 8 * ModularForm.eta u ^ 8 := by
  have ht := cubicSeries t t.im_pos
  have hu := cubicSeries u u.im_pos
  refine (separate ht hu t u 3 (4*c^3) ?_).trans ?_
  · intro m n
    rw [block_jet 3 (by decide), shape3]
    unfold wave
    ring
  · ring

/-- A radial derivative in each elliptic coordinate. -/
theorem fifth (t u : ℍ) : iteratedDeriv 5 (gap t u) 0 =
    180 * c^5 * (EisensteinSeries.E2 t * ModularForm.eta t ^ 8) *
      (EisensteinSeries.E2 u * ModularForm.eta u ^ 8) := by
  have ht := weighted t
  have hu := weighted u
  refine (separate ht hu t u 5 (20*c^5) ?_).trans ?_
  · intro m n
    rw [block_jet 5 (by decide), shape5]
    unfold wave
    ring
  · ring

theorem third_ne_zero (t u : ℍ) : iteratedDeriv 3 (gap t u) 0 ≠ 0 := by
  have hc : c ≠ 0 := by
    unfold c
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) (by norm_num)
  rw [third]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc))
    (pow_ne_zero _ (eta_ne_zero t.coe_im_pos))) (pow_ne_zero _ (eta_ne_zero u.coe_im_pos))

end TauTrack.Corners.InertTwists.Angular
