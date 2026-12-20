/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.A2Radial

/-! The difference of the two nonzero genus-two components, in the
Eisenstein coordinates of Coset. Absolute convergence is local in z. -/
open Complex Finset TauTrack.S56
open scoped ComplexConjugate Real
noncomputable section
namespace TauTrack.Corners.InertTwists.Angular

open UpperHalfPlane hiding I
open ModularForm

lemma size_bound (m : ℕ) : (shell m).card ≤ 48 * (1+m)^2 := by
  let b := Icc (-(2 * (m : ℤ))) (2*m)
  have h : (ladderRho.fib m).card ≤ (b ×ˢ b).card := by
    apply card_le_card_of_injOn (fun a : Zω => (a.re,a.im))
    · intro a ha
      have hn := (ladderRho.mem_fib.mp ha).1
      rw [mul_star_eqE] at hn
      have he := intCast_injE hn
      unfold nrmE at he
      simp only [SetLike.mem_coe, mem_product, b, mem_Icc]
      have h1 := Int.le_self_sq a.re
      have h2 := Int.le_self_sq (-a.re)
      have h3 := Int.le_self_sq a.im
      have h4 := Int.le_self_sq (-a.im)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (2 * a.re - a.im), sq_nonneg (2 * a.im - a.re),
          sq_nonneg a.re, sq_nonneg a.im]
    · exact fun a _ b _ he => QuadraticAlgebra.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
  rw [card_product] at h
  have hb : b.card = 4*m+1 := by rw [show b = _ from rfl, Int.card_Icc]; omega
  rw [hb] at h
  rw [shell, card_product, card_range]
  nlinarith

def major (β : ℝ) (m : ℕ) := ((shell m).card : ℝ) * Real.exp (-β*m)

lemma major_summable {β : ℝ} (hb : 0 < β) : Summable (major β) := by
  have hs := ((summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul 2 hb)).mul_left (48 * Real.exp β)
  apply Summable.of_nonneg_of_le (fun m => by unfold major; positivity) _ hs
  intro m
  have h : ((shell m).card : ℝ) ≤ 48 * (1+(m : ℝ))^2 := by exact_mod_cast size_bound m
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  push_cast
  rw [show -β * (m : ℝ) = β + -β * (m + 1) by ring, Real.exp_add]
  ring

lemma radius (i : Index) (m : ℕ) (hi : i ∈ shell m) : ‖val i‖ ^ 2 = (m : ℝ) := by
  apply ofReal_inj.mp
  rw [Complex.sq_norm, normSq_eq_conj_mul_self, mul_comm, ofReal_natCast]
  exact norm_shell m i hi

lemma cross_bound (m n : ℕ) (i j : Index) (hi : i ∈ shell m) (hj : j ∈ shell n) :
    ‖cross i j‖ ≤ (m : ℝ) + n := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_star, norm_star, ← radius i m hi, ← radius j n hj]
  nlinarith [sq_nonneg (‖val i‖ - ‖val j‖)]

def block (t u : ℍ) (p : ℕ × ℕ) (z : ℂ) :=
  ∑ i ∈ shell p.1, ∑ j ∈ shell p.2, Q p.1 t * Q p.2 u *
    (exp (c * cross i j * z) - exp (-(c * cross i j) * z))

def gap (t u : ℍ) (z : ℂ) := ∑' p, block t u p z

def rate (t u : ℍ) := 2 * π / 3 * min t.im u.im / 2

lemma block_bound (t u : ℍ) (p : ℕ × ℕ) (z : ℂ) (hz : ‖c‖ * ‖z‖ < rate t u) :
    ‖block t u p z‖ ≤ 2 * (major (rate t u) p.1 * major (rate t u) p.2) := by
  obtain ⟨m,n⟩ := p
  let β := rate t u
  have ht : 2*β ≤ 2*π/3*t.im := by
    unfold β rate
    linarith [mul_le_mul_of_nonneg_left (min_le_left t.im u.im) (show 0 ≤ 2*π/3 by positivity)]
  have hu : 2*β ≤ 2*π/3*u.im := by
    unfold β rate
    linarith [mul_le_mul_of_nonneg_left (min_le_right t.im u.im) (show 0 ≤ 2*π/3 by positivity)]
  have single (x : ℂ) (hx : ‖x‖ ≤ ‖c‖ * (m+n : ℝ)) :
      ‖Q m t * Q n u * exp (x*z)‖ ≤ Real.exp (-β*m) * Real.exp (-β*n) := by
    rw [norm_mul, norm_mul, normQ, normQ, norm_exp, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, Real.exp_le_exp]
    have h : (x*z).re ≤ β * (m+n : ℝ) := by
      refine (re_le_norm _).trans ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
        (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hz.le (by positivity))
    linarith! [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]
  let b := Real.exp (-β*m) * Real.exp (-β*n)
  unfold block
  dsimp only
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ shell m, ∑ _j ∈ shell n, (b+b) := by
      refine sum_le_sum fun i hi => (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      rw [mul_sub]
      have hx : ‖c * cross i j‖ ≤ ‖c‖ * (m+n : ℝ) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (cross_bound m n i j hi hj) (norm_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add (single _ hx) (single _ (by rw [norm_neg]; exact hx)))
    _ = _ := by simp only [sum_const, nsmul_eq_mul, major, b, β]; ring

theorem gap_series (t u : ℍ) (k : ℕ) :
    HasSum (fun p => iteratedDeriv k (block t u p) 0) (iteratedDeriv k (gap t u) 0) := by
  have hp : 0 < rate t u := by
    have ht := t.im_pos
    have hu := u.im_pos
    unfold rate
    positivity
  have h := major_summable hp
  have hn : 0 ≤ major (rate t u) := fun m => by unfold major; positivity
  exact jets (U := {z : ℂ | ‖c‖ * ‖z‖ < rate t u}) ((h.mul_of_nonneg h hn hn).mul_left 2)
    (isOpen_lt (show Continuous (fun z : ℂ => ‖c‖ * ‖z‖) by fun_prop) continuous_const)
    (fun p => by unfold block; fun_prop) (block_bound t u) (by change ‖c‖ * ‖(0:ℂ)‖ < rate t u; simpa only [norm_zero, mul_zero] using hp) k

end TauTrack.Corners.InertTwists.Angular
