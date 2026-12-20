/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.A2Angular
import TauTrack.S56.RungForms
import TauTrack.S56.RungMultiplicativeRho

/-! The three rotations of the primary S56 fibre parametrize the positive
A₂ coset. The q variable here is exp(2πiτ/3). -/
open Complex Finset TauTrack.S56
open scoped ComplexConjugate Real
noncomputable section
namespace TauTrack.Corners.InertTwists.Angular

def c : ℂ := 2 * π * I / 3
def w := exp c

lemma primitive : IsPrimitiveRoot w 3 := by
  simpa [w, c] using isPrimitiveRoot_exp 3 (by decide)

lemma cyclo : w^2 + w + 1 = 0 := by
  apply (mul_eq_zero.mp (show (w^2+w+1)*(w-1) = 0 by
    linear_combination primitive.pow_eq_one)).resolve_right
  exact sub_ne_zero.mpr (primitive.ne_one (by decide))

def emb : Zω →ₐ[ℤ] ℂ := QuadraticAlgebra.lift ⟨w, by
  simp only [neg_smul, one_smul]
  linear_combination cyclo⟩

lemma emb_eq (a : Zω) : emb a = (a.re : ℂ) + a.im * w := by
  change a.re • (1 : ℂ) + a.im • w = _
  simp [zsmul_eq_mul]

lemma wstar : star w = -1-w := by
  change conj w = _
  rw [← inv_eq_conj (primitive.norm'_eq_one (by decide))]
  apply inv_eq_of_mul_eq_one_right
  linear_combination -cyclo

lemma emb_star (a : Zω) : emb (star a) = star (emb a) := by
  simp only [emb_eq, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, star_add,
    star_mul, star_intCast, wstar]
  push_cast
  ring

abbrev Index := ℕ × Zω
def shell (m : ℕ) := range 3 ×ˢ ladderRho.fib (m : ℤ)
def val (i : Index) := w ^ i.1 * emb i.2
def R (k m : ℕ) := moment (shell m) val k

lemma norm_shell (m : ℕ) (i : Index) (hi : i ∈ shell m) :
    val i * star (val i) = (m : ℂ) := by
  have h := congrArg emb (ladderRho.mem_fib.mp (mem_product.mp hi).2).1
  rw [map_mul, emb_star, map_intCast, Int.cast_natCast] at h
  have hw : w * star w = 1 := by rw [wstar]; linear_combination -cyclo
  simp only [val, star_mul, star_pow]
  calc
    _ = (w * star w)^i.1 * (emb i.2 * star (emb i.2)) := by rw [mul_pow]; ring
    _ = _ := by rw [hw, one_pow, one_mul, h]

lemma rotations (k m : ℕ) :
    R k m = (1 + w^k + (w^k)^2) * emb (ladderRho.cS k m) := by
  unfold R moment shell val LadderRing.cS
  rw [sum_product, map_sum]
  simp only [mul_pow, map_pow, ← mul_sum, ← sum_mul, ← pow_mul]
  rw [show (∑ x ∈ range 3, w ^ (x*k)) = 1 + w^k + (w^k)^2 by
    simp [sum_range_succ, pow_mul, mul_comm], pow_mul w k 2]

lemma vanishes (m k : ℕ) (h : ¬3 ∣ k) : R k m = 0 := by
  have h1 : w^k ≠ 1 := mt (primitive.pow_eq_one_iff_dvd k).mp h
  have h3 : (w^k)^3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, primitive.pow_eq_one, one_pow]
  have h0 := (mul_eq_zero.mp (show (1+w^k+(w^k)^2)*(w^k-1) = 0 by
    linear_combination h3)).resolve_right (sub_ne_zero.mpr h1)
  rw [rotations, h0, zero_mul]

lemma r_eq (m k : ℕ) (h : 3 ∣ k) :
    2 * R k m = 3 * ((rung k m : ℤ) : ℂ) := by
  have he := congrArg emb (rung_cast k m)
  rw [map_intCast, map_mul, map_ofNat] at he
  rw [rotations, (primitive.pow_eq_one_iff_dvd k).mpr h, he]
  ring

lemma reflected (m k : ℕ) : (∑ i ∈ shell m, star (val i) ^ k) = R k m := by
  simp_rw [← star_pow, ← star_sum]
  change star (R k m) = _
  by_cases h : 3 ∣ k
  · have he := congrArg star (r_eq m k h)
    simp only [star_mul, star_intCast, star_ofNat] at he
    linear_combination (he - r_eq m k h) / 2
  · rw [vanishes m k h, star_zero]

lemma cubic (m : ℕ) : R 3 m = 3 * (UpperHalfPlane.qExpansion 1 eta9Form).coeff m := by
  linear_combination (r_eq m 3 (by decide) - 3 * two_mul_qExpansion_eta9Form_coeff m)/2

def cross (i j : Index) := val i * star (val j) + star (val i) * val j
def S (k m n : ℕ) := ∑ i ∈ shell m, ∑ j ∈ shell n, cross i j ^ k

theorem shells (k m n : ℕ) (h : Odd k) :
    S k m n = ∑ j ∈ (range (k/2+1)).filter (fun j => (k-2*j)%6 = 3),
      2 * (k.choose j : ℂ) * ((m : ℂ)*n)^j * R (k-2*j) m * R (k-2*j) n :=
  pairSum _ _ _ _ _ _ (norm_shell m) (norm_shell n) (reflected m) (reflected n) (vanishes m) k h

end TauTrack.Corners.InertTwists.Angular
