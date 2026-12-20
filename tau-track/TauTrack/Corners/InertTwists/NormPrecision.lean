/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormBoundary

/-!
# How long a shift survives at lower precision

An extra digit of input precision multiplies the safe range of binomial
indices by p. The support cardinality does not consume any of that range.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists
open Polynomial Finset TauCeti TauTrack.Kolyvagin WeierstrassCurve

variable {p N d b m : ℕ}

private theorem cancel_small (hp : p.Prime) {a k : ℕ} (hk : 0 < k)
    (lt : k < p^(b+1)) (h : p^(d+b) ∣ a*k) : p^d ∣ a := by
  induction b generalizing k with
  | zero =>
    rw [pow_one] at lt
    exact ((Nat.coprime_of_lt_prime hk.ne' lt hp).pow_left d).dvd_of_dvd_mul_right h
  | succ b ih =>
    by_cases hpk : p ∣ k
    · obtain ⟨t,rfl⟩ := hpk
      rw [pow_succ',Nat.mul_lt_mul_left hp.pos] at lt
      rw [← Nat.add_assoc,pow_succ',mul_left_comm] at h
      exact ih (Nat.pos_of_mul_pos_left hk) lt (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
    · exact ((hp.coprime_iff_not_dvd.mpr hpk).pow_left d).dvd_of_dvd_mul_right
        ((Nat.pow_dvd_pow p (Nat.le_add_right d _)).trans h)

theorem choose_precision (hp : p.Prime) (hm : p^N ∣ m) (hd : d+b ≤ N)
    {k : ℕ} (hk : 0 < k) (lt : k < p^(b+1)) : p^d ∣ m.choose k :=
  cancel_small hp hk lt ((Nat.pow_dvd_pow p hd).trans (divides_choose_times hm k))

private theorem precision_start {R : Type*} [CommRing R] (hp : p.Prime)
    (hm : p^N ∣ m) (hd : d+b ≤ N) (ch : ((p^d : ℕ) : R) = 0) :
    (X : R[X])^(p^(b+1)) ∣ (1-X)^m - 1 := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub,shift_power,coeff_one]
  by_cases h : k = 0
  · simp [h]
  obtain ⟨a,ha⟩ := choose_precision hp hm hd (Nat.pos_of_ne_zero h) hk
  rw [ha,Nat.cast_mul,ch,zero_mul,mul_zero,ite_eq_right h,sub_zero]

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)

private def lowerSystem (hd : d ≤ N) : HeegnerSystem E (p^d) ι Γ A :=
  { H with
    p_dvd_m := fun i => (Nat.pow_dvd_pow p hd).trans (H.p_dvd_m i)
    p_dvd_a := fun i => (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hd)).trans (H.p_dvd_a i) }

set_option maxHeartbeats 1200000

/-- For example at 3, one spare digit covers offsets 1 through 7. -/
theorem normPoint_precision (hp : p.Prime) (hd : d+b ≤ N) {i : ι} (hi : i ∈ s) {k : ℕ}
    (hk : k+1 < (s.erase i).card + p^(b+1)) :
    normPoint H s (k+1) - (H.σ s i)⁻¹ • normPoint H s (k+1) - normPoint H s k ∈
      nsmulRange (p^d) := by
  let L := lowerSystem H (d := d) (by omega)
  let π₀ := pointReduction L s
  let z := MonoidAlgebra.of ℤ (Γ s) (L.σ s i)
  have hz : π₀ z ^ L.m i = 1 := by
    unfold z
    rw [← map_pow,← map_pow,L.pow_m s i hi,map_one,map_one]
  have e : reducedNorm L s i = shiftedNorm (π₀ z) (L.m i) := by
    unfold reducedNorm shiftedNorm
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_one,Polynomial.map_X,map_pow]
    rfl
  have eq : π₀ (normDifference L s i k) = 0 := by
    change pointReduction L s _ = _
    rw [normDifference,map_sub,map_mul,map_sub,normProduct_coeff,normProduct_coeff,
      ← boundary_step,← Finset.mul_prod_erase s (reducedNorm L s) hi,← mul_assoc,e,
      shiftedNorm_geom _ _ hz]
    apply X_pow_dvd_iff.mp _ _ hk
    rw [pow_add,mul_comm ((1-X)^L.m i - 1)]
    apply mul_dvd_mul
    · exact X_pow_dvd_iff.mpr (product_first (s.erase i) (reducedNorm L s)
        (fun j hj => reducedNorm_zero L s (mem_of_mem_erase hj))).1
    · exact precision_start hp (H.p_dvd_m i) hd (pointReduction_char L s)
  rw [← map_zero π₀] at eq
  have h := readOperator_congr L s eq
  rw [map_zero,sub_zero,normDifference_read] at h
  have v := smul_mem_nsmulRange (L.σ s i)⁻¹ h
  rw [smul_sub,inv_smul_smul,sub_right_comm] at v
  exact v

end TauTrack.Corners.InertTwists
