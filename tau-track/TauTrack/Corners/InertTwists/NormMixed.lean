/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormDepth

/-!
# Mixed differences of the simultaneous cyclic norm

The shifted factors have zero constant term after point reduction.
One inverse difference on a factor costs one degree and agrees with
multiplication by X up to degree p−1. The first possible error costs
p−2 *additional* degrees, regardless of the number of distinct directions.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists
open Polynomial Finset TauCeti TauTrack.Kolyvagin WeierstrassCurve

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N d : ℕ}

variable (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)
local notation "R" => MonoidAlgebra ℤ (Γ s)
local notation "π₀" => pointReduction H s
local notation "z" => MonoidAlgebra.of ℤ (Γ s)

set_option maxHeartbeats 700000

def inverseStep (i : ι) : R := 1 - z (H.σ s i)⁻¹

theorem reducedNorm_step (hp : p.Prime) {i : ι} (hi : i ∈ s) :
    X^p ∣ (C (π₀ (inverseStep H s i)) - X) * reducedNorm H s i := by
  let a := π₀ (z (H.σ s i))
  let b := π₀ (z (H.σ s i)⁻¹)
  have inv : b * a = 1 := by
    unfold b a
    rw [← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
  have hz : a ^ H.m i = 1 := by
    unfold a
    rw [← map_pow,← map_pow,H.pow_m s i hi,map_one,map_one]
  have e : reducedNorm H s i = shiftedNorm a (H.m i) := by
    unfold reducedNorm shiftedNorm
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_one,Polynomial.map_X,map_pow,a]
  have h : C (π₀ (inverseStep H s i)) - X = C b * (C a * (1-X) - 1) := by
    rw [mul_sub,← mul_assoc,← map_mul,inv,map_one,one_mul,mul_one,
      inverseStep,map_sub,map_one,map_sub,map_one,sub_right_comm]
  rw [h,e,mul_assoc,shiftedNorm_geom a _ hz]
  exact dvd_mul_of_dvd_right (binomial_start hp (H.p_dvd_m i) (pointReduction_char H s)) _

/-- Telescope the error by removing a differentiated factor. -/
theorem mixed_bound {B : Type*} [CommRing B] (f : ι → B[X]) (g : ι → B)
    (r : ℕ) (s I : Finset ι) (hI : I ⊆ s)
    (hf : ∀ i ∈ s, (f i).coeff 0 = 0)
    (hg : ∀ i ∈ I, X^(2+r) ∣ (C (g i)-X)*f i) :
    X^(s.card+I.card+r) ∣
      (C (∏ i ∈ I, g i) - X^I.card) * ∏ i ∈ s, f i := by
  induction I using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i I hi ih =>
    have his := hI (mem_insert_self i I)
    have sub : I ⊆ s.erase i := fun j hj => mem_erase.mpr
      ⟨by rintro rfl; exact hi hj,hI (mem_insert_of_mem hj)⟩
    have zf (j) (hj : j ∈ s.erase i) := hf j (mem_of_mem_erase hj)
    have old := ih _ sub zf (fun j hj => hg j (mem_insert_of_mem hj))
    have low := X_pow_dvd_iff.mpr (product_first _ f zf).1
    have err := hg i (mem_insert_self i I)
    have step : X^2 ∣ C (g i) * f i := by
      have ha := (pow_dvd_pow X (show 2 ≤ 2+r by omega)).trans err
      have hb : X^2 ∣ X * f i := by
        rw [sq]
        exact mul_dvd_mul_left _ (X_dvd_iff.mpr (hf i his))
      rw [sub_mul] at ha
      simpa only [sub_add_cancel] using dvd_add ha hb
    rw [prod_insert hi,card_insert_of_notMem hi,map_mul,← mul_prod_erase s f his]
    have t := card_erase_add_one his
    let u := C (∏ j ∈ I, g j)
    let v := ∏ j ∈ s.erase i, f j
    have eq : (C (g i)*u-X^(I.card+1))*(f i*v) =
        C (g i)*f i*((u-X^I.card)*v) + ((C (g i)-X)*f i)*(X^I.card*v) := by
      rw [pow_succ]; ring
    rw [eq]
    apply dvd_add
    · rw [show s.card+(I.card+1)+r = 2 + ((s.erase i).card+I.card+r) by omega,pow_add]
      exact mul_dvd_mul step old
    · rw [show s.card+(I.card+1)+r = (2+r)+(I.card+(s.erase i).card) by omega,
        pow_add,pow_add _ I.card]
      exact mul_dvd_mul err (mul_dvd_mul_left _ low)

theorem mixed_norm (hp : p.Prime) (odd : 2 < p) (I : Finset ι) (hI : I ⊆ s)
    {j : ℕ} (hj : j < p-2) :
    π₀ ((∏ i ∈ I, inverseStep H s i) * (normProduct H s).coeff (s.card+j+I.card)) =
      π₀ ((normProduct H s).coeff (s.card+j)) := by
  have h := mixed_bound (reducedNorm H s) (fun i => π₀ (inverseStep H s i)) (p-2) s I hI
    (fun _ hi => reducedNorm_zero H s hi)
    (fun i hi => by rw [show 2+(p-2)=p by omega]; exact reducedNorm_step H s hp (hI hi))
  have e := X_pow_dvd_iff.mp h (s.card+j+I.card) (by omega)
  rw [sub_mul,coeff_sub,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),
    Nat.add_sub_cancel,sub_eq_zero] at e
  rw [map_mul,map_prod,normProduct_coeff,normProduct_coeff]
  exact e

end TauTrack.Corners.InertTwists
