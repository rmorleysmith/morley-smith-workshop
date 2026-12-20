/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormTrace

/-!
# A single trace when the class number is prime to p

Use the p^N powers of the chosen representatives. On the quotient this
permutes the classes. On the untraced next coefficient it kills the
conductor action. The resulting single trace descends as soon as the
leading term vanishes and detects exactly the double trace modulo p^d.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists
open Polynomial Finset TauCeti TauTrack.Kolyvagin WeierstrassCurve

namespace SecondTrace

set_option maxHeartbeats 1200000

variable {B V : Type*} [CommGroup B] [AddCommGroup V] [DistribMulAction B V]
    {G : Subgroup B} {R : Finset B} {m : ℕ}

theorem pow_reps [DecidableEq B] (hr : Reps G R) (hu : R.card.Coprime m) :
    Reps G (R.image (· ^ m)) ∧ Set.InjOn (· ^ m) (R : Set B) := by
  let f : R → B ⧸ G := fun a => QuotientGroup.mk a.val
  have bij : Function.Bijective f := by
    constructor
    · intro a b he
      apply Subtype.ext
      exact (hr b).unique ⟨a.2,QuotientGroup.eq.mp he⟩
        ⟨b.2,by simp⟩
    · intro y
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective G y
      obtain ⟨a,ha,_⟩ := hr g
      exact ⟨⟨a,ha.1⟩,QuotientGroup.eq.mpr ha.2⟩
  have card : Nat.card (B ⧸ G) = R.card := by
    rw [Nat.card_congr (Equiv.ofBijective f bij).symm,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hc : (Nat.card (B ⧸ G)).Coprime m := by rwa [card]
  have finiteQ : Finite (B ⧸ G) := Finite.of_surjective f bij.2
  let e := (Equiv.ofBijective f bij).trans (powCoprime hc)
  have he (a : R) : e a = QuotientGroup.mk (a.val ^ m) :=
    (map_pow (QuotientGroup.mk' G) a.val m).symm
  constructor
  · intro g
    obtain ⟨a,ha⟩ := e.surjective (QuotientGroup.mk g)
    refine ⟨a.val ^ m,⟨mem_image_of_mem _ a.2,QuotientGroup.eq.mp ((he a).symm.trans ha)⟩,?_⟩
    rintro t ⟨ht,hg⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    have eq : (⟨b,hb⟩ : R) = a :=
      e.injective ((he _).trans ((QuotientGroup.eq.mpr hg).trans ha.symm))
    exact congrArg (fun r : R => r.val ^ m) eq
  · intro a ha b hb h
    have eq : (⟨a,ha⟩ : R) = ⟨b,hb⟩ := e.injective
      ((he _).trans ((congrArg (QuotientGroup.mk (s := G)) h).trans (he ⟨b,hb⟩).symm))
    exact congrArg Subtype.val eq

theorem pow_orbit_fixed [DecidableEq B] (hr : Reps G R) (hu : R.card.Coprime m)
    {x : V} (hx : ∀ g ∈ G, g^m • x - x ∈ nsmulRange m)
    (g : B) : g^m • orbit (R.image (· ^ m)) x - orbit (R.image (· ^ m)) x ∈ nsmulRange m := by
  rw [orbit,Finset.sum_image (pow_reps hr hu).2]
  let := DistribMulAction.compHom V (powMonoidHom m : B →* B)
  exact smul_sum_sub_sum_mem hr (x := x) hx g

theorem unit_mem {a : ℕ} (hu : a.Coprime m) (x : V) :
    a • x ∈ nsmulRange m ↔ x ∈ nsmulRange m := by
  refine ⟨fun hx => ?_,fun hx => AddSubgroup.nsmul_mem _ hx _⟩
  obtain ⟨u,v,e⟩ := hu.isCoprime
  have hm : m • x ∈ nsmulRange m := ⟨x,rfl⟩
  have h := add_mem (AddSubgroup.zsmul_mem _ hx u) (AddSubgroup.zsmul_mem _ hm v)
  rwa [← natCast_zsmul x a,← natCast_zsmul x m,← mul_smul,← mul_smul,← add_smul,e,one_smul] at h

private theorem linear_pow {D : Type*} [CommRing D] {a x : D}
    (hx : (1-a) * ((1-a)*x) = 0) (k : ℕ) : a^k*x = x - (k : D)*((1-a)*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih,Nat.cast_succ]
    linear_combination (k:D)*hx

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N d : ℕ}

variable (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)
local notation "π₀" => pointReduction H s
local notation "z" => MonoidAlgebra.of ℤ (Γ s)

/-- The inverse difference kills the raw leading term. -/
theorem raw_low (hp : p.Prime) (odd : 2 < p) {i : ι} (hi : i ∈ s) :
    π₀ (inverseStep H s i) * π₀ ((normProduct H s).coeff s.card) = 0 := by
  have h := mixed_bound (reducedNorm H s) (fun j => π₀ (inverseStep H s j)) (p-2) s {i}
    (singleton_subset_iff.mpr hi) (fun _ hj => reducedNorm_zero H s hj)
    (fun j hj => by rw [show 2+(p-2)=p by omega]; exact reducedNorm_step H s hp
                      ((singleton_subset_iff.mpr hi) hj))
  rw [prod_singleton,card_singleton] at h
  have e := X_pow_dvd_iff.mp h s.card (by omega)
  have pos := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  rw [sub_mul,coeff_sub,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),
    (product_first s (reducedNorm H s) (fun _ hj => reducedNorm_zero H s hj)).1 (s.card-1) (by omega),
    sub_zero] at e
  rw [normProduct_coeff]
  exact e

/-- At degree r+1 the conductor acts by translations, annihilated by p^N. -/
theorem raw_pow (hp : p.Prime) (odd : 2 < p) :
    ∀ g ∈ conductor H s, g^(p^N) • raw H s (s.card+1) - raw H s (s.card+1) ∈ nsmulRange (p^N) := by
  suffices gen : ∀ i ∈ s, (H.σ s i)^(p^N) • raw H s (s.card+1) - raw H s (s.card+1) ∈
      nsmulRange (p^N) by
    let := DistribMulAction.compHom (A s) (powMonoidHom (p^N) : Γ s →* Γ s)
    apply forall_mem_closure_smul_sub_mem (S := H.σ s '' (s : Set ι)) (x := raw H s (s.card+1))
    rintro _ ⟨i,hi,rfl⟩
    exact gen i hi
  intro i hi
  let x := (normProduct H s).coeff (s.card+1)
  let g := H.σ s i
  have e := mixed_norm H s hp odd {i} (singleton_subset_iff.mpr hi) (j := 0) (by omega)
  rw [Nat.add_zero,card_singleton,prod_singleton,map_mul] at e
  have hx : (1-π₀ (z g⁻¹)) * ((1-π₀ (z g⁻¹)) * π₀ x) = 0 := by
    rw [← map_one π₀,← map_sub]
    exact (congrArg (π₀ (inverseStep H s i) * ·) e).trans (raw_low H s hp odd hi)
  have ht : π₀ (z (g⁻¹ ^ (p^N)) * x - x) = 0 := by
    rw [map_sub,map_mul,map_pow,map_pow,linear_pow hx,pointReduction_char,zero_mul,sub_zero,sub_self]
  have hv : groupRingAct (Γ s) (A s) (z (g⁻¹ ^ (p^N)) * x - x) (H.y s) ∈
      nsmulRange (p^N) := Ideal.Quotient.eq_zero_iff_mem.mp ht
  rw [map_sub,LinearMap.sub_apply,map_mul,mul_apply_eq_comp,groupRingAct_of,inv_pow] at hv
  have h := smul_mem_nsmulRange (g^(p^N)) hv
  rw [smul_sub,smul_inv_smul] at h
  simpa only [neg_sub,g,x,raw] using neg_mem h


open scoped Classical

/-- The next coefficient after one transversal, chosen uniformly for every d ≤ N. -/
def powerTrace := orbit ((H.R s).image (· ^ (p^N))) (raw H s (s.card+1))

theorem powerTrace_fixed (hp : p.Prime) (odd : 2 < p) (hd : d ≤ N) (hs : s.Nonempty)
    (hu : (H.R s).card.Coprime p) (h : normPoint H s s.card ∈ nsmulRange (p^d))
    (g : Γ s) : g • powerTrace H s - powerTrace H s ∈ nsmulRange (p^d) := by
  have hr : Reps (conductor H s) (H.R s) := H.isTransversal s
  have hu' := (pow_reps hr (hu.pow_right N)).1
  have hi := (invariant_iff (changeReps H s hu') s hp odd hd hs).mpr (leading_reps H s hu' hd h)
  have eq : next (changeReps H s hu') s = powerTrace H s := by
    change orbit ((changeReps H s hu').R s) _ = _
    simp only [changeReps]
    rfl
  rw [eq] at hi
  obtain ⟨a,⟨ha,hg⟩,_⟩ := hu' g
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
  have h₁ := smul_mem_nsmulRange (b^(p^N)) (hi _ hg)
  rw [smul_sub,smul_smul,mul_inv_cancel_left] at h₁
  have h₂ := pow_orbit_fixed hr (hu.pow_right N) (raw_pow H s hp odd) b
  have hd₂ : b^(p^N) • powerTrace H s - powerTrace H s ∈ nsmulRange (p^d) := by
    obtain ⟨u,hu₀⟩ := h₂
    obtain ⟨c,hc⟩ := Nat.pow_dvd_pow p hd
    refine ⟨c • u,?_⟩
    rw [nsmulAddMonoidHom_apply,← mul_smul,← hc]
    exact hu₀
  simpa only [sub_add_sub_cancel] using add_mem h₁ hd₂

theorem powerTrace_compare (hp : p.Prime) (odd : 2 < p) (hd : d ≤ N) (hs : s.Nonempty)
    (hu : (H.R s).card.Coprime p) (h : normPoint H s s.card ∈ nsmulRange (p^d)) :
    twice H s - (H.R s).card • powerTrace H s ∈ nsmulRange (p^d) := by
  have hr : Reps (conductor H s) (H.R s) := H.isTransversal s
  have he : orbit (H.R s) (powerTrace H s) - twice H s ∈ nsmulRange (p^d) :=
    independent H s hp odd hd hs h (pow_reps hr (hu.pow_right N)).1 hr
  have hf : orbit (H.R s) (powerTrace H s) - (H.R s).card • powerTrace H s ∈ nsmulRange (p^d) := by
    rw [orbit,← Finset.sum_const,← Finset.sum_sub_distrib]
    exact AddSubgroup.sum_mem _ (fun g _ => powerTrace_fixed H s hp odd hd hs hu h g)
  simpa using sub_mem hf he

theorem powerTrace_iff (hp : p.Prime) (odd : 2 < p) (hd : d ≤ N) (hs : s.Nonempty)
    (hu : (H.R s).card.Coprime p) (h : normPoint H s s.card ∈ nsmulRange (p^d)) :
    twice H s ∈ nsmulRange (p^d) ↔ powerTrace H s ∈ nsmulRange (p^d) := by
  rw [range_lower (le_refl d) (powerTrace_compare H s hp odd hd hs hu h),unit_mem (hu.pow_right d)]

end SecondTrace
end TauTrack.Corners.InertTwists
