/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.JointSteps

/-!
# Counting both signs in the quadratic Selmer group
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "c₀" => invFactorExp p G₀
local notation "D₀" => peakDefect (m := m) pts h2 hρ
local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
local notation "c₁" => invFactorExp p G₁

open TauCeti.AddCommGroup

set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

include hK h2 in
/-- The two unnormalized projectors are injective together at odd p.
Compare FixedSelmer and SelmerRestriction for the coprimality argument. -/
theorem signed_size :
    Nat.card S = p^(lenExp p G₀ + lenExp p G₁) := by
  obtain ⟨τ,sq,ht,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  let c := galoisConj ℚ K σ W (p^(m+1)) τ
  have cc (x : UpperH K W p m) : c (c x) = x :=
    galoisConj_galoisConj ℚ K σ W _ (by rw [sq]; exact one_mem _) _
  have lift (g : AbsoluteGaloisGroup ℚ) (hg : g ∉ σ.fieldRange.fixingSubgroup)
      (x : UpperH K W p m) : galoisConj ℚ K σ W (p^(m+1)) g x = c x :=
    galoisConj_eq_of_inv_mul_mem ℚ K σ W _ (inv_mul_mem_of_not_mem σ hK hg ht) x
  have mem (x : S) : c x.val ∈ S := galoisConj_mem_selmerGroup σ W _ τ x.property
  have twice {x y : UpperH K W p m} (eq : x+x = y+y) : x = y := by
    have hz : 2 • (x-y) = 0 := by rw [two_nsmul,sub_add_sub_comm,eq,sub_self]
    have hc := (Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)).pow_right (m+1)
    have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hz)
      (addOrderOf_dvd_of_nsmul_eq_zero
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (x-y)))
    rw [hc,Nat.dvd_one,AddMonoid.addOrderOf_eq_one_iff] at hd
    exact sub_eq_zero.mp hd
  let f : S → G₀ × G₁ := fun x =>
    (⟨x.val + c x.val,AddSubgroup.add_mem _ x.property (mem x),
      fun g hg => by rw [lift g hg,map_add,cc,one_zsmul]; exact add_comm _ _,by simp⟩,
     ⟨x.val - c x.val,AddSubgroup.sub_mem _ x.property (mem x),
      fun g hg => by rw [lift g hg,map_sub,cc,neg_one_zsmul,neg_sub],by simp⟩)
  let g : G₀ × G₁ → S := fun x =>
    ⟨x.1.val+x.2.val,AddSubgroup.add_mem _ x.1.property.1 x.2.property.1⟩
  have gf (x : S) : (g (f x)).val = x.val+x.val := by
    change x.val + c x.val + (x.val - c x.val) = _
    abel
  have fi : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (twice (by rw [← gf,← gf,eq]))
  have gi : Function.Injective g := by
    intro x y eq
    have h : x.1.val+x.2.val = y.1.val+y.2.val := congrArg Subtype.val eq
    have hc := congrArg (galoisConj ℚ K σ W (p^(m+1)) τ) h
    rw [map_add,map_add,x.1.property.2.1 τ ht,x.2.property.2.1 τ ht,
      y.1.property.2.1 τ ht,y.2.property.2.1 τ ht,one_zsmul,one_zsmul,
      neg_one_zsmul,neg_one_zsmul] at hc
    have e : x.1.val = y.1.val := twice (by
      calc
        _ = (x.1.val+x.2.val)+(x.1.val + -x.2.val) := by abel
        _ = _ := by rw [h,hc]; abel)
    rw [e] at h
    exact Prod.ext (Subtype.ext e) (Subtype.ext (add_left_cancel h))
  have : Finite S := (W⁄K).finite_selmerGroup_place _ _
  have eq : Nat.card S = Nat.card (G₀ × G₁) :=
    le_antisymm (Nat.card_le_card_of_injective f fi) (Nat.card_le_card_of_injective g gi)
  rw [eq,Nat.card_prod,pow_add p (lenExp p G₀) (lenExp p G₁),
    natCard_eq_pow_lenExp (p := p) (N := m+1) G₀ (fun x => strict_kill x),
    natCard_eq_pow_lenExp (p := p) (N := m+1) G₁ (fun x => strict_kill x)]

end TauTrack.Corners.InertTwists
