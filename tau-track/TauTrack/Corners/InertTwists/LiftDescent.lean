/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LiftChoice
public import TauTrack.Corners.InertTwists.LiftReduce

/-!
# A finite descent using detecting primes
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
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)

local notation "H" => UpperH K W p m
variable {F : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {t i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m}

attribute [local instance] strict_finite

omit [IsTotallyComplex K] in
theorem LiftPair.shrinks (h : LiftPair σ t F i j y z d) :
    Nat.card (strictGroup σ (insert j (insert i F)) 1) < Nat.card (strictGroup σ F 1) := by
  let A := strictGroup σ (insert j (insert i F)) 1
  let G := strictGroup σ F 1
  let := Fintype.ofFinite A
  let := Fintype.ofFinite G
  have sub : A ≤ G := fun _ hv => ⟨hv.1,hv.2.1,fun r hr =>
    hv.2.2 r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))⟩
  change Nat.card A < Nat.card G
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective _ (AddSubgroup.inclusion_injective sub)
  intro sur
  obtain ⟨u,hu⟩ := sur ⟨_,h.left.strict⟩
  have val : u.val = p • y := congrArg Subtype.val hu
  have hz := u.property.2.2 j (Finset.mem_insert_self _ _)
  rw [val] at hz
  have := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)).mpr hz
  exact h.pos.ne' (h.ji.symm.trans this)

/-- At every stage, clearing the readings keeps the test class nonzero
at t, while strictly reducing the size of the strict fixed group. -/
theorem no_lift_family (hB : B.Finite) (he : ordExp p (κ ∅) = 1)
    (hx : FixedProbe σ t F x) (fam : LiftFamily σ t F (κ ∅)) : False := by
  suffices ∀ n : ℕ, ∀ (A : Finset P) (v : H), Nat.card (strictGroup σ A 1) = n →
      FixedProbe σ t A v → LiftFamily σ t A (κ ∅) → False from this _ F x rfl hx fam
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A v card probe family
    obtain ⟨i,j,y,z,d,pair,ex,next⟩ := lift_choice pts h2 hρ hB he probe family
    obtain ⟨u,pu⟩ := pair.probe (hK := hK) h2 (good := good) probe ex
    refine ih _ (pair.shrinks.trans_eq card) _ _ rfl pu ?_
    intro r hr det
    obtain ⟨w,hw,ew⟩ := next r (by simp only [Finset.mem_insert] at hr ⊢; tauto) det
    exact pair.next (hK := hK) h2 (good := good) (by simp only [Finset.mem_insert] at hr ⊢; tauto) hw ew

end TauTrack.Corners.InertTwists
