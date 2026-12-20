/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.FieldTheory.Galois.FixedField
public import TauTrack.Corners.InertTwists.RayJoint

/-!
# The number field fixed by the two possible residual actions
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

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open IntermediateField

variable {k : Type} [Field k] [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime]

/-- The inverse image in the absolute group of {1,ρ(τ)}.
We only take the residual representation, even at greater depth. -/
def twoActions (τ : AbsoluteGaloisGroup k)
    (ht : ∀ P : W.TorsionCoeff p, τ • τ • P = P) : Subgroup (AbsoluteGaloisGroup k) where
  carrier := {g | (∀ P : W.TorsionCoeff p, g • P = P) ∨ (∀ P : W.TorsionCoeff p, g • P = τ • P)}
  one_mem' := .inl (fun _ => one_smul _ _)
  mul_mem' := by
    rintro g h (hg|hg) (hh|hh)
    · exact .inl (fun x => by rw [mul_smul,hh,hg])
    · exact .inr (fun x => by rw [mul_smul,hh,hg])
    · exact .inr (fun x => by rw [mul_smul,hh,hg])
    · exact .inl (fun x => by rw [mul_smul,hh,hg,ht])
  inv_mem' := by
    rintro g (hg|hg)
    · exact .inl (fun x => by rw [inv_smul_eq_iff,hg])
    · exact .inr (fun x => by rw [inv_smul_eq_iff,hg,ht])

omit [NumberField k] in
theorem twoActions_open (τ : AbsoluteGaloisGroup k)
    (ht : ∀ P : W.TorsionCoeff p, τ • τ • P = P) :
    IsOpen (twoActions W τ ht : Set (AbsoluteGaloisGroup k)) := by
  have openSet (f : W.TorsionCoeff p → W.TorsionCoeff p) :
      IsOpen {g : AbsoluteGaloisGroup k | ∀ P, g • P = f P} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun P =>
      (isOpen_discrete {f P}).preimage (continuous_id.smul continuous_const)
  exact (openSet id).union (openSet (fun x => τ • x))

variable {K : Type} [Field K] [NumberField K] [Algebra k K] [IsGalois k K]
    (σ : K →ₐ[k] SeparableClosure k) {n : ℕ}

omit [W.IsElliptic] [IsGalois k K] in
theorem residual_involution (i : KolyvaginPlacePow K W p (n+1)) :
    let τ := absoluteGaloisGroupMap (sepLocalization σ i.v i.w)
      (frobLift (i.v.adicCompletion k))
    ∀ P : W.TorsionCoeff p, τ • τ • P = P := by
  intro τ x
  let j := i.toKolyvaginPlace (Nat.succ_pos n)
  apply torsionCoeffBaseChange_injective W (sepLocalization σ i.v i.w) p
  dsimp only [τ]
  rw [torsionCoeffBaseChange_smul,torsionCoeffBaseChange_smul]
  exact j.isKolyvagin.frob_sq _

omit [W.IsElliptic] [IsGalois k K] in
/-- Every element of the local decomposition group fixes the same
field. In particular it suffices to work with the residual two actions. -/
theorem local_twoActions (i : KolyvaginPlacePow K W p (n+1))
    (g : AbsoluteGaloisGroup (i.v.adicCompletion k)) :
    absoluteGaloisGroupMap (sepLocalization σ i.v i.w) g ∈
      twoActions W (absoluteGaloisGroupMap (sepLocalization σ i.v i.w)
        (frobLift (i.v.adicCompletion k))) (residual_involution W σ i) := by
  let j := i.ofLe (show 1 ≤ n+1 from Nat.succ_pos n)
  let V := i.v.adicCompletion k
  let U := i.w.adicCompletion K
  let t := localEmb i.v i.w
  let ι := sepLocalization σ i.v i.w
  have fix (a : AbsoluteGaloisGroup V) (ha : a ∈ t.fieldRange.fixingSubgroup) :
      ∀ P : W.TorsionCoeff p, absoluteGaloisGroupMap ι a • P = P := by
    obtain ⟨b,hb⟩ := (absoluteGaloisGroupEquivFixingSubgroup V U t).surjective ⟨a,ha⟩
    have hb' : (absoluteGaloisGroupEquivFixingSubgroup V U t b : AbsoluteGaloisGroup V) = a :=
      congrArg Subtype.val hb
    have h : ∀ P : ((W⁄V)⁄U).TorsionCoeff (p^1), b • P = P :=
      fun P => j.smul_torsionCoeff_eq_self P b
    rw [pow_one] at h
    rw [← hb']
    exact absoluteGaloisGroupMap_smul_eq_self W ι
      (coe_smul_eq_self_of_smul_eq_self t (W⁄V) p h)
  by_cases mem : g ∈ t.fieldRange.fixingSubgroup
  · exact .inl (fix g mem)
  have deg : Module.finrank V U = 2 := by
    rw [← ramificationIndex_mul_inertiaDegree,i.isKolyvagin.ramificationIndex_eq,
      i.isKolyvagin.inertiaDegree_eq,one_mul]
  have out := frobLift_not_mem_fixingSubgroup t (by rw [i.isKolyvagin.inertiaDegree_eq]; decide)
  right
  intro P
  have h := fix _ (inv_mul_mem_of_not_mem t deg mem out) P
  rw [map_mul,map_inv,mul_smul,inv_smul_eq_iff] at h
  exact h

end TauTrack.Corners.InertTwists
