/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TransferLocal

/-!
# Corestriction of relaxed Selmer classes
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

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 6000
set_option quotPrecheck false

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (ψ : F →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) (p : ℕ)

local notation "G" => AbsoluteGaloisGroup k
local notation "U" => ψ.fieldRange.fixingSubgroup
local notation "V" => W.TorsionCoeff p
local notation "Z" => Z1 U V
local notation "HF" => H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)

open private zero_of_coprime from TauTrack.Corners.InertTwists.FixedSelmer

/-- For odd coefficients corestriction preserves the relaxed Selmer
condition after projecting the exceptional set. -/
theorem curveCor_away (odd : Odd p) (y : HF)
    {B : Set (HeightOneSpectrum (𝓞 F))} {A : Set (HeightOneSpectrum (𝓞 k))}
    (hy : IsSelmerAway (W⁄F) p B y) (sub : ∀ w ∈ B, w.under (𝓞 k) ∈ A) :
    IsSelmerAway W p A (curveCor ψ W p y) := by
  rintro (v|v) hv
  · apply curveCor_local ψ W p v y
    intro w hw
    apply hy
    rintro ⟨u,hu,e⟩
    have eq : u = w := Sum.inl.inj e
    subst u
    exact hv ⟨_,sub w hu,congrArg Sum.inl hw⟩
  have hk : p • curveCor ψ W p y = 0 :=
    nsmul_H1_eq_zero (fun z : W.TorsionCoeff p => AddSubgroup.torsionBy.nsmul z) _
  apply zero_of_coprime (Nat.coprime_two_left.mpr odd) (two_nsmul_H1_eq_zero_completion v _)
  unfold toPointH1
  rw [← map_nsmul,← map_nsmul,hk,map_zero,map_zero]

variable (v : HeightOneSpectrum (𝓞 k))
    (ι : SeparableClosure k →ₐ[k] SeparableClosure (v.adicCompletion k))
    (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (d : w.adicCompletion F →ₐ[v.adicCompletion k] v.adicCompletion k)
    (hd : ∀ x, ι (ψ x) = algebraMap _ (SeparableClosure (v.adicCompletion k))
      (d (algebraMap F (w.adicCompletion F) x)))

include hd in
/-- Transfer detects singularity if w is the only allowed exception
over v and the chosen embedding realizes local degree one. -/
theorem curveCor_singular (y : HF) {B : Set (HeightOneSpectrum (𝓞 F))}
    (hy : IsSelmerAway (W⁄F) p B y)
    (unique : ∀ u ∈ B, u.under (𝓞 k) = v → u = w)
    (sing : siteLoc (W⁄F) p w y ∉ siteKummer (W⁄F) p w) :
    siteLoc W p v (curveCor ψ W p y) ∉ siteKummer W p v := by
  rw [mem_siteKummer_iff] at sing ⊢
  rw [curveCor_single ψ W p v ι w d hd y]
  · exact sing
  intro u hu ne
  apply hy
  rintro ⟨a,ha,e⟩
  have eq : a = u := Sum.inl.inj e
  subst a
  exact ne (unique u ha hu)

end TauTrack.Corners.InertTwists
