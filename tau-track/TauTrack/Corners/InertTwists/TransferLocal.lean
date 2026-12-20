/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TransferPlace
public import TauTrack.Corners.InertTwists.TransferLift
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic

/-!
# Preservation and reflection of the local point condition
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

variable (v : HeightOneSpectrum (𝓞 k))
    (ι : SeparableClosure k →ₐ[k] SeparableClosure (v.adicCompletion k))
local notation "L" => v.adicCompletion k
local notation "H" => AbsoluteGaloisGroup L
local notation "φ" => (absoluteGaloisGroupMap ι).toMonoidHom
local notation "f" => (W.pointCoeffBaseChange ι).comp (W.torsionCoeffIncl p).toAddMonoidHom

/-- Every term has a local origin if every place over v satisfies
the local point condition. -/
theorem curveCor_local (y : HF)
    (ok : ∀ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 k) = v →
      (W⁄F).pointRes (placeEmb (Sum.inl w)) (toPointH1 (W⁄F) p y) = 0) :
    W.pointRes (placeEmb (Sum.inl v)) (toPointH1 W p (curveCor ψ W p y)) = 0 := by
  obtain ⟨a,rfl⟩ := (subgroupModel ψ W p).surjective y
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective a
  let ι := localization v
  rw [pointRes_eq_pointRes W _ ι,cor_boundary]
  refine transfer_zero (absoluteGaloisGroupMap ι).toMonoidHom
    ((W.pointCoeffBaseChange ι).comp (W.torsionCoeffIncl p).toAddMonoidHom)
    c.val (transferRep U) (transferRep_mk U) (mem_Z1_iff.mp c.property).2
    (point_local_smul W p v ι) ?_
  intro i
  let t := transferRep U i
  obtain ⟨w,hw,e,he⟩ := exists_algHom_adicCompletion_eq F v ((ι.comp t.toAlgHom).comp ψ)
  exact (origin_iff_point ψ W p v ι w e t he c).mpr
    (ok w (HeightOneSpectrum.under_eq_iff_liesOver.mpr hw))

variable (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (d : w.adicCompletion F →ₐ[v.adicCompletion k] v.adicCompletion k)
    (hd : ∀ x, ι (ψ x) = algebraMap _ (SeparableClosure (v.adicCompletion k))
      (d (algebraMap F (w.adicCompletion F) x)))

include hd in
/-- A single degree-one lift controls the condition downstairs when
every other lift satisfies it. The other localizations can be nonzero. -/
theorem curveCor_single (y : HF)
    (other : ∀ u : HeightOneSpectrum (𝓞 F), u.under (𝓞 k) = v → u ≠ w →
      (W⁄F).pointRes (placeEmb (Sum.inl u)) (toPointH1 (W⁄F) p y) = 0) :
    W.pointRes (placeEmb (Sum.inl v)) (toPointH1 W p (curveCor ψ W p y)) = 0 ↔
      (W⁄F).pointRes (placeEmb (Sum.inl w)) (toPointH1 (W⁄F) p y) = 0 := by
  obtain ⟨a,rfl⟩ := (subgroupModel ψ W p).surjective y
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective a
  let i₀ : G ⧸ U := QuotientGroup.mk (1 : G)
  have fix (g : H) : φ g • i₀ = i₀ := by
    change (QuotientGroup.mk (φ g * 1) : G ⧸ U) = QuotientGroup.mk (1 : G)
    symm
    rw [QuotientGroup.eq,mul_one,inv_one,one_mul]
    exact lift_fixed ψ v ι w d hd g
  have all (i : G ⧸ U) (hi : i ≠ i₀) : HasOrigin φ f c.val (transferRep U i) := by
    have hn : transferRep U i ∉ U := by
      intro h
      apply hi
      rw [← transferRep_mk U i]
      exact QuotientGroup.eq.mpr (by simpa using ψ.fieldRange.fixingSubgroup.inv_mem h)
    obtain ⟨u,hu,e,ne,he⟩ := lift_other ψ v ι w d hd _ hn
    exact (origin_iff_point ψ W p v ι u e _ he c).mpr
      (other u (HeightOneSpectrum.under_eq_iff_liesOver.mpr hu) ne)
  rw [pointRes_eq_pointRes W _ ι,cor_boundary]
  refine (transfer_single φ f c.val (transferRep U) (transferRep_mk U)
    (mem_Z1_iff.mp c.property).2 (point_local_smul W p v ι) i₀ fix all).trans ?_
  unfold i₀
  rw [transferRep_one]
  exact origin_iff_point ψ W p v ι w ((Algebra.ofId L (SeparableClosure L)).comp d) 1 hd c

end TauTrack.Corners.InertTwists
