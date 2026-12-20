/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TransferTrace
public import TauTrack.Corners.InertTwists.TransferClass
public import TauTrack.Corners.InertTwists.TransferSquare
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.CategoryTheory.Monoidal.CommGrp_
import all Mathlib.CategoryTheory.Monoidal.Grp
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.GroupTheory.Abelianization.Transfer
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import all TauTrack.Corners.InertTwists.TransferClass
import all TauTrack.Corners.InertTwists.TransferPoints
import all TauTrack.Corners.InertTwists.TransferTrace
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.DescentConj
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.Siegel.PlusSpaceLevelFour
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FixingSubgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Points
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Global.Places.Height
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Unramified.Section.Idempotent

/-!
# Point conditions are the stabilizer conditions in the transfer sum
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

theorem point_local_smul (g : H) (x : V) : f (φ g • x) = g • f x :=
  W.pointCoeffBaseChange_smul ι g x

variable (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (φw : w.adicCompletion F →ₐ[v.adicCompletion k] SeparableClosure (v.adicCompletion k))
    (t : AbsoluteGaloisGroup k)
    (ext : ∀ x, ι (t (ψ x)) = φw (algebraMap F (w.adicCompletion F) x))
local notation "M" => w.adicCompletion F

include ext in
/-- The local point killing the class over F_w gives the origin on
the stabilizer of tU, and conversely. -/
theorem origin_iff_point (c : Z) :
    HasOrigin φ f c.val t ↔
    (W⁄F).pointRes (placeEmb (Sum.inl w))
      (toPointH1 (W⁄F) p (subgroupModel ψ W p (c : H1 U V))) = 0 := by
  obtain ⟨r,sq⟩ := local_square ψ v ι w φw t ext
  let ρ := absoluteGaloisGroupEquivFixingSubgroup L M φw
  let ρ₀ := absoluteGaloisGroupEquivFixingSubgroup k F ψ
  let e := local_points φw (W⁄L) (baseChange_square (k := L) (F₀ := F) (F := M) W)
  have grp (h : AbsoluteGaloisGroup M) :
      t⁻¹ * φ (ρ h : H) * t = (ρ₀ (absoluteGaloisGroupMap r h) : G) :=
    (absoluteGaloisGroupMap_comp ι t (ρ h : H)).symm.trans
      (absoluteGaloisGroupMap_ι_eq ψ φw r (ι.comp t.toAlgHom) sq h)
  have step (b : (W⁄L).PointCoeff) (h : AbsoluteGaloisGroup M)
      (hg : t⁻¹ * φ (ρ h : H) * t ∈ U) :
      (ρ h : H) • b - b = f (t • c.val ⟨_,hg⟩) ↔
      h • e b - e b = (W⁄F).pointCoeffBaseChange r (pointEquiv k F ψ W
        (c.val (ρ₀ (absoluteGaloisGroupMap r h)))) := by
    have he : e ((ρ h : H) • b) = h • e b := local_points_smul φw (W⁄L) _ h b
    have eq : (⟨_,hg⟩ : U) = ρ₀ (absoluteGaloisGroupMap r h) := Subtype.ext (grp h)
    rw [← e.injective.eq_iff,map_sub,he,eq]
    have compat := point_square ψ φw r (ι.comp t.toAlgHom) sq W
      (c.val (ρ₀ (absoluteGaloisGroupMap r h)))
    rw [pointCoeffBaseChange_comp] at compat
    rw [compat]
    rfl
  rw [pointRes_eq_pointRes _ _ r,model_boundary]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨e b,fun h => ?_⟩
    have hg : t⁻¹ * φ (ρ h : H) * t ∈ U :=
      (local_stabilizer ψ v ι w φw t ext _).mpr (ρ h).property
    exact (step b h hg).mp (hb _ hg)
  rintro ⟨a,ha⟩
  obtain ⟨b,rfl⟩ := e.surjective a
  refine ⟨b,fun g hg => ?_⟩
  obtain ⟨h,hh⟩ := ρ.surjective ⟨g,(local_stabilizer ψ v ι w φw t ext g).mp hg⟩
  have eq : (ρ h : H) = g := congrArg Subtype.val hh
  subst g
  exact (step b h hg).mpr (ha h)

end TauTrack.Corners.InertTwists
