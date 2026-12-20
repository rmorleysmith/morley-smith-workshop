/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TransferPoints
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Hub.ConductorTower
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.DescentConj
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.S73.ThreeSquaresMod8
import all TauTrack.Szpiro.ShaThree11
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Derivative
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.GenericPoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Units
import TauCeti.NumberTheory.NumberField.SUnits.LogEmbedding
import TauCeti.NumberTheory.NumberField.Units.Elimination.Basic
import TauCeti.NumberTheory.NumberField.Units.Elimination.GoldenRatio
import TauCeti.NumberTheory.NumberField.Units.Normalization
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Corestriction of elliptic torsion classes over an arbitrary number field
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

/-- Use the subgroup model for the extension. -/
def subgroupModel : H1 U V ≃+ HF :=
  explicitMap1Equiv _ _ _ _ (absoluteGaloisGroupEquivFixingSubgroup k F ψ)
    (torsionEquiv k F ψ W p) continuous_of_discreteTopology continuous_of_discreteTopology
    (torsionEquiv_smul k F ψ W p)

/-- Corestriction on H¹ with the actual base-changed curve as source. -/
def curveCor : HF →+ H1 G V :=
  (explicitCor1 G V U (isOpen_fixingSubgroup_fieldRange k F ψ)).comp
    (subgroupModel ψ W p).symm.toAddMonoidHom

theorem curveCor_apply (c : Z) :
    curveCor ψ W p (subgroupModel ψ W p (c : H1 U V)) =
      explicitCor1 G V U (isOpen_fixingSubgroup_fieldRange k F ψ) (c : H1 U V) := by
  simp [curveCor]

set_option maxHeartbeats 400000 in
omit [NumberField k] [NumberField F] in
theorem model_boundary {M : Type} [Field M] [Algebra F M]
    (r : SeparableClosure F →ₐ[F] SeparableClosure M) (c : Z) :
    (W⁄F).pointRes r (toPointH1 (W⁄F) p (subgroupModel ψ W p (c : H1 U V))) = 0 ↔
      groupCohomology.IsCoboundary₁ (fun h : AbsoluteGaloisGroup M =>
        (W⁄F).pointCoeffBaseChange r (pointEquiv k F ψ W
          (c.val (absoluteGaloisGroupEquivFixingSubgroup k F ψ (absoluteGaloisGroupMap r h))))) := by
  rw [subgroupModel,explicitMap1Equiv_apply]
  erw [explicitMap1_mk U V (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)
    (absoluteGaloisGroupEquivFixingSubgroup k F ψ)
    (torsionEquiv k F ψ W p).toAddMonoidHom continuous_of_discreteTopology
    (torsionEquiv_smul k F ψ W p) c]
  rw [point_boundary]
  apply iff_of_eq
  apply congrArg groupCohomology.IsCoboundary₁
  funext h
  exact congrArg ((W⁄F).pointCoeffBaseChange r)
    (coe_torsionEquiv k F ψ W p (c.val (absoluteGaloisGroupEquivFixingSubgroup k F ψ
      (absoluteGaloisGroupMap r h))))

/-- Normalize the representative of the identity coset for the
single surviving summand. -/
def transferRep {A : Type} [Group A] (D : Subgroup A) (i : A ⧸ D) : A :=
  if i = QuotientGroup.mk (1 : A) then 1 else Quotient.out i

theorem transferRep_mk {A : Type} [Group A] (D : Subgroup A) (i : A ⧸ D) :
    (QuotientGroup.mk (transferRep D i) : A ⧸ D) = i := by
  unfold transferRep
  split
  · exact ‹i = _›.symm
  exact Quotient.out_eq i

theorem transferRep_one {A : Type} [Group A] (D : Subgroup A) :
    transferRep D (QuotientGroup.mk (1 : A)) = 1 := by simp [transferRep]

theorem cor_boundary {L : Type} [Field L] [Algebra k L]
    (ι : SeparableClosure k →ₐ[k] SeparableClosure L) (c : Z) :
    W.pointRes ι (toPointH1 W p (curveCor ψ W p (subgroupModel ψ W p (c : H1 U V)))) = 0 ↔
      groupCohomology.IsCoboundary₁ (fun g : AbsoluteGaloisGroup L =>
        W.pointCoeffBaseChange ι (cochainsCor1 G V U (transferRep U) (transferRep_mk U) c.val
          (absoluteGaloisGroupMap ι g))) := by
  rw [curveCor_apply,explicitCor1_eq_transversal G V U (transferRep U) (transferRep_mk U),
    explicitCor1Transversal_mk,point_boundary]
  rfl

end TauTrack.Corners.InertTwists
