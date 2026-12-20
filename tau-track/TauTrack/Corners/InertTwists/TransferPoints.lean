/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayOrigin
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.DescentConj
import all TauTrack.Kolyvagin.SelmerSystem
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.InvariantDivisibility
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.QuasiFinite.ZariskisMainTheorem

/-!
# Local point coboundaries and the square of base changes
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

open groupCohomology

/-- Read the local point condition directly on a torsion cocycle.
The embedding may be chosen separately for each use of the criterion. -/
theorem point_boundary {k L : Type} [Field k] [Field L] [Algebra k L]
    (W : WeierstrassCurve k) (p : ℕ) (ι : SeparableClosure k →ₐ[k] SeparableClosure L)
    (c : Z1 (AbsoluteGaloisGroup k) (W.TorsionCoeff p)) :
    W.pointRes ι (toPointH1 W p (c : H1 _ _)) = 0 ↔
      IsCoboundary₁ (fun h : AbsoluteGaloisGroup L =>
        W.pointCoeffBaseChange ι (c.val (absoluteGaloisGroupMap ι h))) := by
  rw [toPointH1,explicitCoeff1_mk,pointRes_eq_explicitMap1,explicitMap1_mk,
    H1pi_eq_zero_iff,mem_B1_iff]
  rfl

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
    (σ : L →ₐ[k] SeparableClosure k) (E : WeierstrassCurve k) {E' : WeierstrassCurve L}
    (he : E⁄L = E')

def local_points : E.PointCoeff ≃+ E'.PointCoeff :=
  (pointEquiv k L σ E).trans (AddEquiv.cast (M := PointCoeff) he)

theorem local_points_smul (g : AbsoluteGaloisGroup L) (x : E.PointCoeff) :
    local_points σ E he (absoluteGaloisGroupEquivFixingSubgroup k L σ g • x) =
      g • local_points σ E he x := by
  subst E'
  exact pointEquiv_smul k L σ E g x

end

variable {k F L M : Type} [Field k] [Field F] [Field L] [Field M]
    [Algebra k F] [Algebra k L] [Algebra L M] [Algebra F M] [Algebra k M]
    [IsScalarTower k F M] [IsScalarTower k L M]
    (ψ : F →ₐ[k] SeparableClosure k) (σ : M →ₐ[L] SeparableClosure L)
    (r : SeparableClosure F →ₐ[F] SeparableClosure M)
    (ι : SeparableClosure k →ₐ[k] SeparableClosure L)
    (eq : ∀ x, sepEquiv L M σ (ι x) = r (sepEquiv k F ψ x))

include eq in
/-- The point version of Kolyvagin.torsionCoeffBaseChange_torsionEquiv.
This also transports points trivializing the cocycle outside the torsion. -/
theorem point_square (W : WeierstrassCurve k) (P : W.PointCoeff) :
    (W⁄F).pointCoeffBaseChange r (pointEquiv k F ψ W P) =
      local_points σ (W⁄L) (baseChange_square (k := L) (F₀ := F) (F := M) W)
        (W.pointCoeffBaseChange ι P) := by
  let τ := compSeparableClosure
    (sepEquiv k F ψ : SeparableClosure k →ₐ[k] SeparableClosure F) r
  have hA := W.pointCoeffBaseChange_pointCoeffBaseChange
    (sepEquiv k F ψ : SeparableClosure k →ₐ[k] SeparableClosure F) r τ (fun _ => rfl) P
  have hB := W.pointCoeffBaseChange_pointCoeffBaseChange ι
    (sepEquiv L M σ : SeparableClosure L →ₐ[L] SeparableClosure M) τ (fun x => (eq x).symm) P
  change (W⁄F).pointCoeffBaseChange r (W.pointCoeffBaseChange _ P) =
    AddEquiv.cast (M := PointCoeff) (baseChange_square (k := L) (F₀ := F) (F := M) W)
      ((W⁄L).pointCoeffBaseChange _ (W.pointCoeffBaseChange ι P))
  rw [hA,hB,addEquivCast_addEquivCast]

end TauTrack.Corners.InertTwists
