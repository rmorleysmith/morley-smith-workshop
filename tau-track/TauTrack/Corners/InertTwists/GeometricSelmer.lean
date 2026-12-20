/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.BipartiteDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Sha
import all Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.ClassFieldTheory.Formation.Conjugation
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauTrack.Corners.InertTwists.BipartiteDescent
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.ConjugationAction
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.S54.Gauss32
import all TauTrack.S56.Sha27ThreeMuLocal
import all TauTrack.Szpiro.SelmerDual11
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso

/-!
# From geometric isomorphisms to quadratic Selmer transport

Restriction of a curve morphism to torsion commutes with the coefficient
inclusion. Local triviality follows by functoriality of the point cohomology
map at every place. The dual provides an inverse at degree one.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Isogeny TauCeti.ContCohomology
open TauTrack.Kolyvagin NumberField
open scoped Classical NumberField

noncomputable section

namespace TauTrack.Corners.InertTwists

set_option maxHeartbeats 1000000

namespace Geometric

variable {K : Type} [Field K] [NumberField K]
    {V W : WeierstrassCurve K} [V.IsElliptic] [W.IsElliptic]

/-- Restrict a morphism over K to m-torsion over the separable closure. -/
def torsion (f : Hom V.toAffine W.toAffine) (m : ℕ) :
    V.TorsionCoeff m →+[AbsoluteGaloisGroup K] W.TorsionCoeff m where
  toFun P := ⟨f.pointCoeffMap P.val, AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P.val Q.val)
  map_smul' g P := Subtype.ext (f.pointCoeffMap.map_smul g P.val)

/-- Every local condition is preserved since the class in point cohomology
is obtained by applying the morphism to an everywhere locally trivial class. -/
@[no_expose] def selmer (f : Hom V.toAffine W.toAffine) (m : ℕ) :
    V.selmerGroup (placeEmb (K := K)) m →+ W.selmerGroup (placeEmb (K := K)) m :=
  (explicitCoeff1 _ _ (torsion f m) continuous_of_discreteTopology).restrict
    (by
      intro c h
      have hc := (V.mem_selmerGroup_iff _ m).mp h
      apply (W.mem_selmerGroup_iff _ m).mpr
      have hh := f.pointH1Map_mem_shafarevichTateGroup _ hc
      rw [Hom.pointH1Map_def, ← AddMonoidHom.comp_apply, ← explicitCoeff1_comp] at hh
      rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
      exact hh)

theorem selmer_inv (f : Hom V.toAffine W.toAffine) (u : Hom W.toAffine V.toAffine)
    (h : u.comp f = Hom.id V.toAffine) (m : ℕ)
    (x : V.selmerGroup (placeEmb (K := K)) m) : selmer u m (selmer f m x) = x := by
  apply Subtype.ext
  change explicitCoeff1 _ _ (torsion u m) continuous_of_discreteTopology (explicitCoeff1 _ _ (torsion f m) continuous_of_discreteTopology x.val) = x.val
  have id : (torsion u m).comp (torsion f m) = DistribMulActionHom.id _ := by
    ext P
    change u.pointCoeffMap (f.pointCoeffMap P.val) = P.val
    rw [← DistribMulActionHom.comp_apply, ← Hom.pointCoeffMap_comp, h, Hom.pointCoeffMap_id]
    rfl
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  simp only [id, explicitCoeff1_id, AddMonoidHom.id_apply]

def selmerEquiv (f : Hom V.toAffine W.toAffine) (hf : f.degree = 1) (m : ℕ) :
    V.selmerGroup (placeEmb (K := K)) m ≃+ W.selmerGroup (placeEmb (K := K)) m where
  __ := selmer f m
  invFun := selmer f.dual m
  left_inv := selmer_inv _ _ (by rw [Hom.dual_comp_self,hf,one_smul]) m
  right_inv := selmer_inv _ _ (by rw [Hom.comp_dual_self,hf,one_smul]) m

end Geometric


variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

namespace Geometric

/-- Geometric points over the two separable closures, identified by σ. -/
def points (σ : K →ₐ[ℚ] SeparableClosure ℚ) (E : WeierstrassCurve ℚ) :
    E.PointCoeff ≃+ (E⁄K).PointCoeff :=
  AddEquiv.ofBijective (E.pointCoeffBaseChange (sepEquiv ℚ K σ).toAlgHom)
    (E.pointCoeffBaseChange_bijective (sepEquiv ℚ K σ).bijective)

/-- The sign condition is imposed on points, independently of m. -/
def Anti (σ : K →ₐ[ℚ] SeparableClosure ℚ) (g : AbsoluteGaloisGroup ℚ)
    (f : Hom (E⁄K).toAffine (W⁄K).toAffine) : Prop :=
  ∀ P, conjCoeff (points σ W) g (f.pointCoeffMap P) =
    - f.pointCoeffMap (conjCoeff (points σ E) g P)

omit [IsGalois ℚ K] [E.IsElliptic] in
private theorem coe_conj (σ : K →ₐ[ℚ] SeparableClosure ℚ) (g : AbsoluteGaloisGroup ℚ)
    (m : ℕ) (P : (E⁄K).TorsionCoeff m) :
    (conjCoeff (torsionEquiv ℚ K σ E m) g P).val = conjCoeff (points σ E) g P.val := by
  obtain ⟨x,rfl⟩ := (torsionEquiv ℚ K σ E m).surjective P
  rw [conjCoeff_apply,AddEquiv.symm_apply_apply,conjCoeff_apply]
  change points σ E (g • x.val) = points σ E (g • (points σ E).symm (points σ E x.val))
  rw [AddEquiv.symm_apply_apply]

omit [IsGalois ℚ K] in
theorem anti_torsion {f : Hom (E⁄K).toAffine (W⁄K).toAffine} (h : Anti σ g f)
    (m : ℕ) (P : (E⁄K).TorsionCoeff m) :
    conjCoeff (torsionEquiv ℚ K σ W m) g (torsion f m P) =
      - torsion f m (conjCoeff (torsionEquiv ℚ K σ E m) g P) := by
  apply Subtype.ext
  rw [coe_conj]
  change _ = - f.pointCoeffMap (conjCoeff (torsionEquiv ℚ K σ E m) g P).val
  rw [coe_conj]
  exact h P.val

theorem anti_cohomology {f : Hom (E⁄K).toAffine (W⁄K).toAffine} (h : Anti σ g f)
    (m : ℕ) (x : H1 (AbsoluteGaloisGroup K) ((E⁄K).TorsionCoeff m)) :
    galoisConj ℚ K σ W m g (explicitCoeff1 _ _ (torsion f m) continuous_of_discreteTopology x) =
      -explicitCoeff1 _ _ (torsion f m) continuous_of_discreteTopology (galoisConj ℚ K σ E m g x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    unfold TauTrack.Kolyvagin.galoisConj conj1
    rw [explicitCoeff1_mk,explicitMap1_mk,explicitMap1_mk,explicitCoeff1_mk,← QuotientAddGroup.mk_neg]
    congr 1
    ext a
    exact congrArg Subtype.val (anti_torsion h m _)

end Geometric

/-- The conjugate of a degree-one geometric map acts by the opposite
sign on all Selmer groups. No hypotheses on reciprocity or BSD enter. -/
@[no_expose] def SelmerTwist.ofDegreeOne [IsTotallyComplex K] (f : Hom (E⁄K).toAffine (W⁄K).toAffine)
    (hf : f.degree = 1) (h : Geometric.Anti σ g f) (m : ℕ) : SelmerTwist σ g E W m where
  equiv := Geometric.selmerEquiv f hf m
  sign s := Geometric.anti_cohomology h m s.val

end TauTrack.Corners.InertTwists
