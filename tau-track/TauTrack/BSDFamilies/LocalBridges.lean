/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDFamilies.Definitions
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.NumberTheory.LSeries.Continuation
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import all TauCeti.RingTheory.Localization.AtPrime.FractionRing

/-!
# Comparisons using Tau Ceti alone

The discrete coefficient module is compared on torsion before transporting the residual
image hypothesis. All other comparisons here are independent of the four families.
-/

public section
noncomputable section
namespace BSDFamilies.Bridge

open WeierstrassCurve IsLocalRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime]

omit [E.IsElliptic] in
/-- The five coefficients coincide with those of Tau Ceti’s quadratic algebra twist. -/
theorem twist_eq (t n : ℚ) : twist E t n = E.quadraticTwistOf t n := by rfl

/-- Semistability can be checked on the localizations at all finite places. -/
theorem semistable_iff : Semistable E ↔ IsSemistable ℤ E := by
  rw [isSemistable_iff]
  rfl

/-- The extended valuation of the minimal discriminant is finite for an elliptic curve. -/
theorem discVal_eq : minimalDiscVal E p = E.localMinimalDiscriminantValuation (localRing p) := by
  have h := E.localMinimalDiscriminantValuation_eq_addVal (localRing p)
  simpa only [minimalDiscVal, ENat.toNat_natCast] using (congrArg ENat.toNat h).symm

omit [E.IsElliptic] in
/-- The explicit affine count plus infinity gives the trace, including on bad fibres. -/
theorem ap_eq_frobeniusTrace [Finite (ResidueField (localRing p))] :
    ap E p = ((E.minimal (localRing p)).reduction (localRing p)).frobeniusTrace := by
  rw [frobeniusTrace_def, pointCount_def]
  rfl

omit [E.IsElliptic] in
/-- On the whole plane only analyticity, the abscissa witness and agreement remain. -/
theorem entire_iff (F : ℂ → ℂ) :
    Entire E F ↔ LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ := by
  constructor
  · rintro ⟨a, ⟨s,h⟩, e⟩
    exact ⟨isOpen_univ, isPreconnected_univ, a, ⟨s, Set.mem_univ s, h⟩, fun {s} _ hs => e s hs⟩
  · rintro ⟨_, _, a, ⟨s,_,h⟩, e⟩
    exact ⟨a, ⟨s,h⟩, fun s hs => e (Set.mem_univ s) hs⟩

/-- Mordell–Weil supplies the witness required by the regulator. -/
theorem finite_free_quotient :
    Module.Finite ℤ (E.toAffine.Point ⧸ Submodule.torsion ℤ E.toAffine.Point) := by infer_instance

open scoped Classical in
/-- Restrict the discrete-coefficient equivalence to the subgroup killed by p. -/
def torsionEquiv : torsionPoints E p ≃+ E.TorsionCoeff p where
  toFun P := ⟨E.pointCoeffEquiv P.val, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero]⟩
  invFun P := ⟨E.pointCoeffEquiv.symm P.val, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero]⟩
  left_inv P := Subtype.ext (E.pointCoeffEquiv.symm_apply_apply _)
  right_inv P := Subtype.ext (E.pointCoeffEquiv.apply_symm_apply _)
  map_add' P Q := Subtype.ext (E.pointCoeffEquiv.map_add _ _)

open scoped Classical in
omit [E.IsElliptic] [Fact p.Prime] in
/-- Conjugation by the restricted equivalence transports every automorphism and its witness. -/
theorem rho_iff_coeff : RhoBarSurjective E p ↔
    ∀ A : E.TorsionCoeff p ≃+ E.TorsionCoeff p,
      ∃ σ : TauCeti.AbsoluteGaloisGroup ℚ, ∀ P : E.TorsionCoeff p, σ • P = A P := by
  let e := torsionEquiv E p
  constructor
  · intro h A
    obtain ⟨σ, hσ⟩ := h ((e.trans A).trans e.symm)
    refine ⟨σ, fun P => ?_⟩
    obtain ⟨Q,rfl⟩ := e.surjective P
    apply Subtype.ext
    rw [E.coe_smul_torsionCoeff]
    change σ • E.pointCoeffEquiv Q.val = (A (e Q)).val
    rw [E.smul_pointCoeffEquiv, hσ Q]
    exact congrArg Subtype.val (e.apply_symm_apply (A (e Q)))
  · intro h A
    obtain ⟨σ, hσ⟩ := h ((e.symm.trans A).trans e)
    refine ⟨σ, fun P => ?_⟩
    have H : σ • e P = e (A P) := by simpa using hσ (e P)
    apply E.pointCoeffEquiv.injective
    rw [← E.smul_pointCoeffEquiv]
    exact (E.coe_smul_torsionCoeff σ (e P)).symm.trans (congrArg Subtype.val H)

end BSDFamilies.Bridge
