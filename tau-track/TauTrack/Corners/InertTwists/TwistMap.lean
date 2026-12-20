/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RelativeTrace
import all Mathlib.Algebra.Field.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.FieldTheory.Galois.Abelian
import all Mathlib.FieldTheory.IntermediateField.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.LinearAlgebra.FiniteDimensional.Defs
import all Mathlib.SetTheory.ZFC.PSet
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points

/-!
# Twisting at every field containing a common root

Extend the coordinate calculation of OddImage (after BSD99/RhoBar99) to a base
field K. A single choice of root works throughout the tower. Only the upper
trace, between two fields containing the root, commutes with the point map.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

namespace TwistTransport

variable {K : Type} [Field K] [CharZero K]

variable (E : WeierstrassCurve K) {t n : K} {α : (SeparableClosure K)ˣ}

omit [CharZero K] in
private theorem sign_cases (h : (α : (SeparableClosure K))^2 = algebraMap K (SeparableClosure K) (t^2 - 4*n))
    (σ : AbsoluteGaloisGroup K) : σ (α : (SeparableClosure K)) = α ∨ σ (α : (SeparableClosure K)) = -(α : (SeparableClosure K)) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, h, σ.commutes]

def rootSign (h : (α : (SeparableClosure K))^2 = algebraMap K (SeparableClosure K) (t^2 - 4*n)) : AbsoluteGaloisGroup K →* ℤˣ where
  toFun σ := if σ (α : (SeparableClosure K)) = α then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hne : -(α : (SeparableClosure K)) ≠ α := by
      intro he
      have h0 : (2 : (SeparableClosure K)) * α = 0 := by linear_combination -he
      exact (mul_ne_zero two_ne_zero α.ne_zero) h0
    rcases sign_cases h τ with hτ|hτ <;> rcases sign_cases h σ with hσ|hσ <;>
      simp [AlgEquiv.mul_apply, hτ, hσ, hne]

def change (t : K) (α : (SeparableClosure K)ˣ) : VariableChange (SeparableClosure K) :=
  (E⁄(SeparableClosure K)).quadraticTwistOfVariableChange 1 0 α ((algebraMap K (SeparableClosure K) t - α) / 2)

theorem untwist (h : (α : (SeparableClosure K))^2 = algebraMap K (SeparableClosure K) (t^2 - 4*n)) :
    change E t α • ((E.quadraticTwistOf t n)⁄(SeparableClosure K)) = (E⁄(SeparableClosure K)) := by
  rw [baseChange_quadraticTwistOf, change]
  have hu := (E⁄(SeparableClosure K)).quadraticTwistOfVariableChange_smul 1 0 α ((algebraMap K (SeparableClosure K) t - α) / 2)
  rw [show (α : (SeparableClosure K))*1 + 2*((algebraMap K (SeparableClosure K) t - α)/2) = algebraMap K (SeparableClosure K) t by ring,
      show ((algebraMap K (SeparableClosure K) t - α)/2)^2 + (α : (SeparableClosure K))*((algebraMap K (SeparableClosure K) t - α)/2)*1 +
        (α : (SeparableClosure K))^2 * 0 = algebraMap K (SeparableClosure K) n by
          rw [map_sub, map_pow, map_mul, map_ofNat] at h
          linear_combination -h / 4, quadraticTwistOf_one_zero] at hu
  exact hu

variable (h : (α : (SeparableClosure K))^2 = algebraMap K (SeparableClosure K) (t^2 - 4*n))

def pointIso (h : (α : (SeparableClosure K))^2 = algebraMap K (SeparableClosure K) (t^2 - 4*n)) :
    (E⁄(SeparableClosure K)).toAffine.Point ≃+ ((E.quadraticTwistOf t n)⁄(SeparableClosure K)).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure K) ↦ V.toAffine.Point)
      (untwist E h).symm).trans
    (Affine.Point.addEquivVariableChange ((E.quadraticTwistOf t n)⁄(SeparableClosure K)) (change E t α))

theorem pointIso_map (σ : AbsoluteGaloisGroup K) (P : (E⁄(SeparableClosure K)).toAffine.Point) :
    pointIso E h (Affine.Point.map σ.toAlgHom P) =
      (rootSign h σ : ℤ) • Affine.Point.map σ.toAlgHom (pointIso E h P) := by
  rcases P with _ | ⟨x, y, hx⟩
  · simp [← Affine.Point.zero_def]
  · simp only [pointIso, AddEquiv.trans_apply, AddEquiv.cast_apply, Affine.Point.map_some]
    rw [Affine.Point.cast_some (untwist E h).symm,
      Affine.Point.cast_some (untwist E h).symm, Affine.Point.coe_addEquivVariableChange,
      Affine.Point.equivVariableChange_some, Affine.Point.equivVariableChange_some]
    by_cases hs : σ (α : (SeparableClosure K)) = α
    · rw [show rootSign h σ = 1 by simp [rootSign,hs], Units.val_one, one_zsmul,
        Affine.Point.map_some, Affine.Point.some.injEq]
      simp [change, map_ofNat, WeierstrassCurve.baseChange, WeierstrassCurve.map, σ.commutes, hs]
    · have hσ := (sign_cases h σ).resolve_left hs
      rw [show rootSign h σ = -1 by simp [rootSign,hs], Units.val_neg, Units.val_one, neg_one_zsmul,
        Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq]
      simp [change, map_ofNat, hσ, Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map, σ.commutes]
      simp [map_ofNat] at h
      rw [← h]
      ring

def coeffIso (h : (α : (SeparableClosure K))^2 = algebraMap K (SeparableClosure K) (t^2 - 4*n)) : E.PointCoeff ≃+ (E.quadraticTwistOf t n).PointCoeff :=
  (E.pointCoeffEquiv.symm.trans (pointIso E h)).trans (E.quadraticTwistOf t n).pointCoeffEquiv

theorem coeffIso_smul (σ : AbsoluteGaloisGroup K) (P : E.PointCoeff) :
    coeffIso E h (σ • P) = (rootSign h σ : ℤ) • (σ • coeffIso E h P) := by
  obtain ⟨P, rfl⟩ := E.pointCoeffEquiv.surjective P
  simp only [coeffIso, AddEquiv.trans_apply, smul_pointCoeffEquiv,
    AddEquiv.symm_apply_apply, pointIso_map, map_zsmul]


end TwistTransport

variable {K : Type} [Field K] {V W : WeierstrassCurve K}
  {L M T : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K L] [IsAbelianGalois K L]
  [FiniteDimensional K M] [IsAbelianGalois K M]
  [FiniteDimensional K T] [IsAbelianGalois K T]

/-- The geometric point map and its descent datum. -/
structure TwistMap (V W : WeierstrassCurve K) (α : SeparableClosure K) where
  e : V.PointCoeff ≃+ W.PointCoeff
  action : ∀ (g : AbsoluteGaloisGroup K) P,
    e (g • P) = if g α = α then g • e P else -(g • e P)

namespace TwistMap

variable {α : SeparableClosure K} (d : TwistMap V W α)

def ofRoot [CharZero K] (E : WeierstrassCurve ℚ) {t n : ℚ} (hu : α ≠ 0)
    (hsq : α^2 = algebraMap ℚ (SeparableClosure K) (t^2 - 4*n)) :
    TwistMap (E⁄K) ((E.quadraticTwistOf t n)⁄K) α := by
  rw [baseChange_quadraticTwistOf]
  have h : (↑(Units.mk0 α hu) : SeparableClosure K)^2 =
      algebraMap K (SeparableClosure K) (algebraMap ℚ K t ^ 2 - 4 * algebraMap ℚ K n) := by
    simpa [map_ofNat, ← IsScalarTower.algebraMap_apply] using hsq
  refine ⟨TwistTransport.coeffIso (E⁄K) h, fun g P => ?_⟩
  rw [TwistTransport.coeffIso_smul]
  by_cases he : g α = α <;> simp [TwistTransport.rootSign, he]

theorem level_exists (ha : α ∈ M) (P : (V⁄M).toAffine.Point) :
    ∃ Q, (abelianGaloisLevel W M).incl Q = d.e ((abelianGaloisLevel V M).incl P) := by
  apply (abelianGaloisLevel W M).exists_incl_eq
  intro g hg
  have he := (M.mem_fixingSubgroup_iff g).mp hg α ha
  have hh := d.action g ((abelianGaloisLevel V M).incl P)
  rw [ite_eq_left he, ← GaloisLevel.incl_smul,
    (abelianGaloisLevel V M).res_eq_one g hg, one_smul] at hh
  exact hh.symm

def atLevel (ha : α ∈ M) : (V⁄M).toAffine.Point →+ (W⁄M).toAffine.Point := by
  let hex := d.level_exists ha
  exact { toFun := fun P => (hex P).choose
          map_zero' := by
            apply (abelianGaloisLevel W M).incl_injective
            rw [(hex _).choose_spec, map_zero, map_zero, map_zero]
          map_add' := fun P Q => by
            apply (abelianGaloisLevel W M).incl_injective
            rw [map_add (abelianGaloisLevel W M).incl, (hex _).choose_spec, (hex _).choose_spec, (hex _).choose_spec, map_add, map_add] }

theorem incl_atLevel (ha : α ∈ M) (P : (V⁄M).toAffine.Point) :
    (abelianGaloisLevel W M).incl (d.atLevel ha P) =
      d.e ((abelianGaloisLevel V M).incl P) := by
  exact (d.level_exists ha P).choose_spec

theorem trace_atLevel (a : L ≤ M) (ha : α ∈ L) (P : (V⁄M).toAffine.Point) :
    relTrace W a (d.atLevel (a ha) P) = d.atLevel ha (relTrace V a P) := by
  apply (abelianGaloisLevel W L).incl_injective
  rw [incl_relTrace, incl_atLevel, incl_relTrace, orbitSum, orbitSum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  obtain ⟨g, hg⟩ := (abelianGaloisLevel V M).res_surjective σ.val
  have h1 : (abelianGaloisLevel V L).res g = 1 := by
    rw [← abelianGalProj_res V a g, hg]
    exact σ.property
  have hfix : g ∈ L.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker]
    exact congrArg AbelianGal.val h1
  rw [← hg, GaloisLevel.incl_smul, d.action, ite_eq_left ((L.mem_fixingSubgroup_iff g).mp hfix α ha),
    show (abelianGaloisLevel V M).res g = (abelianGaloisLevel W M).res g from rfl,
    GaloisLevel.incl_smul, incl_atLevel]

end TwistMap

end TauTrack.Corners.InertTwists
