/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.BipartiteDescent
public import TauTrack.Corners.InertTwists.TwistMap
public import TauTrack.Corners.InertTwists.TwistConj
public import TauTrack.LargeImage.ComplexConj
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.Algebra.Module.Torsion.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauTrack.Corners.InertTwists.BipartiteDescent
import all TauTrack.Corners.InertTwists.TwistMap
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.ConjugationAction
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.S56.Sha27ThreeMuLocal
import all TauTrack.S73.ThreeSquaresMod8
import ImportGraph.Util.Modules
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.GenericPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Chart.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ProjModel
import TauCeti.NumberTheory.Chebotarev.Crossing.CrossingConstant
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.Units.ElementaryTwoQuotient
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.TensorProduct.Free

/-!
# Quadratic twisting over a field containing the root

The explicit change of variables commutes with arbitrary embeddings of
separable closures. In particular this verifies the full local square,
including the places above the twist and coefficient primes.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology
open TauTrack.Kolyvagin NumberField
open scoped Classical NumberField

noncomputable section
namespace TauTrack.Corners.InertTwists

set_option maxHeartbeats 450000

namespace GeometricRoot

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    {V W : WeierstrassCurve K} {t n : K} {α : SeparableClosure K}

def root (hw : W = V.quadraticTwistOf t n) (hu : α ≠ 0)
    (hs : α^2 = algebraMap K (SeparableClosure K) (t^2 - 4*n)) : TwistMap V W α := by
  subst W
  have hh : (↑(Units.mk0 α hu) : SeparableClosure K)^2 =
      algebraMap K (SeparableClosure K) (t^2 - 4*n) := hs
  refine ⟨TwistTransport.coeffIso V hh, fun g P => ?_⟩
  rw [TwistTransport.coeffIso_smul]
  by_cases he : g α = α <;> simp [TwistTransport.rootSign,he]

variable (hw : W = V.quadraticTwistOf t n) (hu : α ≠ 0)
    (hs : α^2 = algebraMap K (SeparableClosure K) (t^2 - 4*n))

private theorem image_some {F : Type} [Field F] {B : WeierstrassCurve F}
    {x y : F} (hx : B.toAffine.Nonsingular x y) (X Y : F) (hX : x = X) (hY : y = Y) :
    ∃ h', (Affine.Point.some x y hx : B.toAffine.Point) = .some X Y h' := by
  subst X Y
  exact ⟨hx,rfl⟩

theorem affine (x y : SeparableClosure K)
    (hx : (V⁄(SeparableClosure K)).toAffine.Nonsingular x y) :
    ∃ h', (root hw hu hs).e (V.pointCoeffEquiv (.some x y hx)) =
      W.pointCoeffEquiv (.some (α^2*x)
        (α^3*y - α^2*((algebraMap K _ t - α)/2)*(algebraMap K _ V.a₁*x+algebraMap K _ V.a₃)) h') := by
  subst W
  simp only [root,TwistTransport.coeffIso,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,
    AddEquiv.apply_eq_iff_eq,TwistTransport.pointIso,AddEquiv.cast_apply]
  rw [Affine.Point.cast_some (TwistTransport.untwist V (α := Units.mk0 α hu) hs).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]
  apply image_some
  · simp [TwistTransport.change]
  · simp [TwistTransport.change,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    ring

omit [CharZero K] [CharZero L] in
include hw in
theorem bc_eq : (W⁄L) = (V⁄L).quadraticTwistOf (algebraMap K L t) (algebraMap K L n) := by
  rw [hw, baseChange_quadraticTwistOf]

variable (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

include hs in
theorem bc_sq : (τ α)^2 = algebraMap L (SeparableClosure L)
    ((algebraMap K L t)^2 - 4 * algebraMap K L n) := by
  rw [← map_pow,hs,τ.commutes,IsScalarTower.algebraMap_apply K L]
  simp [map_ofNat]

theorem natural (P : V.PointCoeff) :
    W.pointCoeffBaseChange τ ((root hw hu hs).e P) =
      (root (bc_eq (L := L) hw) ((map_ne_zero_iff τ τ.injective).mpr hu)
        (bc_sq hs τ)).e (V.pointCoeffBaseChange τ P) := by
  obtain ⟨P,rfl⟩ := V.pointCoeffEquiv.surjective P
  rcases P with _ | ⟨x,y,hx⟩
  · simp [← Affine.Point.zero_def]
  obtain ⟨_,h1⟩ := affine hw hu hs x y hx
  rw [h1,pointCoeffBaseChange_pointCoeffEquiv_some,pointCoeffBaseChange_pointCoeffEquiv_some]
  obtain ⟨_,h2⟩ := affine (bc_eq (L := L) hw) ((map_ne_zero_iff τ τ.injective).mpr hu)
    (bc_sq hs τ) _ _ (V.nonsingular_baseChange_separableClosure τ hx)
  rw [h2]
  apply (W⁄L).pointCoeffEquiv.injective
  erw [Affine.Point.some.injEq]
  simp [map_ofNat,WeierstrassCurve.baseChange,WeierstrassCurve.map,
    ← IsScalarTower.algebraMap_apply,τ.commutes]

variable (hf : ∀ g : AbsoluteGaloisGroup K, g α = α)

include hf in
theorem equivariant (g : AbsoluteGaloisGroup K) (P : V.PointCoeff) :
    (root hw hu hs).e (g • P) = g • (root hw hu hs).e P := by
  rw [TwistMap.action,ite_eq_left (hf g)]

def mapH :
    H1 (AbsoluteGaloisGroup K) V.PointCoeff ≃+ H1 (AbsoluteGaloisGroup K) W.PointCoeff :=
  explicitCoeff1Equiv _ _ (root hw hu hs).e continuous_of_discreteTopology
    continuous_of_discreteTopology (equivariant hw hu hs hf)

omit [CharZero K] [CharZero L] in
include hf in
theorem fixed_local (g : AbsoluteGaloisGroup L) : g (τ α) = τ α := by
  rw [← absoluteGaloisGroupMap_commutes,hf]

theorem local_square (x : H1 (AbsoluteGaloisGroup K) V.PointCoeff) :
    W.pointRes τ (mapH hw hu hs hf x) =
      mapH (bc_eq hw) ((map_ne_zero_iff τ τ.injective).mpr hu) (bc_sq hs τ)
        (fixed_local τ hf) (V.pointRes τ x) := by
  rw [mapH,mapH,explicitCoeff1Equiv_apply,explicitCoeff1Equiv_apply]
  erw [explicitCoeff1_eq_explicitMap1,explicitCoeff1_eq_explicitMap1,
    pointRes_eq_explicitMap1,pointRes_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (AddMonoidHom.ext (natural hw hu hs τ)) x

@[no_expose] def mapT (m : ℕ) : H1 (AbsoluteGaloisGroup K) (V.TorsionCoeff m) ≃+
    H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) :=
  explicitCoeff1Equiv _ _ (AddEquiv.torsionByCongr (root hw hu hs).e m)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun g P => Subtype.ext (equivariant hw hu hs hf g P.val))

theorem incl (m : ℕ) (x : H1 (AbsoluteGaloisGroup K) (V.TorsionCoeff m)) :
    explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology (mapT hw hu hs hf m x) =
      mapH hw hu hs hf (explicitCoeff1 _ _ (V.torsionCoeffIncl m) continuous_of_discreteTopology x) := by
  rw [mapT,mapH,explicitCoeff1Equiv_apply,explicitCoeff1Equiv_apply]
  erw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp,
    ← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  rfl

variable [NumberField K]

theorem selmer_iff (m : ℕ) (x : H1 (AbsoluteGaloisGroup K) (V.TorsionCoeff m)) :
    mapT hw hu hs hf m x ∈ W.selmerGroup (placeEmb (K := K)) m ↔
      x ∈ V.selmerGroup (placeEmb (K := K)) m := by
  rw [mem_selmerGroup_iff,mem_selmerGroup_iff,incl,mem_shafarevichTateGroup_iff,
    mem_shafarevichTateGroup_iff]
  refine forall_congr' fun i => ?_
  let : CharZero i.Completion := charZero_of_injective_algebraMap (algebraMap K i.Completion).injective
  rw [local_square]
  exact map_eq_zero_iff _ (AddEquiv.injective _)

@[no_expose] def selmer (m : ℕ) : V.selmerGroup (placeEmb (K := K)) m ≃+
    W.selmerGroup (placeEmb (K := K)) m where
  toFun x := ⟨mapT hw hu hs hf m x.val,(selmer_iff hw hu hs hf m x.val).mpr x.property⟩
  invFun x := ⟨(mapT hw hu hs hf m).symm x.val,by
    rw [← selmer_iff hw hu hs hf m, AddEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext (AddEquiv.symm_apply_apply _ x.val)
  right_inv x := Subtype.ext (AddEquiv.apply_symm_apply _ x.val)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

end GeometricRoot

namespace GeometricRoot

variable {K : Type} [Field K] [NumberField K]
    {E W : WeierstrassCurve ℚ}
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) {g : AbsoluteGaloisGroup ℚ}
    {t n : ℚ} {α : SeparableClosure ℚ} (hw : W = E.quadraticTwistOf t n)
    (hu : α ≠ 0) (hs : α^2 = algebraMap ℚ (SeparableClosure ℚ) (t^2 - 4*n))

local notation "φ" => AlgEquiv.toAlgHom (sepEquiv ℚ K σ)
local notation "f" => TwistMap.e (root hw hu hs)
local notation "F" => TwistMap.e (root (bc_eq (L := K) hw)
  (Iff.mpr (map_ne_zero_iff φ (AlgEquiv.injective (sepEquiv ℚ K σ))) hu) (bc_sq hs φ))

theorem torsion_natural (m : ℕ) (P : E.TorsionCoeff m) :
    torsionEquiv ℚ K σ W m (AddEquiv.torsionByCongr f m P) =
      AddEquiv.torsionByCongr F m (torsionEquiv ℚ K σ E m P) :=
  Subtype.ext (natural hw hu hs φ P.val)

theorem torsion_sign (hg : g α ≠ α) (m : ℕ) (P : (E⁄K).TorsionCoeff m) :
    conjCoeff (torsionEquiv ℚ K σ W m) g (AddEquiv.torsionByCongr F m P) =
      - AddEquiv.torsionByCongr F m (conjCoeff (torsionEquiv ℚ K σ E m) g P) := by
  obtain ⟨Q,rfl⟩ := (torsionEquiv ℚ K σ E m).surjective P
  rw [← torsion_natural,conjCoeff_apply,conjCoeff_apply,
    AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,← torsion_natural,← map_neg]
  apply congrArg (torsionEquiv ℚ K σ W m)
  apply Subtype.ext
  change g • f Q.val = - f (g • Q.val)
  rw [TwistMap.action,ite_eq_right hg,neg_neg]

private theorem sign_map [IsGalois ℚ K] (m : ℕ)
    (e : (E⁄K).TorsionCoeff m →+[AbsoluteGaloisGroup K] (W⁄K).TorsionCoeff m)
    (he : ∀ P, conjCoeff (torsionEquiv ℚ K σ W m) g (e P) =
      -e (conjCoeff (torsionEquiv ℚ K σ E m) g P))
    (x : H1 (AbsoluteGaloisGroup K) ((E⁄K).TorsionCoeff m)) :
    galoisConj ℚ K σ W m g (explicitCoeff1 _ _ e continuous_of_discreteTopology x) =
      -explicitCoeff1 _ _ e continuous_of_discreteTopology (galoisConj ℚ K σ E m g x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    unfold galoisConj conj1
    rw [explicitCoeff1_mk,explicitMap1_mk,explicitMap1_mk,explicitCoeff1_mk,← QuotientAddGroup.mk_neg]
    congr 1
    ext a
    exact congrArg Subtype.val (he _)

private theorem sign_equiv [IsGalois ℚ K] (m : ℕ)
    (e : (E⁄K).TorsionCoeff m ≃+ (W⁄K).TorsionCoeff m)
    (eqv : ∀ (h : AbsoluteGaloisGroup K) P, e (h • P) = h • e P)
    (he : ∀ P, conjCoeff (torsionEquiv ℚ K σ W m) g (e P) =
      -e (conjCoeff (torsionEquiv ℚ K σ E m) g P))
    (x : H1 (AbsoluteGaloisGroup K) ((E⁄K).TorsionCoeff m)) :
    galoisConj ℚ K σ W m g (explicitCoeff1Equiv _ _ e continuous_of_discreteTopology
      continuous_of_discreteTopology eqv x) =
      -explicitCoeff1Equiv _ _ e continuous_of_discreteTopology continuous_of_discreteTopology eqv
        (galoisConj ℚ K σ E m g x) :=
  sign_map σ m {e.toAddMonoidHom with map_smul' := eqv} he x

theorem sign [IsGalois ℚ K] (hf : ∀ h : AbsoluteGaloisGroup K, h (φ α) = φ α)
    (hg : g α ≠ α) (m : ℕ) (x : H1 (AbsoluteGaloisGroup K) ((E⁄K).TorsionCoeff m)) :
    galoisConj ℚ K σ W m g (mapT (bc_eq hw)
      ((map_ne_zero_iff φ (AlgEquiv.injective (sepEquiv ℚ K σ))).mpr hu) (bc_sq hs φ) hf m x) =
      -mapT (bc_eq hw) ((map_ne_zero_iff φ (AlgEquiv.injective (sepEquiv ℚ K σ))).mpr hu)
        (bc_sq hs φ) hf m (galoisConj ℚ K σ E m g x) := by
  exact sign_equiv σ m (AddEquiv.torsionByCongr F m)
    (fun h P => Subtype.ext (equivariant (bc_eq hw)
      ((map_ne_zero_iff φ (AlgEquiv.injective (sepEquiv ℚ K σ))).mpr hu) (bc_sq hs φ) hf h P.val))
    (torsion_sign σ hw hu hs hg m) x

end GeometricRoot

open GeometricRoot in
/-- A root in the quadratic field moved by g gives the signed Selmer
equivalence at every modulus, including powers of three. -/
@[no_expose] def SelmerTwist.ofRoot {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) {g : AbsoluteGaloisGroup ℚ}
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {t n : ℚ}
    (hw : W = E.quadraticTwistOf t n) (a : K)
    (ha : a^2 = algebraMap ℚ K (t^2 - 4*n))
    (hg : g (σ a) ≠ σ a) (m : ℕ) : SelmerTwist σ g E W m := by
  have hu : σ a ≠ 0 := fun h => hg (by rw [h,map_zero])
  have hs : (σ a)^2 = algebraMap ℚ (SeparableClosure ℚ) (t^2 - 4*n) := by
    rw [← map_pow,ha,σ.commutes]
  let φ := AlgEquiv.toAlgHom (sepEquiv ℚ K σ)
  have hf (h : AbsoluteGaloisGroup K) : h (φ (σ a)) = φ (σ a) := by
    have hφ : φ (σ a) = algebraMap K (SeparableClosure K) a :=
      separableClosureRingEquiv_symm_apply_eq_algebraMap ℚ K σ a
    rw [hφ,h.commutes]
  exact ⟨selmer (bc_eq hw) ((map_ne_zero_iff φ φ.injective).mpr hu) (bc_sq hs φ) hf m,
    fun s => GeometricRoot.sign σ hw hu hs hf hg m s.val⟩

/-- For a negative discriminant the required involution exists for any
choice of the embedding and either sign of the square root. -/
theorem exists_moving {K : Type} [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) {q : ℕ} (hq : 0 < q) (a : K) (ha : a^2 = -(q:K)) :
    ∃ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup ∧ g*g=1 ∧ g (σ a) ≠ σ a := by
  let j : SeparableClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨g,hg⟩ := TauTrack.LargeImage.exists_complexConj j
  have hs : j (σ a)^2 = -(q:ℂ) := by
    rw [← map_pow,← map_pow,ha,map_neg,map_natCast,map_neg,map_natCast]
  have hm : g (σ a) ≠ σ a := by
    intro he
    have hx := hg (σ a)
    rw [he,conj_neg_root hq hs] at hx
    have hz : j (σ a) = 0 := by linear_combination hx / 2
    rw [hz,zero_pow (by decide)] at hs
    exact (Nat.cast_ne_zero.mpr hq.ne') (neg_eq_zero.mp hs.symm)
  refine ⟨g,fun h => hm ?_,TauTrack.LargeImage.complexConj_mul_self hg,hm⟩
  exact h ⟨σ a,⟨a,rfl⟩⟩

end TauTrack.Corners.InertTwists
