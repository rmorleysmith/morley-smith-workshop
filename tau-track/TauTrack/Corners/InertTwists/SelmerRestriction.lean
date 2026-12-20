/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceStability
public import TauTrack.KolyvaginDeep.StructureArith
import all Mathlib.Algebra.Algebra.Subalgebra.Basic
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Field.Subfield.Basic
import all Mathlib.Algebra.Group.Equiv.Defs
import all Mathlib.Algebra.Group.Units.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Logic.Basic
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IntermediateField.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.FieldTheory.Normal.Defs
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.SetTheory.Cardinal.Finite
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.Szpiro.SelmerDual11
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Collinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Derivation
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points

/-!
# An odd rational Selmer group injects into the quadratic Sha layer

Adapt the sign −1 proof of KolyvaginDeep/StructureDescent, retaining
the injection itself. Restriction lands in the fixed part. A restricted
class that comes from a point is killed by two, since the trace of that
point lies in the two-element rational point group.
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

theorem kummer_anti {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (hK : Module.finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hc : Nat.card W.toAffine.Point = 2)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ)
    {τ : AbsoluteGaloisGroup ℚ} (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup)
    (hmnK : IsUnit ((p ^ n : ℕ) : K)) (P : (W⁄K).toAffine.Point) :
    galoisConj ℚ K σ₀ W (p ^ n) τ ((W⁄K).kummerMap (p ^ n) hmnK P) =
      -((W⁄K).kummerMap (p ^ n) hmnK P) := by
  have hmnQ : IsUnit ((p ^ n : ℕ) : ℚ) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  let e₀ : K ≃ₐ[ℚ] σ₀.fieldRange := AlgEquiv.ofInjectiveField σ₀
  let σ : K ≃ₐ[ℚ] K := e₀.trans ((AlgEquiv.restrictNormal τ σ₀.fieldRange).trans e₀.symm)
  have hσ_ne : σ ≠ 1 := by
    intro h1'
    apply hτ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨a, rfl⟩
    have h := congrArg (fun f : K ≃ₐ[ℚ] K ↦ (e₀ (f a) : SeparableClosure ℚ)) h1'
    simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.one_apply] at h
    exact (AlgEquiv.restrictNormal_commutes τ σ₀.fieldRange (e₀ a)).symm.trans h
  have hinv : Affine.Point.map σ.toAlgHom (P + Affine.Point.map σ.toAlgHom P) =
      P + Affine.Point.map σ.toAlgHom P := by
    rw [map_add, TauTrack.Index11.map_map_of_quadratic, add_comm]
  obtain ⟨yQ', hyQ'⟩ := Affine.Point.exists_baseChange_eq_of_map_eq K hσ_ne hinv
  have hWself : W⁄ℚ = W := W.map_id
  let yQ : W.toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hWself yQ'
  have hyQ : W.toAffine.pointMap K yQ = P + Affine.Point.map σ.toAlgHom P := by
    rw [← hyQ']
    rcases yQ' with _ | ⟨a, b, hab⟩
    · change W.toAffine.pointMap K (AddEquiv.cast _ 0) = _
      rw [map_zero, map_zero, ← Affine.Point.zero_def, map_zero]
    · simp only [yQ, AddEquiv.cast_apply, Affine.Point.cast_some hWself, Affine.pointMap_some]; rfl
  have hyQ_div : ∃ Q : W.toAffine.Point, p ^ n • Q = yQ := by
    refine ⟨yQ, ?_⟩
    have hy : (2 : ℕ) • yQ = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (hc ▸ addOrderOf_dvd_natCard yQ)
    obtain ⟨k, hk⟩ := (hp.out.odd_of_ne_two hp2).pow (n := n)
    rw [hk, add_smul, one_smul, mul_comm, mul_smul, hy, nsmul_zero, zero_add]
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, galoisConj_kummerMap_eq_map_pow σ₀ W hmnK τ P, ← map_add, ← hyQ,
    ← W.torsionRes_kummerMap (sepEquiv ℚ K σ₀).toAlgHom hmnQ yQ,
    (WeierstrassCurve.kummerMap_eq_zero_iff hmnQ).mpr hyQ_div, map_zero]

theorem selmer_injects_quadratic_sha {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hc : Nat.card W.toAffine.Point = 2)
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    ∃ f : W.selmerGroup (placeEmb (K := ℚ)) (p ^ n) →+
      AddSubgroup.torsionBy (W⁄K).sha (p ^ n), Function.Injective f := by
  have hmnK : IsUnit ((p ^ n : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit
  have hsha_eqK : (W⁄K).sha = (W⁄K).shafarevichTateGroup (placeEmb (K := K)) :=
    (W⁄K).sha_eq_shafarevichTateGroup (placeEmb (K := K))
  let eK : AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≃+
      AddSubgroup.torsionBy ((W⁄K).shafarevichTateGroup (placeEmb (K := K))) (p ^ n) :=
    AddEquiv.cast (M := fun G : AddSubgroup _ ↦ AddSubgroup.torsionBy G (p ^ n)) hsha_eqK
  let res : W.selmerGroup (placeEmb (K := ℚ)) (p ^ n) →+
      (W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) :=
    { toFun := fun s ↦ ⟨W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ n) s.1,
        torsionRes_sepEquiv_mem_selmerGroup_pow σ₀ W (p ^ n) s.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hres_inj : Function.Injective res := fun _ _ h ↦
    Subtype.ext (torsionRes_sepEquiv_injective_pow hK σ₀ W hp2 n (congrArg Subtype.val h))
  refine ⟨eK.symm.toAddMonoidHom.comp (((W⁄K).selmerShaMap (placeEmb (K := K)) (p^n)).comp res), ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  have hshaK_0 : (W⁄K).selmerShaMap (placeEmb (K := K)) (p ^ n) (res s) = 0 := by
    apply eK.symm.injective
    rw [map_zero]
    exact hs
  have hkerK := ((W⁄K).exact_kummerSelmerMap_selmerShaMap (placeEmb (K := K)) hmnK).addMonoidHom_ker_eq
  have hmemK : res s ∈ ((W⁄K).kummerSelmerMap (placeEmb (K := K)) hmnK).range := by
    rw [← hkerK, AddMonoidHom.mem_ker]; exact hshaK_0
  obtain ⟨qP, hqP⟩ := hmemK
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective qP
  obtain ⟨τ, -, hτ, -, -⟩ := exists_complexConj_pow_of_isTotallyComplex σ₀ W p hp2 n
  have hfix : galoisConj ℚ K σ₀ W (p ^ n) τ (res s).1 = (res s).1 :=
    galoisConj_torsionRes_sepEquiv σ₀ W (p ^ n) τ s.1
  have h2_zero : 2 • (res s).1 = 0 := by
    have hkum : (W⁄K).kummerMap (p ^ n) hmnK P = (res s).1 :=
      congrArg Subtype.val hqP
    rw [two_nsmul]
    conv_lhs => arg 1; rw [← hkum]
    conv_lhs => arg 2; rw [← hfix, ← hkum]
    rw [kummer_anti hK σ₀ W hc hp2 n hτ hmnK P, add_neg_cancel]
  have hres_0 : res s = 0 := by
    apply Subtype.ext
    have hcop : Nat.Coprime 2 (p ^ n) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm).pow_right n
    have hord := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2_zero)
      (addOrderOf_dvd_of_nsmul_eq_zero
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) (res s).1))
    rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hord
    exact hord
  exact hres_inj (hres_0.trans (map_zero res).symm)

end TauTrack.Corners.InertTwists
