/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SelmerRestriction
import all Mathlib.CategoryTheory.Conj
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.ConjugationAction
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import all TauTrack.S56.Sha27ThreeMuLocal
import all TauTrack.S73.ThreeSquaresMod8

/-!
# Descend a fixed class from a quadratic field

Adapt the private transport helpers in Kolyvagin/Main to transport
arbitrary classes and the conjugation action in both directions. Use
Tau Ceti's coprime-index cohomology descent on the fixing subgroup.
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

private noncomputable def transport1 {G H M M' : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (N : Subgroup G) (e : H ≃ₜ* N)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction H M'] [ContinuousSMul H M']
    (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m) : H1 N M →+ H1 H M' :=
  explicitMap1 N M H M' (e : H →ₜ* N) c.toAddMonoidHom continuous_of_discreteTopology hc

/-- Polymorphic injectivity of `transport1` (it has a two-sided inverse along `(e⁻¹, c⁻¹)`). -/
private theorem transport1_injective {G H M M' : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (N : Subgroup G) (e : H ≃ₜ* N)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction H M'] [ContinuousSMul H M']
    (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m) :
    Function.Injective (transport1 N e c hc) := by
  have hinv_smul : ∀ (n : N) (m : M'), c.symm.toAddMonoidHom (e.symm n • m) =
      n • c.symm.toAddMonoidHom m := fun n m => by
    apply c.injective
    have h1 := hc (e.symm n) (c.symm m)
    rw [e.apply_symm_apply, c.apply_symm_apply] at h1
    simpa [AddEquiv.toAddMonoidHom_eq_coe] using h1.symm
  let trInv : H1 H M' →+ H1 N M :=
    explicitMap1 H M' N M (e.symm : N →ₜ* H) c.symm.toAddMonoidHom
      continuous_of_discreteTopology hinv_smul
  refine Function.LeftInverse.injective (g := trInv) fun x => ?_
  change (trInv.comp (transport1 N e c hc)) x = x
  have hcomp := explicitMap1_comp N M H M' (e : H →ₜ* N) c.toAddMonoidHom
    continuous_of_discreteTopology hc N M (e.symm : N →ₜ* H) c.symm.toAddMonoidHom
    continuous_of_discreteTopology hinv_smul
  unfold transport1
  rw [← hcomp]
  refine (DFunLike.congr_fun (explicitMap1_congr_of_eq N M N M
    ((e : H →ₜ* N).comp (e.symm : N →ₜ* H)) (ContinuousMonoidHom.id N)
    (c.symm.toAddMonoidHom.comp c.toAddMonoidHom) (AddMonoidHom.id M)
    (hq := continuous_id) (hψ := fun _ _ => rfl)
    (ContinuousMonoidHom.ext fun n => e.apply_symm_apply n)
    (AddMonoidHom.ext fun m => c.symm_apply_apply m)) x).trans ?_
  rw [explicitMap1_id N M, AddMonoidHom.id_apply]

private theorem transport1_surjective {G H M M' : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (N : Subgroup G) (e : H ≃ₜ* N)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction H M'] [ContinuousSMul H M']
    (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m) :
    Function.Surjective (transport1 N e c hc) := by
  have hinv_smul : ∀ (n : N) (m : M'), c.symm.toAddMonoidHom (e.symm n • m) =
      n • c.symm.toAddMonoidHom m := fun n m => by
    apply c.injective
    have h1 := hc (e.symm n) (c.symm m)
    rw [e.apply_symm_apply, c.apply_symm_apply] at h1
    simpa [AddEquiv.toAddMonoidHom_eq_coe] using h1.symm
  let trInv : H1 H M' →+ H1 N M :=
    explicitMap1 H M' N M (e.symm : N →ₜ* H) c.symm.toAddMonoidHom
      continuous_of_discreteTopology hinv_smul
  intro x
  refine ⟨trInv x, ?_⟩
  change ((transport1 N e c hc).comp trInv) x = x
  have hcomp := explicitMap1_comp H M' N M (e.symm : N →ₜ* H) c.symm.toAddMonoidHom
    continuous_of_discreteTopology hinv_smul H M' (e : H →ₜ* N) c.toAddMonoidHom
    continuous_of_discreteTopology hc
  unfold transport1
  rw [← hcomp]
  refine (DFunLike.congr_fun (explicitMap1_congr_of_eq H M' H M'
    ((e.symm : N →ₜ* H).comp (e : H →ₜ* N)) (ContinuousMonoidHom.id H)
    (c.toAddMonoidHom.comp c.symm.toAddMonoidHom) (AddMonoidHom.id M')
    (hq := continuous_id) (hψ := fun _ _ => rfl)
    (ContinuousMonoidHom.ext fun n => e.symm_apply_apply n)
    (AddMonoidHom.ext fun m => c.apply_symm_apply m)) x).trans ?_
  rw [explicitMap1_id H M', AddMonoidHom.id_apply]

private theorem conj_transport {G H M M' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (N : Subgroup G) [N.Normal] (e : H ≃ₜ* N)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction H M'] [ContinuousSMul H M']
    (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m) (g : G) (x : H1 N M) :
    conj1 N e c hc g (transport1 N e c hc x) =
      transport1 N e c hc (explicitConj1 N g x) := by
  have h1 := explicitMap1_comp N M H M' (e : H →ₜ* N) c.toAddMonoidHom
    continuous_of_discreteTopology hc H M' (conjAut N e g) (conjCoeff c g)
    continuous_of_discreteTopology (conjCoeff_smul N e c hc g)
  have h2 := explicitMap1_comp N M N M (Subgroup.inverseConjugationHom N g) (DistribSMul.toAddMonoidHom M g)
    continuous_of_discreteTopology (Subgroup.inverseConjugationHom_smul N g) H M' (e : H →ₜ* N) c.toAddMonoidHom
    continuous_of_discreteTopology hc
  unfold conj1 transport1 explicitConj1
  rw [← AddMonoidHom.comp_apply, ← h1]
  conv_rhs => rw [← AddMonoidHom.comp_apply, ← h2]
  refine DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_) _
  · exact ContinuousMonoidHom.ext fun h => by simp [conjAut]; rfl
  · exact AddMonoidHom.ext fun m => by simp

/-- Polymorphic factorization of an `explicitMap1` through `transport1 ∘ explicitRes1`. -/
private theorem explicitMap1_eq_transport1_comp_explicitRes1 {G H M M' : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (N : Subgroup G) (e : H ≃ₜ* N)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction H M'] [ContinuousSMul H M']
    (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m)
    (φ : H →ₜ* G) (f : M →+ M') (hf : Continuous f)
    (hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hφe : ∀ h, φ h = (e h : G)) (hfc : ∀ m, f m = c m) :
    explicitMap1 G M H M' φ f hf hφ =
      (transport1 N e c hc).comp (explicitRes1 G M N) := by
  have hcomp := explicitMap1_comp G M N M (ContinuousMonoidHom.subgroupSubtype N)
    (AddMonoidHom.id M) continuous_id (fun _ _ => rfl) H M' (e : H →ₜ* N)
    c.toAddMonoidHom continuous_of_discreteTopology hc
  rw [explicitRes1_eq_explicitMap1]
  unfold transport1
  rw [← hcomp]
  exact explicitMap1_congr_of_eq G M H M' _ _ _ _
    (ContinuousMonoidHom.ext hφe) (AddMonoidHom.ext hfc)

/-- Factorization `torsionRes (sepEquiv σ₀) = transport1 ∘ explicitRes1`. -/
private theorem torsionRes_sepEquiv_eq_transport1 {K : Type} [Field K] [NumberField K]
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) (p : ℕ) :
    W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom p =
      (transport1 σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀)
        (torsionEquiv ℚ K σ₀ W p) (torsionEquiv_smul ℚ K σ₀ W p)).comp
        (explicitRes1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p)
          σ₀.fieldRange.fixingSubgroup) :=
  explicitMap1_eq_transport1_comp_explicitRes1 σ₀.fieldRange.fixingSubgroup
    (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀) (torsionEquiv ℚ K σ₀ W p)
    (torsionEquiv_smul ℚ K σ₀ W p) _ _ _ _
    (absoluteGaloisGroupMap_sepEquiv ℚ K σ₀) (fun _ => rfl)
private theorem fixed_lift {G H M M' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (N : Subgroup G) [N.Normal] (e : H ≃ₜ* N)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction H M'] [ContinuousSMul H M']
    (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m)
    (hi : N.index = 2) (ho : IsOpen (N : Set G)) {m : ℕ} (hm : Odd m)
    (hk : ∀ x : M, m • x = 0) {g : G} (hg : g ∉ N)
    (x : H1 H M') (hx : conj1 N e c hc g x = x) :
    ∃ y, transport1 N e c hc (explicitRes1 G M N y) = x := by
  have hf (a : G) (ha : a ∈ N) : conj1 N e c hc a x = x := by
    obtain ⟨b,hb⟩ := e.surjective ⟨a,ha⟩
    have h : a = (e b : G) := by rw [hb]
    rw [h, conj1_apply_of_mem]
  have hall (a : G) : conj1 N e c hc a x = x := by
    by_cases ha : a ∈ N
    · exact hf a ha
    have ht : g⁻¹ * a ∈ N := (Subgroup.mul_mem_iff_of_index_two hi).2
      (iff_of_false (fun h => hg (by simpa using inv_mem h)) ha)
    have he := conj1_mul N e c hc (g⁻¹ * a) g x
    rw [mul_inv_cancel_left, hf _ ht, hx] at he
    exact he
  obtain ⟨z,rfl⟩ := transport1_surjective N e c hc x
  have hz : z ∈ H1ConjInvariants G M N := by
    apply (mem_H1ConjInvariants_iff G M N).mpr
    intro a
    exact transport1_injective N e c hc ((conj_transport N e c hc a z).symm.trans (hall a))
  have : N.FiniteIndex := ⟨by omega⟩
  have hd : N.index.Coprime m := hi.symm ▸ Nat.coprime_two_left.mpr hm
  obtain ⟨y,hy⟩ := (explicitResConj1_bijective_of_coprime N ho hk hd).surjective ⟨z,hz⟩
  have he : explicitRes1 G M N y = z := congrArg Subtype.val hy
  exact ⟨y,by rw [he]⟩

theorem fixed_torsion_lift {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2) (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    (W : WeierstrassCurve ℚ) {m : ℕ} (hm : Odd m)
    {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (x : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff m))
    (hx : galoisConj ℚ K σ W m g x = x) :
    ∃ y, W.torsionRes (sepEquiv ℚ K σ).toAlgHom m y = x := by
  rw [torsionRes_sepEquiv_eq_transport1]
  exact fixed_lift _ _ _ _ (index_fixingSubgroup_fieldRange σ hK)
    (isOpen_fixingSubgroup_fieldRange ℚ K σ) hm (fun y => AddSubgroup.torsionBy.nsmul y) hg x hx

end TauTrack.Corners.InertTwists
