/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ClassInflation
public import TauTrack.Corners.InertTwists.GeometricExplicit
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.Geometry.Hodge.Decomposition
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.NumberTheory.Supernatural
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauTrack.Corners.InertTwists.BipartiteDescent
import all TauTrack.Corners.InertTwists.ClassInflation
import all TauTrack.Corners.InertTwists.CyclicIndex
import all TauTrack.Corners.InertTwists.GeometricExplicit
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.Szpiro.SelmerDual11

/-!
# Everywhere locally trivial classes from a cyclic point lattice

The local proof adapts the restriction calculation in
`Kolyvagin/UnramifiedGood`. It works in residue characteristic p too.
On the twist side we use the geometric change of coordinates and the
surjection from the quadratic Selmer group onto the quadratic Ш layer.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauTrack.Kolyvagin NumberField
open TauCeti.ClassFieldTheory NumberField.InfinitePlace
open scoped NumberField Classical AdicCompletionExtension
open IsDedekindDomain ValuativeRel Module

noncomputable section
namespace TauTrack.Corners.InertTwists.Capitulation.Chart

variable {K M : Type} [Field K] [AddCommGroup M] {p : ℕ} [hp : Fact p.Prime]
    {V : WeierstrassCurve K} (C : Chart V p M)

set_option maxHeartbeats 1000000

section Local
variable {L : Type} [Field L] [Algebra K L]
    (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)

def Split : Prop := ∀ g : AbsoluteGaloisGroup L, absoluteGaloisGroupMap ρ g ∈ C.χ.ker

theorem split_zero (hs : C.Split ρ) (x : M) : V.pointRes ρ (C.inflate x) = 0 := by
  change V.pointRes ρ (H1pi _ _ (C.cocycle x)) = 0
  rw [V.pointRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply,
    explicitMap1_mk, ← map_zero (H1pi _ _)]
  congr 1
  refine Subtype.ext (funext fun g => ?_)
  change V.pointCoeffBaseChange ρ ((C.cocycle x).val (absoluteGaloisGroupMap ρ g)) = 0
  rw [C.at_kernel _ (hs g), map_zero]

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

def GoodUnramified : Prop :=
  (∃ _ : IsIntegral 𝒪[L] (V⁄L), (integralModel 𝒪[L] (V⁄L)).IsElliptic) ∧
    ∀ g ∈ separableClosureInertiaSubgroup L, absoluteGaloisGroupMap ρ g ∈ C.χ.ker

theorem good_zero (h2 : (2 : L) ≠ 0) (hu : C.GoodUnramified ρ) (x : M) :
    V.pointRes ρ (C.inflate x) = 0 := by
  obtain ⟨⟨hi,he⟩,hu⟩ := hu
  have hop : IsOpen (C.χ.ker : Set (AbsoluteGaloisGroup K)) := by
    have hh : (C.χ.ker : Set (AbsoluteGaloisGroup K)) =
        (fun g => (C.χ g).toAdd.val) ⁻¹' {0} := by
      ext g
      simp [MonoidHom.mem_ker]
    rw [hh]
    exact (isOpen_discrete _).preimage C.cont
  change V.pointRes ρ (H1pi _ _ (C.cocycle x)) = 0
  rw [V.pointRes_eq_explicitMap1,H1pi,QuotientAddGroup.mk'_apply,explicitMap1_mk]
  have key : ∀ z : Z1 (AbsoluteGaloisGroup L) (V⁄L).PointCoeff,
      (∀ g, z.val g = V.pointCoeffBaseChange ρ ((C.cocycle x).val (absoluteGaloisGroupMap ρ g))) →
      (z : H1 (AbsoluteGaloisGroup L) (V⁄L).PointCoeff) = 0 := by
    intro z hz
    refine H1pi_eq_zero_iff.2 (mem_B1_iff.2 ?_)
    obtain ⟨hc,hz'⟩ := mem_Z1_iff.1 z.property
    refine Unramified.isCoboundary₁_of_unramified_of_good (V⁄L) h2 hz' hc
      (C.χ.ker.comap (absoluteGaloisGroupMap ρ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K))
      (hop.preimage (absoluteGaloisGroupMap ρ).continuous) (fun g hg => hu g hg)
      fun g hg => ?_
    have hm : absoluteGaloisGroupMap ρ g ∈ C.χ.ker := hg
    rw [hz, C.at_kernel _ hm, map_zero]
  exact key _ fun _ => rfl

end Local

variable [NumberField K] [IsTotallyComplex K]

/-- A condition only on decomposition groups and the local models of V. -/
def Places : Prop := ∀ w : HeightOneSpectrum (𝓞 K),
  C.Split (L := w.adicCompletion K) (placeEmb (Sum.inl w)) ∨
  C.GoodUnramified (L := w.adicCompletion K) (placeEmb (Sum.inl w))

theorem locally_trivial (h : C.Places) (x : M ⧸ Difference C.s) :
    C.embedding x ∈ V.shafarevichTateGroup (placeEmb (K := K)) := by
  obtain ⟨x,rfl⟩ := (Difference C.s).mkQ_surjective x
  apply (V.mem_shafarevichTateGroup_iff _).mpr
  rintro (w|w)
  · rcases h w with hs|hu
    · exact C.split_zero _ hs x
    · exact C.good_zero _ (by norm_num) hu x
  · have : Subsingleton (AbsoluteGaloisGroup w.Completion) :=
      subsingleton_absoluteGaloisGroup_of_isComplex w (IsTotallyComplex.isComplex w)
    apply C.split_zero (L := w.Completion) _ _ x
    intro g
    rw [Subsingleton.elim g 1, map_one]
    exact one_mem _

def intoSha (h : C.Places) : (M ⧸ Difference C.s) →+
    AddSubgroup.torsionBy (V.shafarevichTateGroup (placeEmb (K := K))) p :=
  (C.embedding.codRestrict _ (C.locally_trivial h)).codRestrict _ (by
    intro x
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    rw [← map_nsmul, quotient_killed C.s C.period C.fixed, map_zero])

theorem intoSha_injective (h : C.Places) : Function.Injective (C.intoSha h) :=
  fun _ _ he => C.embedding_injective (congrArg (fun t => t.val.val) he)

variable {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
    [IsGalois ℚ K] (D : Chart (E⁄K) p M)

theorem twist_dvd (h : D.Places) (b : OddBase E) (hw : Nat.card W.toAffine.Point = 2)
    (hp2 : p ≠ 2) (hK : finrank ℚ K = 2)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) {g : AbsoluteGaloisGroup ℚ}
    (hg : g ∉ σ.fieldRange.fixingSubgroup) (hgg : g*g = 1)
    (t : SelmerTwist σ g E W (p^1)) :
    Nat.card (M ⧸ Difference D.s) ∣ Nat.card (AddSubgroup.torsionBy W.sha (p : ℤ)) := by
  have a := AddSubgroup.card_dvd_of_injective _ (D.intoSha_injective h)
  have hu : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  have c := a.trans (AddSubgroup.card_dvd_of_surjective
    ((E⁄K).selmerShaMap_surjective (placeEmb (K := K)) hu))
  have e := t.shaLayer hK hg hgg hp2 b.1 (b.2 _ (hp.out.odd_of_ne_two hp2)) hw
  have hc := Nat.card_congr e.toEquiv
  rw [pow_one,pow_one] at hc
  exact hc ▸ c

/-- The point rank controls the rational twist layer. The exponent is
exact for the source, and gives a divisibility at the target. -/
theorem rank_lower [Module.Free ℤ M] [Module.Finite ℤ M]
    (h : D.Places) (base : OddBase E) (hw : Nat.card W.toAffine.Point = 2)
    (hp2 : p ≠ 2) (hK : finrank ℚ K = 2)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) {g : AbsoluteGaloisGroup ℚ}
    (hg : g ∉ σ.fieldRange.fixingSubgroup) (hgg : g*g = 1)
    {t n : ℚ} (ht : W = E.quadraticTwistOf t n)
    (a : K) (ha : a^2 = algebraMap ℚ K (t^2-4*n)) (hga : g (σ a) ≠ σ a) :
    ∃ r : ℕ, finrank ℤ M = r * (p-1) ∧
      Nat.card (M ⧸ Difference D.s) = p^r ∧
      p^r ∣ Nat.card (AddSubgroup.torsionBy W.sha (p : ℤ)) := by
  obtain ⟨r,hr,⟨e⟩⟩ := quotient_structure D.s D.period D.fixed
  have hc : Nat.card (M ⧸ Difference D.s) = p^r := by
    rw [Nat.card_congr e.toEquiv]
    simp
  refine ⟨r,hr,hc,?_⟩
  rw [← hc]
  exact D.twist_dvd h base hw hp2 hK σ hg hgg (SelmerTwist.ofRoot σ ht a ha hga _)

end TauTrack.Corners.InertTwists.Capitulation.Chart
