module

public import TauTrack.Kolyvagin.JointImage
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.Normal.Closure
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauTrack.Cohomology.Parabolic
import all TauTrack.FontaineLaffaille.OmegaTwo
import all TauTrack.Kolyvagin.JointImage
import all TauTrack.Siegel.Hodge

/-!
# The finite Galois extension cut out by two cocycles

Let `K/k` be a finite extension embedded in `kˢ` by `σ₀`, `E/k` an elliptic curve and `z₁, z₂`
continuous cocycles on `G_K` with values in `E(Kˢ)[p]`. The elements of `G_K` acting trivially on
`E[p]` on which both cocycles vanish form an open subset `V`; its image in `G_k` is open, since
`G_K` is open in `G_k`. Hence (Krull) it contains the fixing group of a finite extension, and of
its normal closure `M`.

**Theorem** (`exists_isGalois_forall_mem_fixingSubgroup`). There is a finite Galois extension
`M/k` inside `kˢ` such that every `g ∈ G_M` lies in `G_K`, acts trivially on `E[p]`, and has
`z₁(g) = z₂(g) = 0`. Then `z₁, z₂` factor through `Gal(M/k)`, and Chebotarev's theorem for `M/k`
chooses Frobenius elements in prescribed classes.

**Also** (`torsionCoeffBaseChange_bijective_of_isUnit`). Along any embedding `τ : Kˢ → Lˢ` of
separable closures, `E(Kˢ)[m] → E(Lˢ)[m]` is injective, hence bijective when `m` is invertible
in both fields, since both sides have `m²` points.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology

section BaseChange

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)
  (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

open scoped Classical in
/-- `E(Kˢ) → E(Lˢ)` is injective along any embedding of separable closures. -/
theorem pointCoeffBaseChange_injective : Function.Injective (W.pointCoeffBaseChange τ) := by
  simp only [pointCoeffBaseChange, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom]
  exact (W⁄L).pointCoeffEquiv.injective.comp <| (AddEquiv.cast _).injective.comp <|
    (Affine.Point.map_injective _).comp W.pointCoeffEquiv.symm.injective

/-- `E(Kˢ)[m] → E(Lˢ)[m]` is injective along any embedding of separable closures. -/
theorem torsionCoeffBaseChange_injective (m : ℕ) :
    Function.Injective (W.torsionCoeffBaseChange τ m) := fun P Q h =>
  Subtype.ext (pointCoeffBaseChange_injective W τ (by simpa using congrArg Subtype.val h))

/-- **`E(Kˢ)[m] → E(Lˢ)[m]` is bijective** when `m` is invertible in `K` and in `L`. -/
theorem torsionCoeffBaseChange_bijective_of_isUnit [W.IsElliptic] {m : ℕ} (hK : IsUnit (m : K))
    (hL : IsUnit (m : L)) : Function.Bijective (W.torsionCoeffBaseChange τ m) := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hK
  have : NeZero m := ⟨hm⟩
  refine (torsionCoeffBaseChange_injective W τ m).bijective_of_nat_card_le ?_
  rw [(W⁄L).natCard_torsionCoeff hL, W.natCard_torsionCoeff hK]

/-- An element of `G_L` whose image in `G_K` fixes `E(Kˢ)[m]` fixes `E(Lˢ)[m]`. -/
theorem smul_eq_self_of_absoluteGaloisGroupMap {m : ℕ}
    (hbij : Function.Bijective (W.torsionCoeffBaseChange τ m)) {g : AbsoluteGaloisGroup L}
    (hg : ∀ P : W.TorsionCoeff m, absoluteGaloisGroupMap τ g • P = P)
    (Q : (W⁄L).TorsionCoeff m) : g • Q = Q := by
  obtain ⟨P, rfl⟩ := hbij.2 Q
  rw [← torsionCoeffBaseChange_smul, hg]

/-- An element of `G_L` fixing `E(Lˢ)[m]` has image in `G_K` fixing `E(Kˢ)[m]`. -/
theorem absoluteGaloisGroupMap_smul_eq_self {m : ℕ} {g : AbsoluteGaloisGroup L}
    (hg : ∀ Q : (W⁄L).TorsionCoeff m, g • Q = Q) (P : W.TorsionCoeff m) :
    absoluteGaloisGroupMap τ g • P = P := by
  apply torsionCoeffBaseChange_injective W τ m
  rw [torsionCoeffBaseChange_smul, hg]

end BaseChange

section Field

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
  (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic] (p : ℕ)
  [Fact p.Prime]

/-- **A finite Galois extension through which two cocycles factor.** -/
theorem exists_isGalois_forall_mem_fixingSubgroup
    (z₁ z₂ : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) :
    ∃ M : IntermediateField k (SeparableClosure k), FiniteDimensional k M ∧ IsGalois k M ∧
      ∀ g ∈ M.fixingSubgroup, ∃ hg : g ∈ σ₀.fieldRange.fixingSubgroup,
        (absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨g, hg⟩ ∈ torsionKernel (W⁄K) p ∧
        (z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
          ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨g, hg⟩) = 0 ∧
        (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
          ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨g, hg⟩) = 0 := by
  set e := absoluteGaloisGroupEquivFixingSubgroup k K σ₀
  let V : Set (AbsoluteGaloisGroup K) := (torsionKernel (W⁄K) p : Set (AbsoluteGaloisGroup K)) ∩
    ((z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) ⁻¹' {0} ∩
      (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) ⁻¹' {0})
  have hV : IsOpen V := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · have h : (torsionKernel (W⁄K) p : Set (AbsoluteGaloisGroup K)) =
          ⋂ P : (W⁄K).TorsionCoeff p, {h | h • P = P} := by
        ext h
        simp [mem_fixingSubgroup_iff]
      rw [h]
      exact isOpen_iInter_of_finite fun P =>
        (isOpen_discrete {P}).preimage (continuous_id.smul continuous_const)
    · exact (isOpen_discrete _).preimage (mem_Z1_iff.1 z₁.2).1
    · exact (isOpen_discrete _).preimage (mem_Z1_iff.1 z₂.2).1
  have hNopen : IsOpen (σ₀.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup k)) := by
    have : FiniteDimensional k σ₀.fieldRange :=
      (AlgEquiv.ofInjectiveField σ₀).toLinearEquiv.finiteDimensional
    exact IntermediateField.fixingSubgroup_isOpen _
  let S : Set (AbsoluteGaloisGroup k) := Subtype.val '' (e.symm ⁻¹' V)
  have hS : S ∈ nhds 1 := by
    refine IsOpen.mem_nhds (hNopen.isOpenMap_subtypeVal _ (hV.preimage e.symm.continuous))
      ⟨1, ?_, rfl⟩
    simp only [Set.mem_preimage, map_one]
    exact ⟨one_mem _, groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 z₁.2).2,
      groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 z₂.2).2⟩
  obtain ⟨L, hL, hLS⟩ := (krullTopology_mem_nhds_one_iff k (SeparableClosure k) S).1 hS
  have := hL
  refine ⟨IntermediateField.normalClosure k L (SeparableClosure k), inferInstance, inferInstance,
    fun g hg => ?_⟩
  have hgL : g ∈ L.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (IntermediateField.le_normalClosure L) hg
  obtain ⟨x, hx, rfl⟩ := hLS hgL
  exact ⟨x.2, hx.1, hx.2.1, hx.2.2⟩

end Field

end TauTrack.Kolyvagin
