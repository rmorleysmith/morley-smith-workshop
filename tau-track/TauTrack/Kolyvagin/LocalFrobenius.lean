module

public import TauTrack.Kolyvagin.LocalInvolution
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.RamificationIndex
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.RepresentationTheory.Continuous.Subrepresentation
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import all TauTrack.Kolyvagin.LocalInvolution

/-!
# Frobenius and inertia at a Kolyvagin prime

Two local inputs of `TauTrack.Kolyvagin.lagrangianInvolution_galoisConj`, for an unramified
quadratic extension `F/k` of nonarchimedean local fields embedded in `kˢ` by `σ₀`.

* **The square of Frobenius.** If `Φ ∈ G_k` maps to the arithmetic Frobenius of the unramified
  quotient of `G_k`, then `Φ²` fixes `σ₀(F)`, and the element of `G_F` it defines maps to the
  arithmetic Frobenius of the unramified quotient of `G_F`. The proof compares both elements with
  the image in `G_k` of an arithmetic Frobenius lift of `F`, which acts on `k^{ur}` as `Frob_k ^ f`
  with `f = f(F/k) = 2`, and absorbs the difference into inertia: when `e(F/k) = 1`, the inertia
  group of `k` is the image of that of `F`.
* **Inertia at good reduction.** If the Weierstrass equation over `F` is integral with unit
  discriminant and `m` is a unit in the residue field, inertia acts trivially on `E(Fˢ)[m]`
  (Silverman VII.4.1), from Tau Ceti's statement for division points of rational points, applied
  to the point `0`.

## Main results

* `TauTrack.Kolyvagin.exists_mem_separableClosureInertiaSubgroup_eq`: for `e(F/k) = 1`, every
  element of the inertia group of `k` is the image of one of `F`.
* `TauTrack.Kolyvagin.exists_eq_mul_self_unramifiedQuotientFrobenius`,
  `TauTrack.Kolyvagin.mul_self_mem_fixingSubgroup`,
  `TauTrack.Kolyvagin.frobSq_eq_unramifiedQuotientFrobenius`: the square of a Frobenius of `k` is a
  Frobenius of `F`.
* `TauTrack.Kolyvagin.smul_torsionCoeff_eq_self_of_mem_inertia`: inertia fixes `E(Fˢ)[m]` at
  good reduction.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti IntermediateField ValuativeRel

section FrobeniusSquare

variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra k F] [ValuativeExtension k F] [FiniteDimensional k F]
  (σ₀ : F →ₐ[k] SeparableClosure k)

/-- **Inertia along an unramified extension.** If `e(F/k) = 1`, every element of the inertia group
of `k` is the image of an element of the inertia group of `F`. -/
theorem exists_mem_separableClosureInertiaSubgroup_eq (he : ramificationIndex k F = 1)
    {i : AbsoluteGaloisGroup k} (hi : i ∈ separableClosureInertiaSubgroup k) :
    ∃ s ∈ separableClosureInertiaSubgroup F,
      (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ s : AbsoluteGaloisGroup k) = i := by
  rw [separableClosureInertiaSubgroup_def] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  rw [← map_absoluteGaloisGroupExtend_inertiaSubgroup_of_ramificationIndex_eq_one σ₀ he] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  exact ⟨absoluteGaloisGroupRestrictEquiv F t, ⟨t, ht, rfl⟩,
    (absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend k F σ₀ t).symm⟩

/-- **The square of Frobenius is a Frobenius of the quadratic unramified extension.** If
`e(F/k) = 1`, `f(F/k) = 2` and `Φ ∈ G_k` maps to the arithmetic Frobenius of the unramified
quotient of `G_k`, then `Φ²` is the image of an element of `G_F` mapping to the arithmetic Frobenius
of the unramified quotient of `G_F`. -/
theorem exists_eq_mul_self_unramifiedQuotientFrobenius (he : ramificationIndex k F = 1)
    (hf : inertiaDegree k F = 2) {Φ : AbsoluteGaloisGroup k}
    (hΦ : (Φ : AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) =
      unramifiedQuotientFrobenius k) :
    ∃ g : AbsoluteGaloisGroup F,
      (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ g : AbsoluteGaloisGroup k) = Φ * Φ ∧
        (g : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
          unramifiedQuotientFrobenius F := by
  obtain ⟨ΦF, hΦF⟩ := exists_isArithFrobeniusLift F
  set Ψ := absoluteGaloisGroupRestrictEquiv F ΦF
  have hΨ : (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ Ψ : AbsoluteGaloisGroup k) =
      absoluteGaloisGroupRestrictEquiv k (absoluteGaloisGroupExtend k F σ₀ ΦF) :=
    (absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend k F σ₀ ΦF).symm
  -- In the unramified quotient `ℤ̂` of `G_k`, both the image of `Ψ` and `Φ²` are `2`.
  have hq : ((absoluteGaloisGroupEquivFixingSubgroup k F σ₀ Ψ : AbsoluteGaloisGroup k) :
      AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) =
        ((Φ * Φ : AbsoluteGaloisGroup k) :
          AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) := by
    apply (quotientSeparableClosureInertiaSubgroupEquivZHat k).injective
    rw [hΨ, quotientSeparableClosureInertiaSubgroupEquivZHat_mk,
      ContinuousMulEquiv.symm_apply_apply, hΦF.unramifiedZHatHom_absoluteGaloisGroupExtend σ₀, hf,
      QuotientGroup.mk_mul, map_mul, hΦ,
      quotientSeparableClosureInertiaSubgroupEquivZHat_unramifiedQuotientFrobenius, pow_two]
  rw [QuotientGroup.eq] at hq
  obtain ⟨s, hs, hse⟩ := exists_mem_separableClosureInertiaSubgroup_eq σ₀ he hq
  refine ⟨Ψ * s, ?_, ?_⟩
  · rw [map_mul, Subgroup.coe_mul, hse, mul_inv_cancel_left]
  · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff s).2 hs, mul_one,
      unramifiedQuotientFrobenius_eq_mk_of_isArithFrobeniusLift hΦF]

/-- If `e(F/k) = 1`, `f(F/k) = 2` and `Φ` is a Frobenius of `k`, then `Φ²` fixes `σ₀(F)`. -/
theorem mul_self_mem_fixingSubgroup (he : ramificationIndex k F = 1)
    (hf : inertiaDegree k F = 2) {Φ : AbsoluteGaloisGroup k}
    (hΦ : (Φ : AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) =
      unramifiedQuotientFrobenius k) :
    Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup := by
  obtain ⟨g, hg, -⟩ := exists_eq_mul_self_unramifiedQuotientFrobenius σ₀ he hf hΦ
  exact hg ▸ (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ g).2

end FrobeniusSquare

section FrobeniusSquareElement

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra k F] [ValuativeExtension k F] [FiniteDimensional k F]
  (σ₀ : F →ₐ[k] SeparableClosure k)

/-- **`frobSq` is a Frobenius of `F`.** If `e(F/k) = 1`, `f(F/k) = 2` and `Φ` is a Frobenius of
`k`, the element of `G_F` defined by `Φ²` maps to the arithmetic Frobenius of the unramified
quotient of `G_F`. This is the hypothesis `hFrob` of
`TauTrack.Kolyvagin.lagrangianInvolution_galoisConj`. -/
theorem frobSq_eq_unramifiedQuotientFrobenius (he : ramificationIndex k F = 1)
    (hf : inertiaDegree k F = 2) {Φ : AbsoluteGaloisGroup k}
    (hΦ : (Φ : AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) =
      unramifiedQuotientFrobenius k)
    (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) :
    (frobSq σ₀ Φ hΦN : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F := by
  obtain ⟨g, hg, hgF⟩ := exists_eq_mul_self_unramifiedQuotientFrobenius σ₀ he hf hΦ
  have hfg : frobSq σ₀ Φ hΦN = g := by
    apply (absoluteGaloisGroupEquivFixingSubgroup k F σ₀).injective
    apply Subtype.ext
    rw [coe_frobSq, hg]
  rw [hfg, hgF]

end FrobeniusSquareElement

section GoodReduction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Inertia fixes the `m`-torsion at good reduction** (Silverman VII.4.1). If the equation `W`
over `F` is integral with unit discriminant and `m` is a unit in the residue field, the inertia
group of `F` acts trivially on `E(Fˢ)[m]`. This is the hypothesis `hI` of
`TauTrack.Kolyvagin.lagrangianInvolution_galoisConj`. -/
theorem smul_torsionCoeff_eq_self_of_mem_inertia (W : WeierstrassCurve F) [IsIntegral 𝒪[F] W]
    [(integralModel 𝒪[F] W).IsElliptic] {m : ℕ} (hm : (m : 𝓀[F]) ≠ 0)
    {σ : AbsoluteGaloisGroup F} (hσ : σ ∈ separableClosureInertiaSubgroup F)
    (P : W.TorsionCoeff m) : σ • P = P := by
  classical
  rw [separableClosureInertiaSubgroup_def] at hσ
  obtain ⟨σ', hσ', rfl⟩ := hσ
  apply Subtype.ext
  rw [coe_smul_torsionCoeff]
  refine smul_pointCoeff_eq_self_of_mem_inertiaSubgroup hm (P := 0) ?_ hσ'
  rw [map_zero]
  exact AddSubgroup.torsionBy.nsmul_iff.1 P.2

end GoodReduction

end TauTrack.Kolyvagin
