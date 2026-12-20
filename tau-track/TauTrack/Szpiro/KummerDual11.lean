module

public import TauTrack.Szpiro.KernelPoint11
public import TauTrack.S56.Sha27ThreeRelaxedClass
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
import all TauTrack.S56.Sha27ThreeMuEquiv
import all Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# `H¹(ℚ, E₁[φ̂]) ≅ ℚˣ/ℚˣ⁵`, compatibly with restriction

**Theorem** (Kummer theory for the dual of `φ : 11a3 → 11a1`). Let `n = deg φ = 5`. The
isomorphism `E₁(ℚˢ)[φ̂] ≅ μₙ`, `Q ↦ e_φ(A, Q)` (`KernelPoint.weilDualEquiv`), and the Kummer
isomorphism give

`H¹(G_ℚ, E₁[φ̂]) ≅ H¹(G_ℚ, μₙ) ≅ ℚˣ/ℚˣⁿ` (`h1WeilDual`, `kummerSelmerEquiv`).

For every field `L ⊇ ℚ` and embedding `τ : ℚˢ → Lˢ`, in particular for every completion `ℚ_v`, the
same construction over `L` (`localWeilDual`, `h1LocalWeilDual`) makes the square with the
restriction maps commute: the restriction of a class with Kummer element `a ∈ ℚˣ` is the Kummer
class of the image of `a` in `Lˣ` (`h1LocalWeilDual_kerRes_eq_kummerMap`).

## The argument

Over `L` the coefficient map `E₁(ℚˢ)[φ̂] → E₁(Lˢ)[φ̂]` applies `τ` to coordinates; it is injective,
and both sides have `n` elements (`natCard_kerCoeff_eq_degree`), so it is bijective
(`kerCoeffBaseChange_dual_bijective`); likewise for `μₙ(ℚˢ) → μₙ(Lˢ)`. Transporting
`weilDualEquiv` through these bijections gives a `G_L`-equivariant isomorphism over `L` commuting
with base change by construction; `H¹` is functorial for commuting squares of compatible pairs
(`explicitMap1_explicitMap1_of_comp_eq`), and the Kummer isomorphism is natural for restriction
(`explicitMap1_kummerMap`).

## Classical links

* This is the identification `H¹(ℚ, μ₅) = ℚˣ/ℚˣ⁵` underlying every `5`-isogeny descent with a
  kernel `≅ μ₅` (Cassels, *Lectures on Elliptic Curves*, for `2`-isogenies; Schaefer–Stoll 2004
  in general).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny TauCeti.ContCohomology

namespace TauTrack.Szpiro.KernelPoint

open TauTrack.S52 TauTrack.BSDLadder.Velu11
open TauCeti.WorkedExamples (curve11a2 curve11a3)

/-! ## The global identification -/

/-- **`H¹(G_ℚ, E₁[φ̂]) ≅ H¹(G_ℚ, μ₅)`**, induced by `Q ↦ e_φ(A, Q)` (S56 `h1WeilDualAt`). -/
noncomputable def h1WeilDual :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11.dual).KerCoeff ≃+
      H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ phi11.degree) :=
  S56.Sha27Three.h1WeilDualAt phi11 isUnit_degree_phi11 kerPoint smul_kerPoint zmultiples_kerPoint

/-- **`ℚˣ/ℚˣ⁵ ≅ H¹(G_ℚ, E₁[φ̂])`** for `φ̂ : 11a1 → 11a3`. -/
noncomputable def kummerSelmerEquiv :
    powerClassQuotient ℚˣ phi11.degree ≃*
      Multiplicative (H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11.dual).KerCoeff) :=
  (kummerIso ℚ phi11.degree isUnit_degree_phi11).trans
    (AddEquiv.toMultiplicative h1WeilDual.symm)

theorem kummerSelmerEquiv_mk (a : ℚˣ) :
    h1WeilDual (kummerSelmerEquiv (QuotientGroup.mk a)).toAdd =
      (kummerMap ℚ phi11.degree isUnit_degree_phi11 a).toAdd := by
  simp [kummerSelmerEquiv]

/-- Every class of `H¹(G_ℚ, E₁[φ̂])` has a Kummer element `a ∈ ℚˣ`. -/
theorem exists_kummerMap_eq_h1WeilDual
    (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11.dual).KerCoeff) :
    ∃ a : ℚˣ, (kummerMap ℚ phi11.degree isUnit_degree_phi11 a).toAdd = h1WeilDual c := by
  obtain ⟨a, ha⟩ := kummerMap_surjective isUnit_degree_phi11 (Multiplicative.ofAdd (h1WeilDual c))
  exact ⟨a, by rw [ha, toAdd_ofAdd]⟩

/-! ## Over an extension `L` of `ℚ` -/

section Local

variable {L : Type*} [Field L] [Algebra ℚ L] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L)

omit [Algebra ℚ L] in
theorem charZero_of_algebra [Algebra ℚ L] : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℚ L).injective

theorem isUnit_degree_phi11_L : IsUnit (phi11.degree : L) := by
  have := charZero_of_algebra (L := L)
  rw [degree_phi11]
  exact isUnit_iff_ne_zero.2 (by norm_num)

theorem degree_phi11_dual_baseChange : (phi11.dual.baseChange L).degree = 5 := by
  rw [show (phi11.dual.baseChange L).degree = phi11.dual.degree from degree_map _ _, degree_dual,
    degree_phi11]

instance isSeparable_phi11_dual_baseChange :
    Algebra.IsSeparable (phi11.dual.baseChange L).fieldPullback.fieldRange
      ((curve11a2.baseChange ℚ)⁄L).toAffine.FunctionField := by
  have := charZero_of_algebra (L := L)
  refine (((phi11.dual.baseChange L).isSeparable_dual_and_self_iff).2 ?_).2
  rw [degree_phi11_dual_baseChange]
  norm_num

/-- **`E₁(ℚˢ)[φ̂] → E₁(Lˢ)[φ̂]` is bijective.** -/
theorem kerCoeffBaseChange_dual_bijective :
    Function.Bijective (phi11.dual.kerCoeffBaseChange τ) := by
  have hinj : Function.Injective (phi11.dual.kerCoeffBaseChange τ) := fun x y h ↦
    Subtype.ext (S56.Sha27Three.pointCoeffBaseChange_injective _ τ (congrArg Subtype.val h))
  have hL : Nat.card (Hom.ofIsogeny (phi11.dual.baseChange L)).KerCoeff = 5 := by
    rw [natCard_kerCoeff_eq_degree, degree_phi11_dual_baseChange]
  have : Finite (Hom.ofIsogeny (phi11.dual.baseChange L)).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [hL]; norm_num)
  exact hinj.bijective_of_nat_card_le (by rw [hL, natCard_kerCoeff_phi11_dual])

/-- `E₁(ℚˢ)[φ̂] ≅ E₁(Lˢ)[φ̂]` along `τ`. -/
noncomputable def kerBaseChangeEquiv :
    (Hom.ofIsogeny phi11.dual).KerCoeff ≃+ (Hom.ofIsogeny (phi11.dual.baseChange L)).KerCoeff :=
  AddEquiv.ofBijective _ (kerCoeffBaseChange_dual_bijective τ)

/-- `μₙ(ℚˢ) ≅ μₙ(Lˢ)` along `τ`. -/
noncomputable def kummerBaseChangeEquiv :
    KummerCoeff ℚ phi11.degree ≃+ KummerCoeff L phi11.degree :=
  AddEquiv.ofBijective _
    (S56.Sha27Three.kummerCoeffBaseChange_bijective τ isUnit_degree_phi11 isUnit_degree_phi11_L)

/-- **`E₁(Lˢ)[φ̂] ≅ μₙ` over `L`**, transported from `weilDualEquiv` along `τ`. -/
noncomputable def localWeilDual :
    (Hom.ofIsogeny (phi11.dual.baseChange L)).KerCoeff ≃+ KummerCoeff L phi11.degree :=
  (kerBaseChangeEquiv τ).symm.trans (weilDualEquiv.trans (kummerBaseChangeEquiv τ))

theorem localWeilDual_kerCoeffBaseChange (x : (Hom.ofIsogeny phi11.dual).KerCoeff) :
    localWeilDual τ (phi11.dual.kerCoeffBaseChange τ x) =
      kummerCoeffBaseChange phi11.degree τ (weilDualEquiv x) := by
  have hx : phi11.dual.kerCoeffBaseChange τ x = kerBaseChangeEquiv τ x := rfl
  rw [localWeilDual, AddEquiv.trans_apply, hx, AddEquiv.symm_apply_apply, AddEquiv.trans_apply]
  rfl

theorem localWeilDual_smul (g : AbsoluteGaloisGroup L)
    (y : (Hom.ofIsogeny (phi11.dual.baseChange L)).KerCoeff) :
    localWeilDual τ (g • y) = g • localWeilDual τ y := by
  obtain ⟨x, rfl⟩ := (kerCoeffBaseChange_dual_bijective τ).2 y
  rw [← kerCoeffBaseChange_smul, localWeilDual_kerCoeffBaseChange,
    localWeilDual_kerCoeffBaseChange, weilDualEquiv_smul, kummerCoeffBaseChange_smul]

/-- **`H¹(G_L, E₁[φ̂]) ≅ H¹(G_L, μₙ)`.** -/
noncomputable def h1LocalWeilDual :
    H1 (AbsoluteGaloisGroup L) (Hom.ofIsogeny (phi11.dual.baseChange L)).KerCoeff ≃+
      H1 (AbsoluteGaloisGroup L) (KummerCoeff L phi11.degree) :=
  explicitCoeff1Equiv _ _ (localWeilDual τ) continuous_of_discreteTopology
    continuous_of_discreteTopology (localWeilDual_smul τ)

/-- **The square with restriction commutes**: `H¹(G_ℚ, E₁[φ̂]) → H¹(G_L, E₁[φ̂])` corresponds to
`H¹(G_ℚ, μₙ) → H¹(G_L, μₙ)`. -/
theorem h1LocalWeilDual_kerRes
    (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11.dual).KerCoeff) :
    h1LocalWeilDual τ (phi11.dual.kerRes τ c) =
      explicitMap1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ phi11.degree) (AbsoluteGaloisGroup L)
        (KummerCoeff L phi11.degree) (absoluteGaloisGroupMap τ)
        (kummerCoeffBaseChange phi11.degree τ) continuous_of_discreteTopology
        (kummerCoeffBaseChange_smul phi11.degree τ) (h1WeilDual c) := by
  exact explicitMap1_explicitMap1_of_comp_eq (G := AbsoluteGaloisGroup ℚ)
    (M := (Hom.ofIsogeny phi11.dual).KerCoeff) (H := AbsoluteGaloisGroup L)
    (N := (Hom.ofIsogeny (phi11.dual.baseChange L)).KerCoeff)
    (φ := absoluteGaloisGroupMap τ) (f := phi11.dual.kerCoeffBaseChange τ)
    (hf := continuous_of_discreteTopology) (hequiv := phi11.dual.kerCoeffBaseChange_smul τ)
    (K := AbsoluteGaloisGroup L) (P := KummerCoeff L phi11.degree)
    (ψ := ContinuousMonoidHom.id _) (q := (localWeilDual τ).toAddMonoidHom)
    (hq := continuous_of_discreteTopology) (hequivq := fun g y ↦ localWeilDual_smul τ g y)
    (φ' := ContinuousMonoidHom.id _) (f' := weilDualEquiv.toAddMonoidHom)
    (hf' := continuous_of_discreteTopology) (hequiv' := weilDualEquiv_smul)
    (ψ' := absoluteGaloisGroupMap τ) (q' := kummerCoeffBaseChange phi11.degree τ)
    (hq' := continuous_of_discreteTopology) (hequivq' := kummerCoeffBaseChange_smul _ τ)
    (by ext; rfl) (AddMonoidHom.ext fun x ↦ localWeilDual_kerCoeffBaseChange τ x) c

/-- **Restriction of a class with Kummer element `a` is the Kummer class of `a` in `L`.** -/
theorem h1LocalWeilDual_kerRes_eq_kummerMap
    (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny phi11.dual).KerCoeff) (a : ℚˣ)
    (ha : (kummerMap ℚ phi11.degree isUnit_degree_phi11 a).toAdd = h1WeilDual c) :
    h1LocalWeilDual τ (phi11.dual.kerRes τ c) =
      (kummerMap L phi11.degree isUnit_degree_phi11_L
        (Units.map (algebraMap ℚ L : ℚ →* L) a)).toAdd := by
  rw [h1LocalWeilDual_kerRes, ← ha, explicitMap1_kummerMap]

end Local

end TauTrack.Szpiro.KernelPoint
