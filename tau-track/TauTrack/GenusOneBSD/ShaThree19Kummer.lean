/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GenusOneBSD.ShaThree19Local
public import TauTrack.Szpiro.KernelPoint11
public import TauTrack.S56.Sha27ThreeMuEquiv
public import TauTrack.S56.Sha27ThreeRelaxedClass
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import all TauTrack.S56.Sha27ThreeMuEquiv
import all Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Kernel of `φ : 19a3 → 19a1` and Kummer duality `H¹(ℚ, E₁[φ̂]) ≃ ℚˣ/ℚˣ³`

This module mirrors `Szpiro/KernelPoint11.lean` and `Szpiro/KummerDual11.lean` for Vélu's
3-isogeny `isogeny19 : 19a3 → 19a1`:

1. **Kernel of `φ`**: `A19 = (0, 0)` generates `E₃(ℚˢ)[φ] ≅ ℤ/3`, with trivial `G_ℚ`-action
   (`smul_kerCoeff_isogeny19`, `zmultiples_kerPoint19`).
2. **Weil duality**: `Q ↦ e_φ(A19, Q)` gives a `G_ℚ`-equivariant isomorphism
   `weilDualEquiv19 : E₁(ℚˢ)[φ̂] ≃+ μ₃`, inducing `h1WeilDual19 : H¹(G_ℚ, E₁[φ̂]) ≃+ H¹(G_ℚ, μ₃)`
   and `kummerSelmerEquiv19 : ℚˣ/ℚˣ³ ≃* H¹(G_ℚ, E₁[φ̂])`.
3. **Compatibility with localization**: for every field `L ⊇ ℚ` and embedding `τ : ℚˢ → Lˢ`,
   `h1LocalWeilDual19_kerRes_eq_kummerMap` identifies the restriction of a class with Kummer
   element `a ∈ ℚˣ` with the Kummer class of `a` in `L`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny TauCeti.ContCohomology
open TauTrack.BSDLadder TauTrack.Szpiro.KernelPoint

namespace TauTrack.GenusOneBSD.ShaThree19

/-! ### 1. The kernel of `φ : 19a3 → 19a1` -/

/-- **`ker φ ∩ E₃(ℚ) = ⟨A19⟩`** for `isogeny19 : 19a3 → 19a1`. -/
theorem pointMap_isogeny19_eq_zero_iff (P : W19a3.Point) :
    (Hom.ofIsogeny isogeny19).pointMap P = 0 ↔ Point.equivBaseChangeSelf W19a3 P ∈ Φ19 := by
  rw [← pointMap_veluIsogeny_eq_zero_iff, isogeny19, ← Hom.ofIsogeny_comp_ofIsogeny,
    Hom.comp_pointMap]
  set Q := (Hom.ofIsogeny (veluIsogeny W19a3 Φ19)).pointMap P
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Hom.pointMap_zero]⟩
  have hinv := Isogeny.variableChangeIsogeny_inv_comp (1 : VariableChange ℚ)
    one_smul_veluCurve_Φ19 (by rw [inv_one, one_smul, ← one_smul_veluCurve_Φ19, one_smul])
  have h' := congrArg (fun f ↦ (Hom.ofIsogeny f).pointMap Q) hinv
  simp only [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, h, Hom.pointMap_zero] at h'
  rw [← Hom.id_def, Hom.id_pointMap] at h'
  exact h'.symm

/-- The point `A19 = (0, 0)` of `E₃(ℚ)`. -/
noncomputable def A19₀ : W19a3.Point := (Point.equivBaseChangeSelf W19a3).symm A19

theorem A19₀_ne_zero : A19₀ ≠ 0 := fun h ↦ A19_ne_zero (by
  rw [← (Point.equivBaseChangeSelf W19a3).apply_symm_apply A19, ← A19₀, h, map_zero])

/-- **`φ(A19) = O`.** -/
theorem pointMap_isogeny19_A19₀ : (Hom.ofIsogeny isogeny19).pointMap A19₀ = 0 :=
  (pointMap_isogeny19_eq_zero_iff A19₀).2 (by
    rw [A19₀, AddEquiv.apply_symm_apply]
    exact AddSubgroup.mem_zmultiples A19)

/-! ### 2. The Galois modules `E₃[φ]` and `E₁[φ̂]` -/

instance instIsSeparableIsogeny19 :
    Algebra.IsSeparable isogeny19.fieldPullback.fieldRange W19a3.FunctionField :=
  ((isogeny19.isSeparable_dual_and_self_iff).2 (by rw [degree_isogeny19]; norm_num)).2

instance instIsSeparableDualIsogeny19 :
    Algebra.IsSeparable isogeny19.dual.fieldPullback.fieldRange W19a1.FunctionField :=
  ((isogeny19.isSeparable_dual_and_self_iff).2 (by rw [degree_isogeny19]; norm_num)).1

/-- `deg φ = 3` is invertible in `ℚ`. -/
theorem isUnit_degree_isogeny19 : IsUnit (isogeny19.degree : ℚ) := by
  rw [degree_isogeny19]
  exact isUnit_iff_ne_zero.2 (by norm_num)

/-- **The kernel point** `A19 ∈ E₃(ℚˢ)[φ]`. -/
noncomputable def kerPoint19 : (Hom.ofIsogeny isogeny19).KerCoeff :=
  ⟨(curve19a3.baseChange ℚ).basePointCoeff A19₀, by
    classical
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, Hom.pointCoeffMap_basePointCoeff]
    exact (congrArg _ pointMap_isogeny19_A19₀).trans (map_zero _)⟩

theorem kerPoint19_ne_zero : kerPoint19 ≠ 0 := fun h ↦ A19₀_ne_zero <|
  (curve19a3.baseChange ℚ).basePointCoeff_injective <|
    (congrArg Subtype.val h).trans (map_zero _).symm

theorem natCard_kerCoeff_isogeny19 : Nat.card (Hom.ofIsogeny isogeny19).KerCoeff = 3 := by
  rw [natCard_kerCoeff_eq_degree, degree_isogeny19]

theorem natCard_kerCoeff_isogeny19_dual : Nat.card (Hom.ofIsogeny isogeny19.dual).KerCoeff = 3 := by
  rw [isogeny19.natCard_kerCoeff_dual isUnit_degree_isogeny19, natCard_kerCoeff_isogeny19]

/-- **`E₃(ℚˢ)[φ] = ⟨A19⟩`**: a group of prime order `3` generated by `A19 ≠ O`. -/
theorem mem_zmultiples_kerPoint19 (P : (Hom.ofIsogeny isogeny19).KerCoeff) :
    P ∈ AddSubgroup.zmultiples kerPoint19 := by
  have : Fact (Nat.card (Hom.ofIsogeny isogeny19).KerCoeff).Prime :=
    ⟨by rw [natCard_kerCoeff_isogeny19]; exact Nat.prime_three⟩
  rcases (AddSubgroup.zmultiples kerPoint19).eq_bot_or_eq_top_of_prime_card with h | h
  · exact absurd (AddSubgroup.zmultiples_eq_bot.1 h) kerPoint19_ne_zero
  · exact h ▸ AddSubgroup.mem_top P

theorem smul_kerPoint19 (σ : AbsoluteGaloisGroup ℚ) : σ • kerPoint19 = kerPoint19 :=
  Subtype.ext (smul_basePointCoeff _ σ A19₀)

/-- **`G_ℚ` acts trivially on `E₃(ℚˢ)[φ]`.** -/
theorem smul_kerCoeff_isogeny19 (σ : AbsoluteGaloisGroup ℚ)
    (P : (Hom.ofIsogeny isogeny19).KerCoeff) : σ • P = P := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (mem_zmultiples_kerPoint19 P)
  rw [smul_comm, smul_kerPoint19]

theorem zmultiples_kerPoint19 : AddSubgroup.zmultiples kerPoint19 = ⊤ :=
  eq_top_iff.2 fun P _ ↦ mem_zmultiples_kerPoint19 P

/-- `Q ↦ e_φ(A19, Q)` on `E₁(ℚˢ)[φ̂]`, a `G_ℚ`-equivariant map to `μ₃`. -/
noncomputable abbrev weilDual19 :
    (Hom.ofIsogeny isogeny19.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ]
      KummerCoeff ℚ isogeny19.degree :=
  S56.Sha27Three.weilDualAt isogeny19 isUnit_degree_isogeny19 kerPoint19 smul_kerPoint19

theorem weilDual19_bijective : Function.Bijective weilDual19 :=
  S56.Sha27Three.weilDualAt_bijective _ _ _ _ zmultiples_kerPoint19

/-- **`E₁(ℚˢ)[φ̂] ≅ μ₃`** as `G_ℚ`-modules, by `Q ↦ e_φ(A19, Q)`. -/
noncomputable def weilDualEquiv19 :
    (Hom.ofIsogeny isogeny19.dual).KerCoeff ≃+ KummerCoeff ℚ isogeny19.degree :=
  AddEquiv.ofBijective weilDual19.toAddMonoidHom weilDual19_bijective

@[simp]
theorem weilDualEquiv19_apply (Q : (Hom.ofIsogeny isogeny19.dual).KerCoeff) :
    weilDualEquiv19 Q = weilDual19 Q := rfl

theorem weilDualEquiv19_smul (σ : AbsoluteGaloisGroup ℚ)
    (Q : (Hom.ofIsogeny isogeny19.dual).KerCoeff) :
    weilDualEquiv19 (σ • Q) = σ • weilDualEquiv19 Q :=
  weilDual19.map_smul σ Q

/-! ### 3. Global and local Kummer identifications -/

/-- **`H¹(G_ℚ, E₁[φ̂]) ≅ H¹(G_ℚ, μ₃)`**, induced by `Q ↦ e_φ(A19, Q)`. -/
noncomputable def h1WeilDual19 :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff ≃+
      H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ isogeny19.degree) :=
  S56.Sha27Three.h1WeilDualAt isogeny19 isUnit_degree_isogeny19 kerPoint19 smul_kerPoint19
    zmultiples_kerPoint19

/-- **`ℚˣ/ℚˣ³ ≅ H¹(G_ℚ, E₁[φ̂])`** for `φ̂ : 19a1 → 19a3`. -/
noncomputable def kummerSelmerEquiv19 :
    powerClassQuotient ℚˣ isogeny19.degree ≃*
      Multiplicative (H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff) :=
  (kummerIso ℚ isogeny19.degree isUnit_degree_isogeny19).trans
    (AddEquiv.toMultiplicative h1WeilDual19.symm)

theorem kummerSelmerEquiv19_mk (a : ℚˣ) :
    h1WeilDual19 (kummerSelmerEquiv19 (QuotientGroup.mk a)).toAdd =
      (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19 a).toAdd := by
  simp [kummerSelmerEquiv19]

/-- Every class of `H¹(G_ℚ, E₁[φ̂])` has a Kummer element `a ∈ ℚˣ`. -/
theorem exists_kummerMap_eq_h1WeilDual19
    (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff) :
    ∃ a : ℚˣ, (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19 a).toAdd = h1WeilDual19 c := by
  obtain ⟨a, ha⟩ := kummerMap_surjective isUnit_degree_isogeny19 (Multiplicative.ofAdd (h1WeilDual19 c))
  exact ⟨a, by rw [ha, toAdd_ofAdd]⟩

section Local

variable {L : Type*} [Field L] [Algebra ℚ L] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L)

theorem isUnit_degree_isogeny19_L : IsUnit (isogeny19.degree : L) := by
  have := Szpiro.LocalCondition.charZero_of_algebraRat L
  rw [degree_isogeny19]
  exact isUnit_iff_ne_zero.2 (by norm_num)

theorem degree_isogeny19_dual_baseChange : (isogeny19.dual.baseChange L).degree = 3 := by
  rw [show (isogeny19.dual.baseChange L).degree = isogeny19.dual.degree from degree_map _ _,
    degree_dual, degree_isogeny19]

instance isSeparable_isogeny19_dual_baseChange :
    Algebra.IsSeparable (isogeny19.dual.baseChange L).fieldPullback.fieldRange
      ((Level19.curve19a1.baseChange ℚ)⁄L).toAffine.FunctionField := by
  have := Szpiro.LocalCondition.charZero_of_algebraRat L
  refine (((isogeny19.dual.baseChange L).isSeparable_dual_and_self_iff).2 ?_).2
  rw [degree_isogeny19_dual_baseChange]
  norm_num

/-- **`E₁(ℚˢ)[φ̂] → E₁(Lˢ)[φ̂]` is bijective.** -/
theorem kerCoeffBaseChange_dual_isogeny19_bijective :
    Function.Bijective (isogeny19.dual.kerCoeffBaseChange τ) := by
  have hinj : Function.Injective (isogeny19.dual.kerCoeffBaseChange τ) := fun x y h ↦
    Subtype.ext (S56.Sha27Three.pointCoeffBaseChange_injective _ τ (congrArg Subtype.val h))
  have hL : Nat.card (Hom.ofIsogeny (isogeny19.dual.baseChange L)).KerCoeff = 3 := by
    rw [natCard_kerCoeff_eq_degree, degree_isogeny19_dual_baseChange]
  have : Finite (Hom.ofIsogeny (isogeny19.dual.baseChange L)).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [hL]; norm_num)
  exact hinj.bijective_of_nat_card_le (by rw [hL, natCard_kerCoeff_isogeny19_dual])

/-- `E₁(ℚˢ)[φ̂] ≅ E₁(Lˢ)[φ̂]` along `τ`. -/
noncomputable def kerBaseChangeEquiv19 :
    (Hom.ofIsogeny isogeny19.dual).KerCoeff ≃+
      (Hom.ofIsogeny (isogeny19.dual.baseChange L)).KerCoeff :=
  AddEquiv.ofBijective _ (kerCoeffBaseChange_dual_isogeny19_bijective τ)

/-- `μ₃(ℚˢ) ≅ μ₃(Lˢ)` along `τ`. -/
noncomputable def kummerBaseChangeEquiv19 :
    KummerCoeff ℚ isogeny19.degree ≃+ KummerCoeff L isogeny19.degree :=
  AddEquiv.ofBijective _
    (S56.Sha27Three.kummerCoeffBaseChange_bijective τ isUnit_degree_isogeny19
      isUnit_degree_isogeny19_L)

/-- **`E₁(Lˢ)[φ̂] ≅ μ₃` over `L`**, transported from `weilDualEquiv19` along `τ`. -/
noncomputable def localWeilDual19 :
    (Hom.ofIsogeny (isogeny19.dual.baseChange L)).KerCoeff ≃+ KummerCoeff L isogeny19.degree :=
  (kerBaseChangeEquiv19 τ).symm.trans (weilDualEquiv19.trans (kummerBaseChangeEquiv19 τ))

theorem localWeilDual19_kerCoeffBaseChange (x : (Hom.ofIsogeny isogeny19.dual).KerCoeff) :
    localWeilDual19 τ (isogeny19.dual.kerCoeffBaseChange τ x) =
      kummerCoeffBaseChange isogeny19.degree τ (weilDualEquiv19 x) := by
  have hx : isogeny19.dual.kerCoeffBaseChange τ x = kerBaseChangeEquiv19 τ x := rfl
  rw [localWeilDual19, AddEquiv.trans_apply, hx, AddEquiv.symm_apply_apply, AddEquiv.trans_apply]
  rfl

theorem localWeilDual19_smul (g : AbsoluteGaloisGroup L)
    (y : (Hom.ofIsogeny (isogeny19.dual.baseChange L)).KerCoeff) :
    localWeilDual19 τ (g • y) = g • localWeilDual19 τ y := by
  obtain ⟨x, rfl⟩ := (kerCoeffBaseChange_dual_isogeny19_bijective τ).2 y
  rw [← kerCoeffBaseChange_smul, localWeilDual19_kerCoeffBaseChange,
    localWeilDual19_kerCoeffBaseChange, weilDualEquiv19_smul, kummerCoeffBaseChange_smul]

/-- **`H¹(G_L, E₁[φ̂]) ≅ H¹(G_L, μ₃)`.** -/
noncomputable def h1LocalWeilDual19 :
    H1 (AbsoluteGaloisGroup L) (Hom.ofIsogeny (isogeny19.dual.baseChange L)).KerCoeff ≃+
      H1 (AbsoluteGaloisGroup L) (KummerCoeff L isogeny19.degree) :=
  explicitCoeff1Equiv _ _ (localWeilDual19 τ) continuous_of_discreteTopology
    continuous_of_discreteTopology (localWeilDual19_smul τ)

/-- **The square with restriction commutes**: `H¹(G_ℚ, E₁[φ̂]) → H¹(G_L, E₁[φ̂])` corresponds to
`H¹(G_ℚ, μ₃) → H¹(G_L, μ₃)`. -/
theorem h1LocalWeilDual19_kerRes
    (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff) :
    h1LocalWeilDual19 τ (isogeny19.dual.kerRes τ c) =
      explicitMap1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ isogeny19.degree) (AbsoluteGaloisGroup L)
        (KummerCoeff L isogeny19.degree) (absoluteGaloisGroupMap τ)
        (kummerCoeffBaseChange isogeny19.degree τ) continuous_of_discreteTopology
        (kummerCoeffBaseChange_smul isogeny19.degree τ) (h1WeilDual19 c) := by
  exact explicitMap1_explicitMap1_of_comp_eq (G := AbsoluteGaloisGroup ℚ)
    (M := (Hom.ofIsogeny isogeny19.dual).KerCoeff) (H := AbsoluteGaloisGroup L)
    (N := (Hom.ofIsogeny (isogeny19.dual.baseChange L)).KerCoeff)
    (φ := absoluteGaloisGroupMap τ) (f := isogeny19.dual.kerCoeffBaseChange τ)
    (hf := continuous_of_discreteTopology) (hequiv := isogeny19.dual.kerCoeffBaseChange_smul τ)
    (K := AbsoluteGaloisGroup L) (P := KummerCoeff L isogeny19.degree)
    (ψ := ContinuousMonoidHom.id _) (q := (localWeilDual19 τ).toAddMonoidHom)
    (hq := continuous_of_discreteTopology) (hequivq := fun g y ↦ localWeilDual19_smul τ g y)
    (φ' := ContinuousMonoidHom.id _) (f' := weilDualEquiv19.toAddMonoidHom)
    (hf' := continuous_of_discreteTopology) (hequiv' := weilDualEquiv19_smul)
    (ψ' := absoluteGaloisGroupMap τ) (q' := kummerCoeffBaseChange isogeny19.degree τ)
    (hq' := continuous_of_discreteTopology) (hequivq' := kummerCoeffBaseChange_smul _ τ)
    (by ext; rfl) (AddMonoidHom.ext fun x ↦ localWeilDual19_kerCoeffBaseChange τ x) c

/-- **Restriction of a class with Kummer element `a` is the Kummer class of `a` in `L`.** -/
theorem h1LocalWeilDual19_kerRes_eq_kummerMap
    (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff) (a : ℚˣ)
    (ha : (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19 a).toAdd = h1WeilDual19 c) :
    h1LocalWeilDual19 τ (isogeny19.dual.kerRes τ c) =
      (kummerMap L isogeny19.degree isUnit_degree_isogeny19_L
        (Units.map (algebraMap ℚ L : ℚ →* L) a)).toAdd := by
  rw [h1LocalWeilDual19_kerRes, ← ha, explicitMap1_kummerMap]

end Local

end TauTrack.GenusOneBSD.ShaThree19
