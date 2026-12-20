module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.Algebra.Module.Torsion.TateModule
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import all Mathlib.Tactic.ITauto
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.DegreeOneReduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.LinearAlgebra.QuadraticForm.FiniteField
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.LayerTateModule.Basic
import all Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import all Mathlib.CategoryTheory.Limits.Shapes.Terminal
import all Mathlib.Tactic.Monotonicity.Attr
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Analysis.Normed.Module.Bases
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Product
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# `T_ℓ` of a morphism of elliptic curves

TauCeti has the `ℓ`-adic Tate module of any abelian group (`TauCeti.TateModule`), functorial in
additive maps (`TateModule.mapLinearMap`), and every morphism `f : Hom W₁ W₂` of elliptic curves
acts additively on points (`Hom.pointMapHom`, Silverman III.4.8). Composing the two gives
`T_ℓ f`. This file packages it and proves the functoriality a Tate-module realisation of
`Hom(E₁, E₂)` needs (Silverman III.7):

* `tateModule_map_add`: `T_ℓ` is additive on additive maps: `T_ℓ(f + g) = T_ℓ f + T_ℓ g`.
* `tateHom ℓ : Hom W₁ W₂ →+ (T_ℓ E₁ →ₗ[ℤ_ℓ] T_ℓ E₂)`, `f ↦ T_ℓ f`.
* `tateEnd ℓ : End E →+* End_{ℤ_ℓ}(T_ℓ E)`: on endomorphisms `T_ℓ` is a ring map, since the
  product in TauCeti's endomorphism ring is composition.
* `tateHom_galois_comm`: **`T_ℓ` of a morphism defined over `F` commutes with the Galois action**:
  for `σ ∈ Aut(K/F)` and `h` defined over `F`, `σ ∘ T_ℓ(h_K) = T_ℓ(h_K) ∘ σ` on `T_ℓ(E_K)`.
  This is TauCeti's `pointMap_map_algebraMap_map` read on every torsion level.

The image of `End E` lands in the commutant of the Galois action when everything is defined over
`F`. For an endomorphism defined only over an extension, such as the complex multiplication
`[i]` of `y² = x³ − x` over `ℚ(i)`, `σ` conjugates `T_ℓ[i]` to `T_ℓ[σ(i)]`: see `GaussianCM.lean`.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine
open scoped WeierstrassCurve

namespace TauTrack.S75

section Additive

variable {p : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- **`T_p` is additive on additive maps.** -/
theorem tateModule_map_add (f g : A →+ B) :
    TateModule.map (p := p) (f + g) = TateModule.map f + TateModule.map g := by
  ext x n
  rfl

/-- `T_p` of the zero map is zero. -/
theorem tateModule_map_zero : TateModule.map (p := p) (0 : A →+ B) = 0 := by
  ext x n
  rfl

end Additive

variable {F : Type*} [Field F] [DecidableEq F] (ℓ : ℕ) [Fact ℓ.Prime]

section Hom

variable {W₁ W₂ W₃ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]

/-- **`T_ℓ` of a morphism of elliptic curves**: the `ℤ_ℓ`-linear map induced on Tate modules by
the action on points, additive in the morphism. -/
noncomputable def tateHom :
    Hom W₁ W₂ →+ (TateModule ℓ W₁.Point →ₗ[ℤ_[ℓ]] TateModule ℓ W₂.Point) where
  toFun f := TateModule.mapLinearMap f.pointMapHom
  map_zero' := by
    refine LinearMap.ext fun x ↦ ?_
    have h0 : (0 : Hom W₁ W₂).pointMapHom = 0 := by
      ext P
      exact Hom.zero_pointMap P
    rw [TateModule.mapLinearMap_apply, h0, tateModule_map_zero]
    rfl
  map_add' f g := by
    refine LinearMap.ext fun x ↦ ?_
    have h : (f + g).pointMapHom = f.pointMapHom + g.pointMapHom := by
      ext P
      exact Hom.add_pointMap f g P
    rw [TateModule.mapLinearMap_apply, h, tateModule_map_add]
    rfl

theorem tateHom_apply (f : Hom W₁ W₂) (x : TateModule ℓ W₁.Point) :
    tateHom ℓ f x = TateModule.map f.pointMapHom x :=
  TateModule.mapLinearMap_apply _ x

/-- On the level `E[ℓⁿ]`, `T_ℓ f` is the action of `f` on torsion points. -/
theorem coe_proj_tateHom (f : Hom W₁ W₂) (x : TateModule ℓ W₁.Point) (n : ℕ) :
    (TateModule.proj n (tateHom ℓ f x) : W₂.Point) = f.pointMap (TateModule.proj n x) :=
  by rfl

/-- `T_ℓ` of the identity is the identity. -/
theorem tateHom_id : tateHom ℓ (Hom.id W₁) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  rw [tateHom_apply, Hom.id_pointMapHom, TateModule.map_id]
  rfl

/-- **`T_ℓ` is functorial**: `T_ℓ(g ∘ f) = T_ℓ g ∘ T_ℓ f`. -/
theorem tateHom_comp (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    tateHom ℓ (g.comp f) = tateHom ℓ g ∘ₗ tateHom ℓ f := by
  refine LinearMap.ext fun x ↦ ?_
  rw [tateHom_apply, Hom.comp_pointMapHom, TateModule.map_comp]
  rfl

end Hom

section End

variable {W : WeierstrassCurve.Affine F} [W.IsElliptic]

/-- **`T_ℓ` on the endomorphism ring**: a ring homomorphism
`End E → End_{ℤ_ℓ}(T_ℓ E)`. -/
noncomputable def tateEnd : Hom W W →+* Module.End ℤ_[ℓ] (TateModule ℓ W.Point) where
  __ := tateHom ℓ
  map_one' := tateHom_id ℓ
  map_mul' f g := tateHom_comp ℓ f g

theorem tateEnd_apply (f : Hom W W) : tateEnd ℓ f = tateHom ℓ f :=
  rfl

end End

section Galois

variable {K : Type*} [Field K] [DecidableEq K] [Algebra F K]
  {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]

omit [DecidableEq F] in
/-- **Galois equivariance of `T_ℓ`** for a morphism defined over `F`: an `F`-automorphism `σ`
of `K` commutes with `T_ℓ` of the base change of `h` to `K`. -/
theorem tateHom_galois_comm (h : Hom W₁.toAffine W₂.toAffine) (σ : K ≃ₐ[F] K) :
    W₂.tateModuleGaloisRepresentation ℓ σ ∘ₗ tateHom ℓ (h.map (algebraMap F K)) =
      tateHom ℓ (h.map (algebraMap F K)) ∘ₗ W₁.tateModuleGaloisRepresentation ℓ σ := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, TateModule.proj_map,
    WeierstrassCurve.tateModuleGaloisRepresentation_apply, TateModule.levelMap_apply]
  exact (Hom.pointMap_map_algebraMap_map h σ.toAlgHom _).symm

end Galois

end TauTrack.S75
