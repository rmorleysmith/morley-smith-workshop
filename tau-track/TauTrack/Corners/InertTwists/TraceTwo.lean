/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ChartConj
public import TauCeti.NumberTheory.NumberField.Quadratic.Units
public import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth
import all Mathlib.Algebra.Field.Defs
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.NumberTheory.NumberField.Discriminant.Defs
import all Mathlib.SetTheory.ZFC.PSet
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.Chebotarev.Crossing.TaggedFibres
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Units
import TauCeti.NumberTheory.NumberField.SUnits.Height
import TauCeti.NumberTheory.NumberField.SUnits.LogEmbedding
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol

/-!
# The 2-torsion over a quadratic field away from discriminant −4

The four original curves have a linear factor and a translated x²+4
in the cubic obtained by completing the square. Over K the quadratic
factor cannot vanish unless K contains a primitive fourth root of unity.
Consequently every Galois action fixes all of E(K)[2].
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauTrack.Kolyvagin
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
open TauTrack.NeumannSetzer
open scoped Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

def TwoFixed (E : WeierstrassCurve ℚ) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K],
    Module.finrank ℚ K = 2 → NumberField.discr K ≠ -4 →
    ∀ (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (τ : AbsoluteGaloisGroup ℚ) (P : (E⁄K).PointCoeff),
    (∀ g : AbsoluteGaloisGroup K, g • P = P) → (2 : ℕ) • P = 0 → conjPoint ℚ K σ₀ E τ P = P

def TwoCubic (E : WeierstrassCurve ℚ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ a b : K, ∀ x : K,
    4 * x^3 + (E⁄K).b₂ * x^2 + 2 * (E⁄K).b₄ * x + (E⁄K).b₆ =
    (4*x + b) * ((x + a)^2 + 4)

theorem twoCubic17 : TwoCubic E17Q := by
  intro K _ _
  refine ⟨1, -11, fun x => ?_⟩
  norm_num [b₂, b₄, b₆, E17Q, curve17a1, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  ring

theorem twoCubic_ns (k : ℤ) : TwoCubic (nsE1 k) := by
  intro K _ _
  refine ⟨0, 4*k+1, fun x => ?_⟩
  norm_num [b₂, b₄, b₆, nsE1, nsCurve1, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  ring

variable {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (h4 : NumberField.discr K ≠ -4)

include hK h4 in
theorem no_gaussian_square (x : K) : x^2 + 4 ≠ 0 := by
  intro he
  have hs : (x/2)^2 = -1 := by linear_combination he/4
  have hd := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
    (isPrimitiveRoot_four_of_sq_eq_neg_one hs)
  rw [TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hK, ite_eq_right h4] at hd
  split at hd <;> omega

omit [NumberField K] in
private theorem cubic_zero (E : WeierstrassCurve K) {x y : K}
    (he : E.toAffine.Equation x y) (hy : 2 * y + E.a₁ * x + E.a₃ = 0) :
    4 * x^3 + E.b₂ * x^2 + 2 * E.b₄ * x + E.b₆ = 0 := by
  rw [Affine.equation_iff] at he
  unfold b₂ b₄ b₆
  linear_combination (2*y + E.a₁*x + E.a₃)*hy - 4*he

variable {E : WeierstrassCurve ℚ}

include hK h4 in
theorem TwoCubic.unique (h : TwoCubic E) (P Q : (E⁄K).toAffine.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (h2p : (2 : ℕ) • P = 0) (h2q : (2 : ℕ) • Q = 0) : P = Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y hs =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v ht =>
      rw [two_nsmul, Affine.Point.some_add_self_eq_zero_iff, Affine.evalEval_polynomialY] at h2p h2q
      have hx := cubic_zero (E⁄K) hs.1 h2p
      have hu := cubic_zero (E⁄K) ht.1 h2q
      obtain ⟨a,b,hc⟩ := h K
      rw [hc] at hx hu
      have hx' := (mul_eq_zero.mp hx).resolve_right (no_gaussian_square hK h4 _)
      have hu' := (mul_eq_zero.mp hu).resolve_right (no_gaussian_square hK h4 _)
      have hxu : x = u := by linear_combination (hx' - hu')/4
      subst u
      rw [Affine.Point.some.injEq]
      exact ⟨rfl, by linear_combination (h2p - h2q)/2⟩

theorem TwoCubic.fixed (h : TwoCubic E) : TwoFixed E := by
  intro K _ _ _ hK h4 σ₀ τ P hp h2p
  by_cases hz : P = 0
  · rw [hz, map_zero]
  let c := conjPoint ℚ K σ₀ E τ
  have hc : Function.Injective c := by
    intro x y he
    change conjCoeff _ _ x = conjCoeff _ _ y at he
    rw [conjCoeff_apply, conjCoeff_apply] at he
    exact (pointEquiv ℚ K σ₀ E).symm.injective
      (MulAction.injective τ ((pointEquiv ℚ K σ₀ E).injective he))
  have hfix : ∀ g : AbsoluteGaloisGroup K, g • c P = c P := by
    intro g
    unfold c
    rw [← conjPoint_smul, hp]
  obtain ⟨Q,hQ⟩ := (E⁄K).mem_H0_pointCoeff_iff.mp hp
  obtain ⟨R,hR⟩ := (E⁄K).mem_H0_pointCoeff_iff.mp hfix
  have hq : Q ≠ 0 := by
    intro h0
    exact hz (hQ.symm.trans (h0 ▸ map_zero _))
  have hr : R ≠ 0 := by
    intro h0
    apply hz
    apply hc
    rw [← hR,h0,map_zero,map_zero]
  have hq2 : (2 : ℕ) • Q = 0 := by
    apply (E⁄K).basePointCoeff_injective
    rw [map_nsmul,hQ,h2p,map_zero]
  have hr2 : (2 : ℕ) • R = 0 := by
    apply (E⁄K).basePointCoeff_injective
    rw [map_nsmul,hR,← map_nsmul,h2p,map_zero,map_zero]
  change c P = P
  rw [← hR, h.unique hK h4 R Q hr hq hr2 hq2, hQ]

theorem twoFixed17 : TwoFixed E17Q := twoCubic17.fixed
theorem twoFixed73 : TwoFixed E73Q := (twoCubic_ns (-1)).fixed
theorem twoFixed89 : TwoFixed E89Q := (twoCubic_ns 1).fixed
theorem twoFixed113 : TwoFixed E113Q := (twoCubic_ns (-2)).fixed

end TauTrack.Corners.InertTwists
