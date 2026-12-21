/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.HeegnerValues
public import TauTrack.HeegnerBridge.BaseOne.FrobCongOne
import all Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.Topology.PathComponent
import all TauTrack.Heegner.CMPoints
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.Heegner.ModularPolynomialKronecker
import all TauTrack.HeegnerBridge.BaseOne.FrobCongOne
import all TauTrack.HeegnerBridge.BaseOne.HeckeOrbitOne
import all TauTrack.HeegnerBridge.Bridge
import all TauTrack.HeegnerBridge.CMValues
import all TauTrack.HeegnerBridge.Congruence.AwayInt
import all TauTrack.HeegnerBridge.Congruence.HeckeKronecker
import all TauTrack.HeegnerBridge.Heegner
import all TauTrack.HeegnerBridge.Instances.GenusOneFricke
import all TauTrack.HeegnerBridge.Points
import all TauTrack.HeegnerBridge.Roots
import all TauTrack.HeegnerBridge.SystemConj
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.HeegnerDenom.Bridge
import all TauTrack.HeegnerDenom.HeegnerValues
import all TauTrack.Hub.ConductorTower
import all TauTrack.Kolyvagin.ChebotarevStep
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.KolyvaginSystem
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RingClassDihedral
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.PeriodBridge.Basic
import all TauTrack.S54.Gauss32
import all TauTrack.S73.ThreeSquaresMod8
import all TauTrack.Szpiro.ShaThree11
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RingTheory.AdjoinRoot.Idempotent
import TauCeti.RingTheory.Polynomial.FactorDegrees
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.RootEnumeration
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.PowerSeries.GaussNorm
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.Level73.Bridge73

/-!
# General Frobenius congruence `(S3)` for modular parametrisations with denominators

This module proves the Eichler–Shimura Frobenius congruence `(S3)` for ANY `DenomBridge N W` at
ANY prime level `N` equipped with a `FrickeRelation ε` and a `FrickeBezout` certificate
`u · d + v · (d ∘ w_N) = m` (`m ∈ ℚˣ`), over ANY class-number-one imaginary quadratic field `K`
(`discr K ≠ -4, -3`) in which `N` splits, keeping the bad-prime set **`B₁` FINITE**:

1. **`DenomBridge.FrickeBezout.ofPolyJLinear`**: for any linear polynomial denominator `d = j − j₀`
   (`j₀ ∈ ℚ`) with `Φ_N(j₀, j₀) ≠ 0`, expanding `Φ_N(X, Y) − Φ_N(j₀, j₀)` around `(j₀, j₀)` yields
   a `FrickeBezout` certificate `u · (j − j₀) + v · (j ∘ w_N − j₀) = Φ_N(j₀, j₀)`. Thus both
   eta-unit denominators (`ofEtaUnit`) and non-CM `j − j₀` denominators (`ofPolyJLinear`) are
   handled uniformly by a single finite-`B₁` theorem.
2. **`DenomBaseOne`**: class-number-one base data at conductor `1` for `(D, fr, bez)`, together
   with `DenomBaseOne.ofEtaUnit` and zero-duplication extraction of the conductor-1 Hecke-orbit
   theorems from `HeegnerBridge.BaseOne.HeckeOrbitOne`.
3. **Algebraic residue-field division (`frob_cong_div_pow`) & ultrametric Bézout unit lemma
   (`valuation_eq_one_or_of_bezout`)**: away from primes dividing `M · m.num · m.den`, at least
   one of `d(c)` and `d(w_N c)` has local valuation `1`; dividing `A/d²` and `C/d³` preserves
   coordinatewise Frobenius congruence.
4. **Curve-level `(S3)` (`frob_cong_denom_nonempty` and `frob_cong_denom_singleton`)**: on
   whichever chart has unit denominator, `(A/d², C/d³)` or `ε • ((Af/df², Cf/df³) − T₀)` reduces
   to `ringClassRedAt = ringClassFrobRedAt` via `ringClassRedAt_eq_ringClassFrobRedAt_of_coords`
   and `ringClassRedAt_ratPointAt_eq_frob`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField IsDedekindDomain
open IsLocalRing ValuativeRel WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerBridge.BaseOne
open scoped MatrixGroups Manifold NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.HeegnerDenom

/-! ## `FrickeBezout` for linear `j − j₀` denominators with `Φ_N(j₀, j₀) ≠ 0` -/

section PolyJLinear

/-- Evaluating any `P ∈ ℚ[X][X]` at `(j τ, jN N τ)` lies in `IsGamma0Fn N ℚ`. -/
theorem isGamma0Fn_eval₂_j_jN (N : ℕ) [NeZero N] (P : (ℚ[X])[X]) :
    IsGamma0Fn N ℚ (fun τ : ℍ ↦
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ)) (jN N τ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun τ : ℍ ↦ (p + q).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ)) (jN N τ)) =
        (fun τ : ℍ ↦ p.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ)) (jN N τ)) +
        (fun τ : ℍ ↦ q.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ)) (jN N τ)) := by
      funext τ
      simp [Polynomial.eval₂_add]
    rw [h]
    exact hp.add hq
  | monomial n c =>
    have hc : IsGamma0Fn N ℚ (fun τ : ℍ ↦ Polynomial.aeval (j τ) c) := isGamma0Fn_aeval_j N c
    have hjN : IsGamma0Fn N ℚ (jN N) := (isGamma0Fn_jN N).baseChange ℚ
    have h : (fun τ : ℍ ↦ (Polynomial.monomial n c).eval₂
          (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ)) (jN N τ)) =
        (fun τ : ℍ ↦ Polynomial.aeval (j τ) c) * (jN N ^ n) := by
      funext τ
      simp [Polynomial.eval₂_monomial, Polynomial.aeval_def]
    rw [h]
    exact hc.mul (hjN.pow n)

private theorem isGamma0Fn_neg {N : ℕ} [NeZero N] {f : ℍ → ℂ} (hf : IsGamma0Fn N ℚ f) :
    IsGamma0Fn N ℚ (fun τ ↦ -f τ) := by
  have h : (fun τ : ℍ ↦ -f τ) = (fun _ : ℍ ↦ algebraMap ℚ ℂ (-1)) * f := by
    funext τ; simp
  rw [h]
  exact (IsGamma0Fn.const (-1 : ℚ)).mul hf

/-- **Linear `j − j₀` constructor for `FrickeBezout`**: whenever `D.d τ = j τ − j₀` (`j₀ ∈ ℚ`) and
`Φ_N(j₀, j₀) ≠ 0` (automatic for every non-CM `j₀ ∈ ℚ`), expanding `Φ_N(X, Y) − Φ_N(j₀, j₀)` around
`(j₀, j₀)` produces a `FrickeBezout` certificate with constant `m = Φ_N(j₀, j₀)`. -/
def DenomBridge.FrickeBezout.ofPolyJLinear {N : ℕ} [Fact N.Prime] [NeZero N]
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (hε : ε = 1 ∨ ε = -1) (j₀ : ℚ) (hm : evalModularPolyRing N j₀ j₀ ≠ 0)
    (hd_eq : ∀ τ : ℍ, D.d τ = j τ - (j₀ : ℂ)) :
    D.FrickeBezout fr := by
  let P : (ℚ[X])[X] := (modularPoly N).map (Polynomial.mapRingHom (Int.castRingHom ℚ))
  let R : ℚ[X] := P.eval (Polynomial.C j₀)
  have hQ_dvd : (Polynomial.X - Polynomial.C (Polynomial.C j₀)) ∣ (P - Polynomial.C R) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
      sub_self]
  let V : (ℚ[X])[X] := hQ_dvd.choose
  have hV : P - Polynomial.C R = (Polynomial.X - Polynomial.C (Polynomial.C j₀)) * V :=
    hQ_dvd.choose_spec
  have hR_dvd : (Polynomial.X - Polynomial.C j₀) ∣ (R - Polynomial.C (R.eval j₀)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
      sub_self]
  let U : ℚ[X] := hR_dvd.choose
  have hU : R - Polynomial.C (R.eval j₀) = (Polynomial.X - Polynomial.C j₀) * U :=
    hR_dvd.choose_spec
  have hRj₀ : R.eval j₀ = evalModularPolyRing N j₀ j₀ := by
    dsimp only [R, P]
    rw [evalModularPolyRing, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range]
    change Polynomial.evalRingHom j₀ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.coe_eval₂RingHom]
  refine
    { hε := hε
      u := fun τ ↦ -(Polynomial.aeval (j τ) U)
      v := fun τ ↦ -(V.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ)) (jN N τ))
      m := evalModularPolyRing N j₀ j₀
      hu := isGamma0Fn_neg (isGamma0Fn_aeval_j N U)
      hv := isGamma0Fn_neg (isGamma0Fn_eval₂_j_jN N V)
      hm := hm
      bezout := fun τ ↦ ?_ }
  have hΦ : evalModularPoly N (j τ) (jN N τ) = 0 := by
    have h1 := modularPoly_eval_j_toGLReal_smul (Fact.out : N.Prime) (infMat N) τ
    rwa [toGLReal_infMat_smul] at h1
  have hP_eval : P.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ)) (jN N τ) = 0 := by
    have h1 : P.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ)) (jN N τ) =
        evalModularPoly N (j τ) (jN N τ) := by
      dsimp only [P]
      rw [evalModularPoly, evalModularPolyRing, Polynomial.eval₂_map]
      congr 1
      ext
      · simp
      · simp
    rw [h1, hΦ]
  have hV_eval := congrArg (Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ)) (jN N τ)) hV
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    hP_eval, zero_sub] at hV_eval
  have hR_aeval : Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ) R = Polynomial.aeval (j τ) R := rfl
  have hCj₀ : Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (j τ) (Polynomial.C j₀) = algebraMap ℚ ℂ j₀ :=
    Polynomial.eval₂_C _ _
  rw [hR_aeval, hCj₀] at hV_eval
  have hU_eval := congrArg (Polynomial.aeval (j τ)) hU
  simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hRj₀] at hU_eval
  have hd1 : D.d τ = j τ - (j₀ : ℂ) := hd_eq τ
  have hd2 : D.d (fricke N τ) = jN N τ - (j₀ : ℂ) := by
    rw [hd_eq (fricke N τ)]
    change (j ∘ fricke N) τ - (j₀ : ℂ) = jN N τ - (j₀ : ℂ)
    rw [j_comp_fricke N]
  rw [hd1, hd2]
  simp only [eq_ratCast] at hU_eval hV_eval ⊢
  linear_combination hV_eval + hU_eval

end PolyJLinear

/-! ## Class-number-one base data for `DenomBridge` and `HeckeOrbitOne` reuse -/

section BaseData

/-- Embed a `ℚ`-rational point of `W` into `(W⁄K)(K)`. -/
def mapPointQToK (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [Algebra ℚ K] [DecidableEq K]
    (P : W.toAffine.Point) : (W⁄K).toAffine.Point :=
  Affine.Point.mapAlong (algebraMap ℚ K) (algebraMap ℚ K).injective P

theorem mapPointKToC_mapPointQToK (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [Algebra ℚ K]
    [DecidableEq K] (ι : K →+* ℂ) (P : W.toAffine.Point) :
    mapPointKToC W K ι (mapPointQToK W K P) = ratPointC W P := by
  cases P with
  | zero =>
    have h0 : mapPointQToK W K Affine.Point.zero = (0 : (W⁄K).toAffine.Point) := by
      rw [mapPointQToK]; exact Affine.Point.mapAlong_zero _ _
    have h1 : ratPointC W Affine.Point.zero = (0 : (W⁄ℂ).toAffine.Point) := by
      rw [ratPointC]; exact Affine.Point.mapAlong_zero _ _
    rw [h0, h1, map_zero]
  | some x y h =>
    have hnsK : (W⁄K).toAffine.Nonsingular (algebraMap ℚ K x) (algebraMap ℚ K y) :=
      (Affine.map_nonsingular W.toAffine (algebraMap ℚ K).injective x y).mpr h
    have hnsC : (W⁄ℂ).toAffine.Nonsingular (algebraMap ℚ ℂ x) (algebraMap ℚ ℂ y) :=
      (Affine.map_nonsingular W.toAffine (algebraMap ℚ ℂ).injective x y).mpr h
    have hm : mapPointQToK W K (.some x y h) = .some (algebraMap ℚ K x) (algebraMap ℚ K y) hnsK := by
      rw [mapPointQToK, Affine.Point.mapAlong_some]; rfl
    have hr : ratPointC W (.some x y h) = .some (algebraMap ℚ ℂ x) (algebraMap ℚ ℂ y) hnsC := by
      rw [ratPointC, Affine.Point.mapAlong_some]; rfl
    obtain ⟨_, e1⟩ := mapPointKToC_some W K ι hnsK
    rw [hm, hr, e1, Affine.Point.some.injEq]
    have hq : ∀ r : ℚ, ι (algebraMap ℚ K r) = algebraMap ℚ ℂ r := fun r ↦ by
      rw [eq_ratCast, map_ratCast, eq_ratCast]
    exact ⟨hq x, hq y⟩

theorem mapPointKToC_injective (W : WeierstrassCurve ℚ) (K : Type*) [Field K] [Algebra ℚ K]
    [DecidableEq K] (ι : K →+* ℂ) : Function.Injective (mapPointKToC W K ι) := by
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hns =>
      obtain ⟨_, e⟩ := mapPointKToC_some W K ι hns
      change mapPointKToC W K ι 0 = _ at hPQ
      rw [map_zero, e] at hPQ
      cases hPQ
  | some x₁ y₁ hns₁ =>
    cases Q with
    | zero =>
      obtain ⟨_, e⟩ := mapPointKToC_some W K ι hns₁
      change _ = mapPointKToC W K ι 0 at hPQ
      rw [map_zero, e] at hPQ
      cases hPQ
    | some x₂ y₂ hns₂ =>
      obtain ⟨_, e1⟩ := mapPointKToC_some W K ι hns₁
      obtain ⟨_, e2⟩ := mapPointKToC_some W K ι hns₂
      rw [e1, e2, Affine.Point.some.injEq] at hPQ
      rw [Affine.Point.some.injEq]
      exact ⟨ι.injective hPQ.1, ι.injective hPQ.2⟩

theorem mapPointKToBaseChange_mapPointQToK (W : WeierstrassCurve ℚ) (K L : Type*) [Field K]
    [Algebra ℚ K] [DecidableEq K] [Field L] [DecidableEq L] [Algebra K L] [Algebra ℚ L]
    [IsScalarTower ℚ K L] (P : W.toAffine.Point) :
    mapPointKToBaseChange W K L (mapPointQToK W K P) = ratPointAt W K L P := by
  cases P with
  | zero =>
    change Affine.Point.mapAlong (algebraMap K L) (algebraMap K L).injective
        (Affine.Point.mapAlong (algebraMap ℚ K) (algebraMap ℚ K).injective 0) =
      Affine.Point.mapAlong ((algebraMap K L).comp (algebraMap ℚ K)) _ 0
    rw [Affine.Point.mapAlong_zero, Affine.Point.mapAlong_zero, Affine.Point.mapAlong_zero]
    rfl
  | some x y h =>
    change Affine.Point.mapAlong (algebraMap K L) (algebraMap K L).injective
        (Affine.Point.mapAlong (algebraMap ℚ K) (algebraMap ℚ K).injective (.some x y h)) =
      Affine.Point.mapAlong ((algebraMap K L).comp (algebraMap ℚ K)) _ (.some x y h)
    rw [Affine.Point.mapAlong_some, Affine.Point.mapAlong_some, Affine.Point.mapAlong_some]
    rfl

/-- **Class-number-one Heegner base data** for a `DenomBridge N W` with `FrickeRelation ε` and
`FrickeBezout` certificate over an imaginary quadratic Galois field `K` of class number `1` in
which `N` splits as `H.𝔫 * H.𝔫' = (N)` (`H.𝔫 ≠ H.𝔫'`). -/
structure DenomBaseOne {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : DenomBridge N W) {ε : ℤ} (fr : D.base.FrickeRelation ε) (bez : D.FrickeBezout fr)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) where
  hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3
  hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1
  H : HeegnerPrime K N
  hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}
  hne : H.𝔫 ≠ H.𝔫'
  ιK : K →+* ℂ
  τ₁ : ℍ
  yK : (W⁄K).toAffine.Point
  hyK_C : mapPointKToC W K ιK yK = D.base.param τ₁
  hlat_top : ((scaleGL N • τ₁).periodPair.lattice : Set ℂ) =
    ιK '' (Set.range (algebraMap (𝓞 K) K))
  hlat_bot : (((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr (Fact.out : N.Prime).ne_zero)) •
    τ₁.periodPair).lattice : Set ℂ) =
    ιK '' (algebraMap (𝓞 K) K '' (H.𝔫' : Set (𝓞 K)))
  hconj_τ₁ : conjPointC W (D.base.param τ₁) = ε • D.base.param τ₁ + ratPointC W fr.T₀
  d₀ : K
  A₀ : K
  C₀ : K
  df₀ : K
  Af₀ : K
  Cf₀ : K
  u₀ : K
  v₀ : K
  hd₀ : ιK d₀ = D.d τ₁
  hA₀ : ιK A₀ = D.A τ₁
  hC₀ : ιK C₀ = D.C τ₁
  hdf₀ : ιK df₀ = D.d (fricke N τ₁)
  hAf₀ : ιK Af₀ = D.A (fricke N τ₁)
  hCf₀ : ιK Cf₀ = D.C (fricke N τ₁)
  hu₀ : ιK u₀ = bez.u τ₁
  hv₀ : ιK v₀ = bez.v τ₁

/-- **Eta-unit constructor for `DenomBaseOne`**: automatically derives all eight `K`-rational
values `(d₀, A₀, C₀, df₀, Af₀, Cf₀, u₀, v₀)` from `yK` and `t₀ : K` (`ιK t₀ = t τ₁`) whenever
neither `d(τ₁)` nor `d(w_N τ₁)` vanishes. -/
def DenomBaseOne.ofEtaUnit {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    {hε : ε = 1 ∨ ε = -1} {t : ℍ → ℂ} {ht : IsGamma0Fn N ℚ t} {c₀ a : ℚ}
    {hfr : ∀ τ : ℍ, t τ * t (fricke N τ) = (c₀ : ℂ)} {ha : c₀ - a ^ 2 ≠ 0}
    {hd_eq : ∀ τ : ℍ, D.d τ = t τ - (a : ℂ)}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1)
    (H : HeegnerPrime K N) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (ιK : K →+* ℂ) (τ₁ : ℍ) (yK : (W⁄K).toAffine.Point)
    (hyK_C : mapPointKToC W K ιK yK = D.base.param τ₁)
    (hlat_top : ((scaleGL N • τ₁).periodPair.lattice : Set ℂ) =
      ιK '' (Set.range (algebraMap (𝓞 K) K)))
    (hlat_bot : (((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr (Fact.out : N.Prime).ne_zero)) •
      τ₁.periodPair).lattice : Set ℂ) =
      ιK '' (algebraMap (𝓞 K) K '' (H.𝔫' : Set (𝓞 K))))
    (hconj_τ₁ : conjPointC W (D.base.param τ₁) = ε • D.base.param τ₁ + ratPointC W fr.T₀)
    (t₀ : K) (ht₀ : ιK t₀ = t τ₁) (ht₀_ne : t₀ ≠ 0)
    (hd₁_ne : D.d τ₁ ≠ 0) (hdf₁_ne : D.d (fricke N τ₁) ≠ 0) :
    DenomBaseOne D fr (DenomBridge.FrickeBezout.ofEtaUnit hε t ht c₀ a hfr ha hd_eq) K hK := by
  have ht_neC : t τ₁ ≠ 0 := by rw [← ht₀]; exact (map_ne_zero ιK).mpr ht₀_ne
  have htf₀ : ιK ((c₀ : K) / t₀) = t (fricke N τ₁) := by
    rw [map_div₀, map_ratCast, ht₀]
    exact (eq_div_of_mul_eq ht_neC ((mul_comm _ _).trans (hfr τ₁))).symm
  have hd₀_eq : ιK (t₀ - (a : K)) = D.d τ₁ := by
    rw [map_sub, map_ratCast, ht₀, hd_eq]
  have hdf₀_eq : ιK ((c₀ : K) / t₀ - (a : K)) = D.d (fricke N τ₁) := by
    rw [map_sub, map_ratCast, htf₀, hd_eq]
  have hex1 : ∃ x₁ y₁ : K, ιK x₁ = D.A τ₁ / D.d τ₁ ^ 2 ∧ ιK y₁ = D.C τ₁ / D.d τ₁ ^ 3 := by
    cases hy : yK with
    | zero =>
      exfalso
      obtain ⟨_, e⟩ := D.param_eq_some τ₁ hd₁_ne
      have h0 : mapPointKToC W K ιK yK = 0 := by rw [hy]; exact map_zero _
      rw [hyK_C, e] at h0
      cases h0
    | some x₁ y₁ hns₁ =>
      obtain ⟨_, e1⟩ := mapPointKToC_some W K ιK hns₁
      obtain ⟨_, e2⟩ := D.param_eq_some τ₁ hd₁_ne
      have h0 := hyK_C
      rw [hy, e1, e2, Affine.Point.some.injEq] at h0
      exact ⟨x₁, y₁, h0.1, h0.2⟩
  let yKf : (W⁄K).toAffine.Point := ε • yK + mapPointQToK W K fr.T₀
  have hyKf_C : mapPointKToC W K ιK yKf = D.base.param (fricke N τ₁) := by
    dsimp only [yKf]
    rw [map_add, map_zsmul, hyK_C, mapPointKToC_mapPointQToK, fr.param_fricke]
  have hex2 : ∃ xf yf : K,
      ιK xf = D.A (fricke N τ₁) / D.d (fricke N τ₁) ^ 2 ∧
      ιK yf = D.C (fricke N τ₁) / D.d (fricke N τ₁) ^ 3 := by
    cases hy : yKf with
    | zero =>
      exfalso
      obtain ⟨_, e⟩ := D.param_eq_some (fricke N τ₁) hdf₁_ne
      have h0 : mapPointKToC W K ιK yKf = 0 := by rw [hy]; exact map_zero _
      rw [hyKf_C, e] at h0
      cases h0
    | some xf yf hns₂ =>
      obtain ⟨_, e1⟩ := mapPointKToC_some W K ιK hns₂
      obtain ⟨_, e2⟩ := D.param_eq_some (fricke N τ₁) hdf₁_ne
      have h0 := hyKf_C
      rw [hy, e1, e2, Affine.Point.some.injEq] at h0
      exact ⟨xf, yf, h0.1, h0.2⟩
  let d₀ : K := t₀ - (a : K)
  let df₀ : K := (c₀ : K) / t₀ - (a : K)
  refine
    { hdiscr := hdiscr
      hCl := hCl
      H := H
      hmul := hmul
      hne := hne
      ιK := ιK
      τ₁ := τ₁
      yK := yK
      hyK_C := hyK_C
      hlat_top := hlat_top
      hlat_bot := hlat_bot
      hconj_τ₁ := hconj_τ₁
      d₀ := d₀
      A₀ := hex1.choose * d₀ ^ 2
      C₀ := hex1.choose_spec.choose * d₀ ^ 3
      df₀ := df₀
      Af₀ := hex2.choose * df₀ ^ 2
      Cf₀ := hex2.choose_spec.choose * df₀ ^ 3
      u₀ := (c₀ : K) / t₀
      v₀ := (a : K)
      hd₀ := hd₀_eq
      hA₀ := by
        rw [map_mul, map_pow, hex1.choose_spec.choose_spec.1, hd₀_eq,
          div_mul_cancel₀ _ (pow_ne_zero 2 hd₁_ne)]
      hC₀ := by
        rw [map_mul, map_pow, hex1.choose_spec.choose_spec.2, hd₀_eq,
          div_mul_cancel₀ _ (pow_ne_zero 3 hd₁_ne)]
      hdf₀ := hdf₀_eq
      hAf₀ := by
        rw [map_mul, map_pow, hex2.choose_spec.choose_spec.1, hdf₀_eq,
          div_mul_cancel₀ _ (pow_ne_zero 2 hdf₁_ne)]
      hCf₀ := by
        rw [map_mul, map_pow, hex2.choose_spec.choose_spec.2, hdf₀_eq,
          div_mul_cancel₀ _ (pow_ne_zero 3 hdf₁_ne)]
      hu₀ := htf₀
      hv₀ := by simp [DenomBridge.FrickeBezout.ofEtaUnit] }

/-! ### Zero-duplication reuse of `HeegnerBridge.BaseOne.HeckeOrbitOne` via trivial bridge -/

def W_triv : WeierstrassCurve ℚ := ⟨0, 0, 1, 0, 0⟩

instance : W_triv.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : W_triv.Δ = -27 := by
    simp [W_triv, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [hΔ]
  norm_num

private theorem isGamma0Fn_zero (N : ℕ) [NeZero N] : IsGamma0Fn N ℚ (0 : ℍ → ℂ) := by
  have h : (0 : ℍ → ℂ) = fun _ ↦ algebraMap ℚ ℂ 0 := by funext _; simp
  rw [h]
  exact IsGamma0Fn.const 0

private def B_triv (N : ℕ) [NeZero N] : ModularBridge N W_triv where
  x := 0
  y := 0
  hx := isGamma0Fn_zero N
  hy := isGamma0Fn_zero N
  equation _ := by
    rw [Affine.equation_iff]
    simp [W_triv, WeierstrassCurve.baseChange]

private def F_triv (N : ℕ) [NeZero N] : (B_triv N).FrickeRelation 1 where
  T₀ := 0
  isOfFinAddOrder_T₀ := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, one_nsmul 0⟩
  pointC_fricke τ := by
    have h0 : ratPointC W_triv (0 : W_triv.toAffine.Point) = 0 := by
      rw [ratPointC]
      exact Affine.Point.mapAlong_zero _ _
    rw [h0, one_zsmul, add_zero]
    rfl

private def DenomBaseOne.toDummyHeegnerBaseOne {N : ℕ} [Fact N.Prime] [NeZero N]
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} {bez : D.FrickeBezout fr}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2} (base : DenomBaseOne D fr bez K hK) :
    HeegnerBaseOne (B_triv N) (F_triv N) K hK where
  hdiscr := base.hdiscr
  hCl := base.hCl
  H := base.H
  hmul := base.hmul
  hne := base.hne
  ιK := base.ιK
  τ₁ := base.τ₁
  yK := .some 0 0 (by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    simp [W_triv, WeierstrassCurve.baseChange])
  hyK_C := by
    obtain ⟨_, e⟩ := mapPointKToC_some W_triv K base.ιK (x := (0 : K)) (y := (0 : K)) (by
      rw [Affine.nonsingular_iff', Affine.equation_iff]
      simp [W_triv, WeierstrassCurve.baseChange])
    rw [e, ModularBridge.pointC, Affine.Point.some.injEq]
    simp [B_triv]
  hlat_top := base.hlat_top
  hlat_bot := base.hlat_bot
  hconj_τ₁ := by
    have h0 : ratPointC W_triv (F_triv N).T₀ = 0 := by
      rw [F_triv, ratPointC]
      exact Affine.Point.mapAlong_zero _ _
    rw [h0, one_zsmul, add_zero, ModularBridge.pointC, conjPointC_some]
    congr 1

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} {bez : D.FrickeBezout fr}
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2)

theorem cls_ne_cls'_of_nonempty_denom (base : DenomBaseOne D fr bez K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁ : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty) :
    base.H.cls hK (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) ≠
      base.H.cls' hK (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) :=
  cls_ne_cls'_of_lt hK base.H (kolyvaginConductor s) base.hmul base.hne
    (not_dvd_kolyvaginConductor hK base.H s) (lt_conductor_sq_mul_abs_discr_of_nonempty hB₁ hs)

theorem j_tau1_eq_jPic_one_denom (base : DenomBaseOne D fr bez K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK) :
    j base.τ₁ = jPic K hK ψ 1 1 :=
  j_tau1_eq_jPic_one hK base.toDummyHeegnerBaseOne ψ hψ

theorem natCard_pic_of_inert_denom (base : DenomBaseOne D fr bez K hK)
    {q : ℕ} [Fact q.Prime] [NeZero q] (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) :
    Nat.card (Pic (intAddMulOrder K q)) = q + 1 :=
  natCard_pic_of_inert_baseOne hK base.toDummyHeegnerBaseOne hinert

set_option maxHeartbeats 1000000 in
theorem sum_hecke_one_eq_sum_heegnerTau_denom (base : DenomBaseOne D fr bez K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {q : ℕ} [Fact q.Prime] [NeZero q] [Fintype (Pic (intAddMulOrder K q))]
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNq : ¬ N ∣ q)
    {M : Type*} [AddCommMonoid M] (Φ : ℍ → M)
    (hΦ : ∀ (c' : Pic (intAddMulOrder K q)) (τ τ' : ℍ),
      IsHeegnerPoint hK ψ base.H q hNq c' τ → IsHeegnerPoint hK ψ base.H q hNq c' τ' →
        Φ τ = Φ τ') :
    ∑ A ∈ primitiveReps (q : ℤ),
        Φ (toGLReal (natCast_int_ne_zero q) A • base.τ₁) =
      ∑ c' : Pic (intAddMulOrder K q),
        Φ (heegnerTau hK ψ base.H q hNq c') :=
  sum_hecke_one_eq_sum_heegnerTau hK base.toDummyHeegnerBaseOne ψ hψ hinert hNq Φ hΦ

theorem exists_primitiveRep_isHeegnerPoint_one_denom (base : DenomBaseOne D fr bez K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {q : ℕ} [Fact q.Prime] [NeZero q]
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNq : ¬ N ∣ q) :
    ∃ A ∈ primitiveReps (q : ℤ),
      IsHeegnerPoint hK ψ base.H q hNq 1 (toGLReal (natCast_int_ne_zero q) A • base.τ₁) :=
  exists_primitiveRep_isHeegnerPoint_one_base hK base.toDummyHeegnerBaseOne ψ hψ hinert hNq

end BaseData

/-! ## Local valuation and residue-field helpers -/

section LocalHelpers

/-- In characteristic zero, every complex root of a nonzero polynomial over a separably closed
field `L` (mapped along `ψ : L →+* ℂ`) lifts to a root in `L`. -/
private theorem exists_preimage_root_of_ne_zero {L : Type*} [Field L] [CharZero L]
    [IsSepClosed L] (ψ : L →+* ℂ) :
    ∀ (n : ℕ) (Q : L[X]), Q.natDegree ≤ n → Q ≠ 0 → ∀ {z : ℂ}, (Q.map ψ).eval z = 0 →
      ∃ a : L, ψ a = z ∧ Q.eval a = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Q hdeg hQ0 z hz
    by_cases hu : IsUnit Q
    · exfalso
      obtain ⟨c, hc_unit, hc⟩ := Polynomial.isUnit_iff.mp hu
      have hc0 : c ≠ 0 := hc_unit.ne_zero
      rw [← hc, Polynomial.map_C, Polynomial.eval_C] at hz
      exact (map_ne_zero_iff ψ ψ.injective).mpr hc0 hz
    · obtain ⟨R, hR, S, hRS⟩ := WfDvdMonoid.exists_irreducible_factor hu hQ0
      have hR0 : R ≠ 0 := hR.ne_zero
      have hS0 : S ≠ 0 := fun h0 ↦ hQ0 (by rw [hRS, h0, mul_zero])
      rw [hRS, Polynomial.map_mul, Polynomial.eval_mul] at hz
      rcases mul_eq_zero.mp hz with hRz | hSz
      · have hsep : R.Separable := hR.separable
        have hsplits : R.Splits := by
          have h : (R.map (RingHom.id L)).Splits := IsSepClosed.splits_codomain R hsep
          rwa [Polynomial.map_id] at h
        have hprod : R = Polynomial.C R.leadingCoeff *
            (R.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
          hsplits.eq_prod_roots
        have hmap_prod : R.map ψ = Polynomial.C (ψ R.leadingCoeff) *
            (R.roots.map fun a ↦ Polynomial.X - Polynomial.C (ψ a)).prod := by
          conv_lhs => rw [hprod]
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
          congr 1
          exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by
            simp [Function.comp_apply])
        rw [hmap_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.map_map] at hRz
        have hlc : ψ R.leadingCoeff ≠ 0 :=
          (map_ne_zero_iff ψ ψ.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        have hprod0 := (mul_eq_zero.mp hRz).resolve_left hlc
        obtain ⟨a, ha_mem, ha_ev⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
        simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero] at ha_ev
        have hRa : R.eval a = 0 := (Polynomial.mem_roots hR0).mp ha_mem
        exact ⟨a, ha_ev.symm, by rw [hRS, Polynomial.eval_mul, hRa, zero_mul]⟩
      · have hR_pos : 0 < R.natDegree := by
          by_contra h0
          push Not at h0
          have hdeg0 : R.natDegree = 0 := Nat.eq_zero_of_le_zero h0
          have hRC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          have hc0 : R.coeff 0 ≠ 0 := fun h ↦ hR0 (by rw [hRC, h, map_zero])
          exact hR.not_isUnit (hRC ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
        have hS_lt : S.natDegree < n := by
          have hmul_deg : Q.natDegree = R.natDegree + S.natDegree := by
            rw [hRS, Polynomial.natDegree_mul hR0 hS0]
          omega
        obtain ⟨a, haψ, hSa⟩ := ih S.natDegree hS_lt S le_rfl hS0 hSz
        exact ⟨a, haψ, by rw [hRS, Polynomial.eval_mul, hSa, mul_zero]⟩

private theorem valuation_algebraMap_le_one_iff {A B : Type*} [Field A] [ValuativeRel A]
    [Field B] [ValuativeRel B] [Algebra A B] [ValuativeExtension A B] (x : A) :
    valuation B (algebraMap A B x) ≤ 1 ↔ valuation A x ≤ 1 := by
  rw [← (valuation A).map_one, ← (valuation A).vle_iff_le,
    ← (valuation B).map_one, ← map_one (algebraMap A B), ← (valuation B).vle_iff_le]
  exact ValuativeExtension.vle_iff_vle (A := A) (B := B)

private theorem valuation_algebraMap_lt_one_iff {A B : Type*} [Field A] [ValuativeRel A]
    [Field B] [ValuativeRel B] [Algebra A B] [ValuativeExtension A B] (x : A) :
    valuation B (algebraMap A B x) < 1 ↔ valuation A x < 1 := by
  constructor <;> intro h <;> by_contra hge <;> push Not at hge
  · have hvle : (1 : A) ≤ᵥ x := by rw [(valuation A).vle_iff_le, map_one]; exact hge
    have hvle' := (ValuativeExtension.vle_iff_vle (A := A) (B := B)).mpr hvle
    have hge' := (valuation B).vle_iff_le.mp hvle'
    rw [map_one] at hge'
    exact not_lt_of_ge hge' h
  · have hvle : (algebraMap A B 1) ≤ᵥ algebraMap A B x := by
      rw [(valuation B).vle_iff_le, map_one]; exact hge
    have hvle' := (ValuativeExtension.vle_iff_vle (A := A) (B := B)).mp hvle
    have hge' := (valuation A).vle_iff_le.mp hvle'
    rw [map_one] at hge'
    exact not_lt_of_ge hge' h

private theorem valuation_le_one_of_monic_awayInt_j {N : ℕ} {Ω : Type*} [Field Ω] [CharZero Ω]
    [ValuativeRel Ω] {M : ℤ} (hM : M ≠ 0) (hvM : valuation Ω (M : Ω) = 1)
    {j_Ω z : Ω} (hj : valuation Ω j_Ω ≤ 1) (P : Fin (N + 1) → (AwayInt M)[X])
    (hrel : z ^ (N + 1) + ∑ k : Fin (N + 1),
      (P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω * z ^ (k : ℕ) = 0) :
    valuation Ω z ≤ 1 := by
  set v := valuation Ω
  have haway_le : ∀ x : AwayInt M, v (algebraMap ℚ Ω x.val) ≤ 1 := fun x ↦ by
    obtain ⟨a, k, hx⟩ := AwayInt.exists_int_div_pow hM x
    have hMF : (M : Ω) ≠ 0 := Int.cast_ne_zero.mpr hM
    have hmul : (M : Ω) ^ k * algebraMap ℚ Ω x.val = (a : Ω) := by
      rw [hx, map_div₀, map_intCast, map_pow, map_intCast,
        mul_div_cancel₀ _ (pow_ne_zero k hMF)]
    have hval := congrArg v hmul
    rw [map_mul, map_pow, hvM, one_pow, one_mul] at hval
    rw [hval]
    exact valuation_intCast_le_one v a
  have hPk_le : ∀ k : Fin (N + 1),
      v ((P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω) ≤ 1 := fun k ↦ by
    rw [Polynomial.eval₂_eq_sum_range]
    refine Valuation.map_sum_le v fun i _ ↦ ?_
    rw [map_mul, map_pow]
    change v (algebraMap ℚ Ω ((P k).coeff i).val) * v j_Ω ^ i ≤ 1
    calc v (algebraMap ℚ Ω ((P k).coeff i).val) * v j_Ω ^ i
        ≤ 1 * 1 ^ i := mul_le_mul' (haway_le _) (pow_le_pow_left' hj i)
      _ = 1 := by simp
  by_contra hgt
  push Not at hgt
  have hsum_lt :
      v (∑ k : Fin (N + 1),
        (P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω * z ^ (k : ℕ)) <
      v (z ^ (N + 1)) := by
    refine Valuation.map_sum_lt v
      (by rw [map_pow]; exact (pow_pos (zero_lt_one.trans hgt) (N + 1)).ne') fun k _ ↦ ?_
    rw [map_mul, map_pow, map_pow]
    calc v ((P k).eval₂ _ _) * v z ^ (k : ℕ)
        ≤ 1 * v z ^ (k : ℕ) := mul_le_mul_of_nonneg_right (hPk_le k) zero_le
      _ = v z ^ (k : ℕ) := one_mul _
      _ < v z ^ (N + 1) := pow_lt_pow_right₀ hgt k.isLt
  have heq : v (z ^ (N + 1)) =
      v (∑ k : Fin (N + 1),
        (P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω * z ^ (k : ℕ)) := by
    rw [eq_neg_of_add_eq_zero_left hrel, Valuation.map_neg]
  exact hsum_lt.ne heq.symm

/-- If `CharP 𝓀[L] ℓ` and `ℓ ∤ n`, then `valuation L (n : L) = 1`. -/
theorem valuation_intCast_eq_one_of_not_dvd {L : Type*} [Field L] [ValuativeRel L]
    {ℓ : ℕ} [CharP 𝓀[L] ℓ] {n : ℤ} (hℓn : ¬ ((ℓ : ℤ) ∣ n)) :
    valuation L (n : L) = 1 := by
  have hle := valuation_intCast_le_one (valuation L) n
  have hnotlt : ¬ valuation L (n : L) < 1 := by
    intro hlt
    have hnu : ¬ IsUnit (n : 𝒪[L]) :=
      (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := valuation L)
        (x := (n : 𝒪[L]))).mpr (by simpa using hlt)
    have hres0 : residue 𝒪[L] (n : 𝒪[L]) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    rw [map_intCast] at hres0
    exact hℓn ((CharP.intCast_eq_zero_iff 𝓀[L] ℓ n).mp hres0)
  exact le_antisymm hle (not_lt.mp hnotlt)

/-- If `CharP 𝓀[L] ℓ` and `ℓ` divides neither `m.num` nor `m.den`, then `valuation L (m : L) = 1`. -/
theorem valuation_ratCast_eq_one_of_not_dvd {L : Type*} [Field L] [ValuativeRel L]
    {ℓ : ℕ} [CharP 𝓀[L] ℓ] {m : ℚ}
    (hnum : ¬ ((ℓ : ℤ) ∣ m.num)) (hden : ¬ ((ℓ : ℤ) ∣ (m.den : ℤ))) :
    valuation L (m : L) = 1 := by
  have h1 : (m : L) = (m.num : L) / ((m.den : ℤ) : L) := by
    rw [Rat.cast_def, Int.cast_natCast]
  rw [h1, map_div₀, valuation_intCast_eq_one_of_not_dvd hnum,
    valuation_intCast_eq_one_of_not_dvd hden, div_one]

/-- **Ultrametric Bézout unit lemma**: if `u, d, v, df` have valuation `≤ 1` and `u·d + v·df = m`
with `valuation m = 1`, then `valuation d = 1` or `valuation df = 1`. -/
theorem valuation_eq_one_or_of_bezout {L : Type*} [Field L] [ValuativeRel L]
    {u d v df m : L} (hu : valuation L u ≤ 1) (hd : valuation L d ≤ 1)
    (hv : valuation L v ≤ 1) (hdf : valuation L df ≤ 1)
    (hbez : u * d + v * df = m) (hm : valuation L m = 1) :
    valuation L d = 1 ∨ valuation L df = 1 := by
  by_contra h
  push Not at h
  have hd_lt : valuation L d < 1 := lt_of_le_of_ne hd h.1
  have hdf_lt : valuation L df < 1 := lt_of_le_of_ne hdf h.2
  have h1 : valuation L (u * d) < 1 := by
    rw [map_mul]
    calc valuation L u * valuation L d ≤ 1 * valuation L d :=
          mul_le_mul_of_nonneg_right hu zero_le
      _ = valuation L d := one_mul _
      _ < 1 := hd_lt
  have h2 : valuation L (v * df) < 1 := by
    rw [map_mul]
    calc valuation L v * valuation L df ≤ 1 * valuation L df :=
          mul_le_mul_of_nonneg_right hv zero_le
      _ = valuation L df := one_mul _
      _ < 1 := hdf_lt
  have hlt : valuation L (u * d + v * df) < 1 :=
    (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
  rw [hbez, hm] at hlt
  exact lt_irrefl _ hlt

/-- **Residue-field division preserves coordinatewise Frobenius congruence**: if `(a₁, a₀)` and
`(d₁, d₀)` satisfy coordinatewise `n`-th power Frobenius congruences and `valuation Kw d₀ = 1`,
then `d₀ ≠ 0`, `d₁ ≠ 0`, `valuation F d₁ = 1`, and `(a₁ / d₁^k, a₀ / d₀^k)` satisfies the same
Frobenius congruence. -/
theorem frob_cong_div_pow {Kw F : Type*} [Field Kw] [ValuativeRel Kw]
    [Field F] [ValuativeRel F] [Algebra Kw F] [ValuativeExtension Kw F]
    {a₁ d₁ : F} {a₀ d₀ : Kw} (n k : ℕ)
    (ha₁ : valuation F a₁ ≤ 1) (ha₀ : valuation Kw a₀ ≤ 1)
    (ha_eq : residue 𝒪[F] ⟨a₁, ((valuation F).mem_valuationSubring_iff _).mpr ha₁⟩ =
      algebraMap 𝓀[Kw] 𝓀[F]
        (residue 𝒪[Kw] ⟨a₀, ((valuation Kw).mem_valuationSubring_iff _).mpr ha₀⟩) ^ n)
    (hd₁ : valuation F d₁ ≤ 1) (hd₀ : valuation Kw d₀ ≤ 1)
    (hd_eq : residue 𝒪[F] ⟨d₁, ((valuation F).mem_valuationSubring_iff _).mpr hd₁⟩ =
      algebraMap 𝓀[Kw] 𝓀[F]
        (residue 𝒪[Kw] ⟨d₀, ((valuation Kw).mem_valuationSubring_iff _).mpr hd₀⟩) ^ n)
    (hd₀_unit : valuation Kw d₀ = 1) :
    d₀ ≠ 0 ∧ d₁ ≠ 0 ∧
    ∃ (hq₁ : valuation F (a₁ / d₁ ^ k) ≤ 1) (hq₀ : valuation Kw (a₀ / d₀ ^ k) ≤ 1),
      residue 𝒪[F] ⟨a₁ / d₁ ^ k, ((valuation F).mem_valuationSubring_iff _).mpr hq₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F]
          (residue 𝒪[Kw] ⟨a₀ / d₀ ^ k, ((valuation Kw).mem_valuationSubring_iff _).mpr hq₀⟩) ^ n := by
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hd₀_unit
    exact zero_ne_one hd₀_unit
  let d₀O : 𝒪[Kw] := ⟨d₀, ((valuation Kw).mem_valuationSubring_iff _).mpr hd₀⟩
  let d₁O : 𝒪[F] := ⟨d₁, ((valuation F).mem_valuationSubring_iff _).mpr hd₁⟩
  have hres_d₀_ne : residue 𝒪[Kw] d₀O ≠ 0 := by
    intro h0
    have hnu : ¬ IsUnit d₀O :=
      (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    have hlt := (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := valuation Kw)
      (x := d₀O)).mp hnu
    change valuation Kw d₀ < 1 at hlt
    rw [hd₀_unit] at hlt
    exact lt_irrefl _ hlt
  have hres_d₁_ne : residue 𝒪[F] d₁O ≠ 0 := by
    rw [hd_eq]
    exact pow_ne_zero n ((map_ne_zero_iff _ (algebraMap 𝓀[Kw] 𝓀[F]).injective).mpr hres_d₀_ne)
  have hd₁_unit : valuation F d₁ = 1 := by
    refine le_antisymm hd₁ (not_lt.mp fun hlt ↦ hres_d₁_ne ?_)
    have hnu : ¬ IsUnit d₁O :=
      (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := valuation F) (x := d₁O)).mpr hlt
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hd₁_ne : d₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hd₁_unit
    exact zero_ne_one hd₁_unit
  have hq₁ : valuation F (a₁ / d₁ ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, hd₁_unit, one_pow, div_one]
    exact ha₁
  have hq₀ : valuation Kw (a₀ / d₀ ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, hd₀_unit, one_pow, div_one]
    exact ha₀
  refine ⟨hd₀_ne, hd₁_ne, hq₁, hq₀, ?_⟩
  let q₁O : 𝒪[F] := ⟨a₁ / d₁ ^ k, ((valuation F).mem_valuationSubring_iff _).mpr hq₁⟩
  let q₀O : 𝒪[Kw] := ⟨a₀ / d₀ ^ k, ((valuation Kw).mem_valuationSubring_iff _).mpr hq₀⟩
  let a₁O : 𝒪[F] := ⟨a₁, ((valuation F).mem_valuationSubring_iff _).mpr ha₁⟩
  let a₀O : 𝒪[Kw] := ⟨a₀, ((valuation Kw).mem_valuationSubring_iff _).mpr ha₀⟩
  have hmul₁ : q₁O * d₁O ^ k = a₁O := by
    apply Subtype.ext
    change (a₁ / d₁ ^ k) * d₁ ^ k = a₁
    exact div_mul_cancel₀ a₁ (pow_ne_zero k hd₁_ne)
  have hmul₀ : q₀O * d₀O ^ k = a₀O := by
    apply Subtype.ext
    change (a₀ / d₀ ^ k) * d₀ ^ k = a₀
    exact div_mul_cancel₀ a₀ (pow_ne_zero k hd₀_ne)
  have hres₁ : residue 𝒪[F] q₁O * residue 𝒪[F] d₁O ^ k = residue 𝒪[F] a₁O := by
    have h := congrArg (residue 𝒪[F]) hmul₁
    simpa [map_mul, map_pow] using h
  have hres₀ : residue 𝒪[Kw] q₀O * residue 𝒪[Kw] d₀O ^ k = residue 𝒪[Kw] a₀O := by
    have h := congrArg (residue 𝒪[Kw]) hmul₀
    simpa [map_mul, map_pow] using h
  have hres₀_F : algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] q₀O) ^ n * residue 𝒪[F] d₁O ^ k =
      residue 𝒪[F] a₁O := by
    have h := congrArg (fun x : 𝓀[Kw] ↦ algebraMap 𝓀[Kw] 𝓀[F] x ^ n) hres₀
    simp only [map_mul, map_pow, mul_pow] at h
    rw [← pow_mul, mul_comm k n, pow_mul, ← hd_eq, ← ha_eq] at h
    exact h
  exact mul_right_cancel₀ (pow_ne_zero k hres_d₁_ne) (hres₁.trans hres₀_F.symm)

/-- Predicate stating that `ℓ` does not divide the coordinate denominators of a `ℚ`-rational point
`T : W.toAffine.Point`. -/
def RatPointGoodAt (W : WeierstrassCurve ℚ) (ℓ : ℕ) : W.toAffine.Point → Prop
  | .zero => True
  | .some x y _ => ¬ ((ℓ : ℤ) ∣ (x.den : ℤ)) ∧ ¬ ((ℓ : ℤ) ∣ (y.den : ℤ))

/-- Helper: any rational `r : ℚ` with `ℓ ∤ r.den` maps to an `𝒪[F]`- and `𝒪[Kw]`-integral element
satisfying `res_F(r) = algebraMap (res_Kw(r)) ^ ℓ`. -/
private theorem rat_coord_frob_cong {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (w : HeightOneSpectrum (𝓞 K)) (ℓ : ℕ) [Fact ℓ.Prime] [CharP 𝓀[w.adicCompletion K] ℓ]
    (f f_s : ℕ) [NeZero f] [NeZero f_s]
    (hsplit : ∀ g : AbsoluteGaloisGroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    (r : ℚ) (hr : ¬ ((ℓ : ℤ) ∣ (r.den : ℤ))) :
    let Kw := w.adicCompletion K
    let F := ringClassLocalField K w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
    ∃ (hr₁ : valuation F (ringClassToLocal K w f_s (algebraMap ℚ (ringClassFieldOf K f_s) r)) ≤ 1)
      (hr₀ : valuation Kw (ringClassSplitToLocal K w f hsplit (algebraMap ℚ (ringClassFieldOf K f) r)) ≤ 1),
      residue 𝒪[F] ⟨ringClassToLocal K w f_s (algebraMap ℚ (ringClassFieldOf K f_s) r),
          ((valuation F).mem_valuationSubring_iff _).mpr hr₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F]
          (residue 𝒪[Kw] ⟨ringClassSplitToLocal K w f hsplit (algebraMap ℚ (ringClassFieldOf K f) r),
            ((valuation Kw).mem_valuationSubring_iff _).mpr hr₀⟩) ^ ℓ := by
  intro Kw F
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  have hchar_F : CharP 𝓀[F] ℓ :=
    (RingHom.charP_iff_charP (algebraMap 𝓀[Kw] 𝓀[F]) ℓ).mp inferInstance
  have hr_F : ringClassToLocal K w f_s (algebraMap ℚ (ringClassFieldOf K f_s) r) = (r : F) := by
    rw [eq_ratCast, map_ratCast]
  have hr_Kw : ringClassSplitToLocal K w f hsplit (algebraMap ℚ (ringClassFieldOf K f) r) = (r : Kw) := by
    rw [eq_ratCast, map_ratCast]
  have hden_Kw : valuation Kw ((r.den : ℤ) : Kw) = 1 := valuation_intCast_eq_one_of_not_dvd hr
  have hden_F : valuation F ((r.den : ℤ) : F) = 1 := valuation_intCast_eq_one_of_not_dvd hr
  have hr₀_val : valuation Kw (r : Kw) ≤ 1 := by
    rw [Rat.cast_def, map_div₀, show ((r.den : ℕ) : Kw) = ((r.den : ℤ) : Kw) by norm_cast,
      hden_Kw, div_one]
    exact valuation_intCast_le_one (valuation Kw) r.num
  have hr₁_val : valuation F (r : F) ≤ 1 := by
    rw [Rat.cast_def, map_div₀, show ((r.den : ℕ) : F) = ((r.den : ℤ) : F) by norm_cast,
      hden_F, div_one]
    exact valuation_intCast_le_one (valuation F) r.num
  have hr₁ : valuation F (ringClassToLocal K w f_s (algebraMap ℚ (ringClassFieldOf K f_s) r)) ≤ 1 := by
    rwa [hr_F]
  have hr₀ : valuation Kw (ringClassSplitToLocal K w f hsplit (algebraMap ℚ (ringClassFieldOf K f) r)) ≤ 1 := by
    rwa [hr_Kw]
  refine ⟨hr₁, hr₀, ?_⟩
  let r₀O : 𝒪[Kw] := ⟨ringClassSplitToLocal K w f hsplit (algebraMap ℚ (ringClassFieldOf K f) r),
    ((valuation Kw).mem_valuationSubring_iff _).mpr hr₀⟩
  let r₁O : 𝒪[F] := ⟨ringClassToLocal K w f_s (algebraMap ℚ (ringClassFieldOf K f_s) r),
    ((valuation F).mem_valuationSubring_iff _).mpr hr₁⟩
  have hO_eq : r₁O = algebraMap 𝒪[Kw] 𝒪[F] r₀O := by
    apply Subtype.ext
    change ringClassToLocal K w f_s (algebraMap ℚ (ringClassFieldOf K f_s) r) =
      algebraMap Kw F (ringClassSplitToLocal K w f hsplit (algebraMap ℚ (ringClassFieldOf K f) r))
    rw [hr_F, hr_Kw, map_ratCast]
  have hres_eq : residue 𝒪[F] r₁O = algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] r₀O) := by
    rw [hO_eq, ← ResidueField.algebraMap_residue]
  -- Show `(residue 𝒪[Kw] r₀O) ^ ℓ = residue 𝒪[Kw] r₀O` since `r = r.num / r.den`.
  have hmul : r₀O * (r.den : 𝒪[Kw]) = (r.num : 𝒪[Kw]) := by
    apply Subtype.ext
    change ringClassSplitToLocal K w f hsplit (algebraMap ℚ (ringClassFieldOf K f) r) *
      (r.den : Kw) = (r.num : Kw)
    rw [hr_Kw, Rat.cast_def]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)
  have hres_mul : residue 𝒪[Kw] r₀O * (r.den : 𝓀[Kw]) = (r.num : 𝓀[Kw]) := by
    have h := congrArg (residue 𝒪[Kw]) hmul
    simpa [map_mul, map_natCast, map_intCast] using h
  have hden_res_ne : (r.den : 𝓀[Kw]) ≠ 0 := by
    intro h0
    have h0' : ((r.den : ℤ) : 𝓀[Kw]) = 0 := by simpa using h0
    exact hr ((CharP.intCast_eq_zero_iff 𝓀[Kw] ℓ (r.den : ℤ)).mp h0')
  have hpow_int : ∀ z : ℤ, (z : 𝓀[Kw]) ^ ℓ = (z : 𝓀[Kw]) := fun z ↦ by
    have hcast : (z : 𝓀[Kw]) = ZMod.castHom (dvd_refl ℓ) 𝓀[Kw] (z : ZMod ℓ) := by simp
    rw [hcast, ← map_pow, ZMod.pow_card]
  have hpow_nat : ∀ n : ℕ, (n : 𝓀[Kw]) ^ ℓ = (n : 𝓀[Kw]) := fun n ↦ by
    simpa using hpow_int (n : ℤ)
  have hres_pow : (residue 𝒪[Kw] r₀O) ^ ℓ = residue 𝒪[Kw] r₀O := by
    apply mul_right_cancel₀ hden_res_ne
    have h := congrArg (· ^ ℓ) hres_mul
    rw [mul_pow, hpow_nat, hpow_int] at h
    exact h.trans hres_mul.symm
  rw [hres_eq, ← map_pow, hres_pow]

open scoped Classical in
/-- **Rational points are fixed by Frobenius reduction**: for any `ℚ`-rational point `T` whose
coordinate denominators are coprime to `ℓ`, `ringClassRedAt (ratPointAt T) = ringClassFrobRedAt (ratPointAt T)`. -/
theorem ringClassRedAt_ratPointAt_eq_frob {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (q : KolyvaginPlaceAway K W p B₁) (hgood : HasGoodReductionAt W q.1.v)
    (f_s f : ℕ) [NeZero f_s] [NeZero f]
    (hsplit : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    (T : W.toAffine.Point) (hT : RatPointGoodAt W (kolyvaginPrime K W p B₁ q) T) :
    ringClassRedAt W q.1 hgood f_s (ratPointAt W K (ringClassFieldOf K f_s) T) =
      ringClassFrobRedAt W q.1 hgood f_s f hsplit (ratPointAt W K (ringClassFieldOf K f) T) := by
  cases T with
  | zero =>
    have h0s : ratPointAt W K (ringClassFieldOf K f_s) Affine.Point.zero = 0 := by
      rw [ratPointAt]; exact Affine.Point.mapAlong_zero _ _
    have h0f : ratPointAt W K (ringClassFieldOf K f) Affine.Point.zero = 0 := by
      rw [ratPointAt]; exact Affine.Point.mapAlong_zero _ _
    rw [h0s, h0f, map_zero, map_zero]
  | some x y hns =>
    set ℓ := kolyvaginPrime K W p B₁ q
    have hℓ : ℓ.Prime := kolyvaginPrime_prime q
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have _ := q.1.w.finitePadicExtension
    have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
      HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
    have hchar_Kw : CharP 𝓀[q.1.w.adicCompletion K] ℓ := by
      have h := charP_residueField (q.1.w.adicCompletion K)
        (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
      rw [hunder_w] at h
      exact h
    obtain ⟨hx₁, hx₀, hx_eq⟩ := rat_coord_frob_cong q.1.w ℓ f f_s hsplit x hT.1
    obtain ⟨hy₁, hy₀, hy_eq⟩ := rat_coord_frob_cong q.1.w ℓ f f_s hsplit y hT.2
    have hns_s : ((W⁄K)⁄(ringClassFieldOf K f_s)).toAffine.Nonsingular
        (algebraMap ℚ (ringClassFieldOf K f_s) x) (algebraMap ℚ (ringClassFieldOf K f_s) y) :=
      (Affine.map_nonsingular W.toAffine (algebraMap ℚ (ringClassFieldOf K f_s)).injective x y).mpr hns
    have hns_f : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
        (algebraMap ℚ (ringClassFieldOf K f) x) (algebraMap ℚ (ringClassFieldOf K f) y) :=
      (Affine.map_nonsingular W.toAffine (algebraMap ℚ (ringClassFieldOf K f)).injective x y).mpr hns
    have hP : ratPointAt W K (ringClassFieldOf K f_s) (.some x y hns) = .some _ _ hns_s := by
      rw [ratPointAt, Affine.Point.mapAlong_some]
      congr 1
    have hQ : ratPointAt W K (ringClassFieldOf K f) (.some x y hns) = .some _ _ hns_f := by
      rw [ratPointAt, Affine.Point.mapAlong_some]
      congr 1
    have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
      natCard_residueField_rat_eq_primesEquiv q.1.v
    exact ringClassRedAt_eq_ringClassFrobRedAt_of_coords W q.1 hgood f_s f hsplit
      hP hQ ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

end LocalHelpers

/-! ## Conductor-1 singleton coordinatewise Frobenius congruence for `DenomBaseOne` -/

section SingletonCoord

private theorem kronecker_sep_rel_denom_base_one
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} {bez : D.FrickeBezout fr}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : DenomBaseOne D fr bez K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {M : ℤ} (hM : M ≠ 0) {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M) G)
    {x₀ : K} (hx₀_eq : base.ιK x₀ = G base.τ₁)
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    (hNℓ : ¬ N ∣ ℓ) (hnd_ℓ : base.H.cls hK ℓ hNℓ ≠ base.H.cls' hK ℓ hNℓ)
    (hℓM : ¬ ((ℓ : ℤ) ∣ M)) :
    ∃ (j₁ : SeparableClosure K) (P_G : Fin (N + 1) → (AwayInt M)[X])
      (P_k : ℕ → Fin (N + 1) → (AwayInt M)[X]) (g_sep : ℕ → SeparableClosure K),
      IsIntegral ℤ j₁ ∧
      let F₁_sep : SeparableClosure K :=
        (ringClassFieldOf K ℓ).val
          (heegnerValue hK ψ base.H ℓ ((hG.baseChange ℚ).ratExpr Fact.out) hNℓ 1)
      let x₀_sep : SeparableClosure K := algebraMap K (SeparableClosure K) x₀
      ((F₁_sep - x₀_sep ^ ℓ) * (F₁_sep ^ ℓ - x₀_sep) +
        (ℓ : SeparableClosure K) * ∑ k ∈ Finset.range (ℓ + 1), g_sep k * F₁_sep ^ k = 0) ∧
      (x₀_sep ^ (N + 1) + ∑ r : Fin (N + 1),
        (P_G r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
          x₀_sep ^ (r : ℕ) = 0) ∧
      (∀ k : ℕ, (g_sep k) ^ (N + 1) + ∑ r : Fin (N + 1),
        (P_k k r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
          (g_sep k) ^ (r : ℕ) = 0) := by
  have hN : N.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓN : ℓ ≠ N := fun h ↦ base.H.not_isPrime_span hK (h ▸ hinert)
  obtain ⟨A, hA, hτ'⟩ :=
    exists_primitiveRep_isHeegnerPoint_one_denom hK base ψ hψ hinert hNℓ
  set τ' : ℍ := toGLReal (natCast_int_ne_zero ℓ) A • base.τ₁
  set P := cyclicIsogenyPolynomial ℓ G base.τ₁
  set Q := (Polynomial.X - Polynomial.C (G base.τ₁ ^ ℓ)) *
    (Polynomial.X ^ ℓ - Polynomial.C (G base.τ₁))
  have hP_eval : P.eval (G τ') = 0 := by
    simp only [P, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hA (by simp [τ'])
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = ℓ + 1 := by
    dsimp only [P, cyclicIsogenyPolynomial]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp [card_primitiveReps hℓ]
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero)
  have hQ_deg : Q.natDegree = ℓ + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
      (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero).ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow_sub_C, add_comm]
  have hPQ_coeff_ge : ∀ k : ℕ, ℓ + 1 ≤ k → (P - Q).coeff k = 0 := fun k hk ↦ by
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have h1 : P.coeff (ℓ + 1) = 1 := by rw [← hP_deg]; exact hP_monic.coeff_natDegree
      have h2 : Q.coeff (ℓ + 1) = 1 := by rw [← hQ_deg]; exact hQ_monic.coeff_natDegree
      rw [h1, h2, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt), sub_self]
  have hPQ_eq : P - Q =
      ∑ k ∈ Finset.range (ℓ + 1), Polynomial.C ((ℓ : ℂ) * kroneckerQuot ℓ G k base.τ₁) *
        Polynomial.X ^ k := by
    ext k
    rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hk : k < ℓ + 1
    · simp only [Finset.mem_range, hk, ↓reduceIte, Polynomial.coeff_sub, kroneckerQuot]
      exact (mul_div_cancel₀ _ hℓC).symm
    · simp only [Finset.mem_range, hk, ↓reduceIte]
      exact hPQ_coeff_ge k (not_lt.mp hk)
  have hC_rel : (G τ' - G base.τ₁ ^ ℓ) * (G τ' ^ ℓ - G base.τ₁) +
      (ℓ : ℂ) * ∑ k ∈ Finset.range (ℓ + 1), kroneckerQuot ℓ G k base.τ₁ * G τ' ^ k = 0 := by
    have h1 : Q.eval (G τ') + (P - Q).eval (G τ') = 0 := by
      rw [← Polynomial.eval_add, add_sub_cancel, hP_eval]
    have hQ_ev : Q.eval (G τ') = (G τ' - G base.τ₁ ^ ℓ) * (G τ' ^ ℓ - G base.τ₁) := by
      simp [Q]
    have hPQ_ev : (P - Q).eval (G τ') =
        (ℓ : ℂ) * ∑ k ∈ Finset.range (ℓ + 1), kroneckerQuot ℓ G k base.τ₁ * G τ' ^ k := by
      rw [hPQ_eq]
      change Polynomial.evalRingHom (G τ') _ = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_assoc]
    rwa [hQ_ev, hPQ_ev] at h1
  set j₁ : SeparableClosure K := (ringClassFieldOf K 1).val (jRCF K hK ψ 1 1)
  have hψ_j₁ : ψ j₁ = TauCeti.ModularForm.j base.τ₁ := by
    have h1 : ψ j₁ = jPic K hK ψ 1 1 := RatExpr.psiRCF_jRCF hK ψ 1 1
    exact h1.trans (j_tau1_eq_jPic_one_denom hK base ψ hψ).symm
  have hj₁_int : IsIntegral ℤ j₁ :=
    (isIntegral_jRCF hK ψ 1 1).map (ringClassFieldOf K 1).val.toRingHom.toIntAlgHom
  have hlift : ∀ (h : ℍ → ℂ), IsGamma0Fn N (AwayInt M) h →
      ∃ (P_h : Fin (N + 1) → (AwayInt M)[X]) (a : SeparableClosure K),
        ψ a = h base.τ₁ ∧
        a ^ (N + 1) + ∑ r : Fin (N + 1),
          (P_h r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
            a ^ (r : ℕ) = 0 := fun h hh ↦ by
    obtain ⟨P_h, hP_h⟩ := exists_monic_poly_j_eval_eq_zero hN hh
    let Q_sep : (SeparableClosure K)[X] :=
      Polynomial.X ^ (N + 1) + ∑ r : Fin (N + 1),
        Polynomial.C ((P_h r).eval₂
          ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁) *
          Polynomial.X ^ (r : ℕ)
    have hQ_monic : Q_sep.Monic := by
      have hdeg : (∑ r : Fin (N + 1),
          Polynomial.C ((P_h r).eval₂
            ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁) *
            Polynomial.X ^ (r : ℕ)).degree < ((N + 1 : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_sum_le _ _).trans_lt <|
          (Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun r _ ↦
            (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr r.isLt)
      exact Polynomial.monic_X_pow_add hdeg
    have hQ_evalC : (Q_sep.map ψ).eval (h base.τ₁) = 0 := by
      have hmap : Q_sep.map ψ = Polynomial.X ^ (N + 1) + ∑ r : Fin (N + 1),
          Polynomial.C (aeval (TauCeti.ModularForm.j base.τ₁) (P_h r)) *
            Polynomial.X ^ (r : ℕ) := by
        simp only [Q_sep, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 2
        rw [Polynomial.hom_eval₂, hψ_j₁, Polynomial.aeval_def]
        congr 1
        ext c
        change ψ (algebraMap ℚ (SeparableClosure K) c.val) = algebraMap (AwayInt M) ℂ c
        rw [eq_ratCast, map_ratCast, AwayInt.algebraMap_complex_apply]
      rw [hmap]
      change Polynomial.evalRingHom (h base.τ₁) _ = 0
      simp only [map_add, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, Polynomial.eval_C]
      exact hP_h base.τ₁
    obtain ⟨a, haψ, ha_root⟩ := exists_preimage_root_of_ne_zero ψ Q_sep.natDegree Q_sep le_rfl
      hQ_monic.ne_zero hQ_evalC
    refine ⟨P_h, a, haψ, ?_⟩
    change Polynomial.evalRingHom a Q_sep = 0 at ha_root
    simp only [Q_sep, map_add, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C] at ha_root
    exact ha_root
  have hgk_ex : ∀ k : ℕ, ∃ (P_k : Fin (N + 1) → (AwayInt M)[X]) (a : SeparableClosure K),
      ψ a = kroneckerQuot ℓ G k base.τ₁ ∧
      a ^ (N + 1) + ∑ r : Fin (N + 1),
        (P_k r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
          a ^ (r : ℕ) = 0 := fun k ↦
    hlift (kroneckerQuot ℓ G k) (isGamma0Fn_kroneckerQuot hN hℓ hℓN hM hℓM hG k)
  choose P_k g_sep hg_ψ hg_rel using hgk_ex
  obtain ⟨P_G, a₀, ha₀_ψ, ha₀_rel⟩ := hlift G hG
  set x₀_sep : SeparableClosure K := algebraMap K (SeparableClosure K) x₀
  have hx₀_ψ : ψ x₀_sep = G base.τ₁ := by
    have h1 : ψ x₀_sep = base.ιK x₀ := congrArg (fun f : K →+* ℂ ↦ f x₀) hψ
    exact h1.trans hx₀_eq
  have hx₀_eq_a₀ : x₀_sep = a₀ := ψ.injective (hx₀_ψ.trans ha₀_ψ.symm)
  have hx₀_rel : x₀_sep ^ (N + 1) + ∑ r : Fin (N + 1),
      (P_G r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
        x₀_sep ^ (r : ℕ) = 0 := hx₀_eq_a₀ ▸ ha₀_rel
  set F₁_base := heegnerValue hK ψ base.H ℓ ((hG.baseChange ℚ).ratExpr Fact.out) hNℓ 1
  set F₁_sep : SeparableClosure K := (ringClassFieldOf K ℓ).val F₁_base
  have hF₁_ψ : ψ F₁_sep = G τ' :=
    psi_heegnerValue hK ψ base.H ℓ _ hNℓ (Or.inr base.hdiscr) hnd_ℓ 1 hτ'
  have hsep_rel : (F₁_sep - x₀_sep ^ ℓ) * (F₁_sep ^ ℓ - x₀_sep) +
      (ℓ : SeparableClosure K) * ∑ k ∈ Finset.range (ℓ + 1), g_sep k * F₁_sep ^ k = 0 := by
    apply ψ.injective
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum,
      hF₁_ψ, hx₀_ψ, hg_ψ]
    exact hC_rel
  exact ⟨j₁, P_G, P_k, g_sep, hj₁_int, hsep_rel, hx₀_rel, hg_rel⟩

private theorem local_bounds_denom_base_one
    {N ℓ : ℕ} [NeZero ℓ] {M : ℤ} (hM : M ≠ 0) (hℓM : ¬ ((ℓ : ℤ) ∣ M))
    {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K))
    [CharP 𝓀[w.adicCompletion K] ℓ]
    {x₀ : K} {x₁ : ringClassFieldOf K ℓ}
    {j₁ : SeparableClosure K} {P_G : Fin (N + 1) → (AwayInt M)[X]}
    {P_k : ℕ → Fin (N + 1) → (AwayInt M)[X]} {g_sep : ℕ → SeparableClosure K}
    (γLift : AbsoluteGaloisGroup K)
    (hj₁_int : IsIntegral ℤ j₁)
    (hx₀_rel : (algebraMap K (SeparableClosure K) x₀) ^ (N + 1) + ∑ r : Fin (N + 1),
      (P_G r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
        (algebraMap K (SeparableClosure K) x₀) ^ (r : ℕ) = 0)
    (hg_rel : ∀ k : ℕ, (g_sep k) ^ (N + 1) + ∑ r : Fin (N + 1),
      (P_k k r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
        (g_sep k) ^ (r : ℕ) = 0)
    (hsep_rel_γ :
      ((ringClassFieldOf K ℓ).val x₁ - (algebraMap K (SeparableClosure K) x₀) ^ ℓ) *
        ((ringClassFieldOf K ℓ).val x₁ ^ ℓ - algebraMap K (SeparableClosure K) x₀) +
      (ℓ : SeparableClosure K) * ∑ k ∈ Finset.range (ℓ + 1),
        γLift (g_sep k) * (ringClassFieldOf K ℓ).val x₁ ^ k = 0) :
    let Kw := w.adicCompletion K
    let F_loc := ringClassLocalField K w ℓ
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
    valuation F_loc (ringClassToLocal K w ℓ x₁) ≤ 1 →
      valuation Kw (algebraMap K Kw x₀) ≤ 1 ∧
      valuation F_loc
        ((ringClassToLocal K w ℓ x₁ - algebraMap Kw F_loc (algebraMap K Kw x₀) ^ ℓ) *
          (ringClassToLocal K w ℓ x₁ ^ ℓ - algebraMap Kw F_loc (algebraMap K Kw x₀))) < 1 := by
  intro Kw F_loc hx₁
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  let Ω := AlgebraicClosure Kw
  let _ := algebraicExtensionValuativeRel Kw Ω
  have _ : ValuativeExtension Kw Ω := algebraicExtension_valuativeExtension Kw Ω
  let ιF := ringClassToLocal K w ℓ
  let iSep : SeparableClosure Kw →ₐ[Kw] Ω := (separableClosure Kw Ω).val
  let loc : SeparableClosure K →ₐ[K] Ω := (iSep.restrictScalars K).comp (localization w)
  have hloc_K : ∀ c : K, loc (algebraMap K (SeparableClosure K) c) =
      algebraMap Kw Ω (algebraMap K Kw c) := fun c ↦ by
    change iSep ((localization w) (algebraMap K (SeparableClosure K) c)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K Kw (SeparableClosure Kw), iSep.commutes]
  have hloc_F : ∀ a : ringClassFieldOf K ℓ, loc ((ringClassFieldOf K ℓ).val a) = F_loc.val (ιF a) :=
    fun a ↦ (ringClassToLocal_val K w ℓ a).symm
  have hℓ_lt_Kw : valuation Kw (ℓ : Kw) < 1 := by
    have hres0 : residue 𝒪[Kw] (ℓ : 𝒪[Kw]) = 0 := by rw [map_natCast, CharP.cast_eq_zero]
    have hnu : ¬ IsUnit (ℓ : 𝒪[Kw]) :=
      (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hres0)
    have hlt := (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := valuation Kw)
      (x := (ℓ : 𝒪[Kw]))).mp hnu
    simpa using hlt
  have hℓ_lt_Ω : valuation Ω (ℓ : Ω) < 1 := by
    have h := (valuation_algebraMap_lt_one_iff (A := Kw) (B := Ω) (ℓ : Kw)).mpr hℓ_lt_Kw
    simpa only [map_natCast] using h
  have hM_eq_Kw : valuation Kw (M : Kw) = 1 := valuation_intCast_eq_one_of_not_dvd hℓM
  have hM_eq_Ω : valuation Ω (M : Ω) = 1 := by
    have hle : valuation Ω (M : Ω) ≤ 1 := valuation_intCast_le_one (valuation Ω) M
    have hnotlt : ¬ valuation Ω (M : Ω) < 1 := by
      intro hlt
      have h : valuation Ω (algebraMap Kw Ω (M : Kw)) < 1 := by simpa only [map_intCast] using hlt
      have hKw := (valuation_algebraMap_lt_one_iff (A := Kw) (B := Ω) (M : Kw)).mp h
      rw [hM_eq_Kw] at hKw
      exact lt_irrefl _ hKw
    exact le_antisymm hle (not_lt.mp hnotlt)
  let φ : SeparableClosure K →+* Ω := loc.toRingHom.comp γLift.toRingHom
  have hj_Ω : valuation Ω (φ j₁) ≤ 1 := by
    obtain ⟨p_int, hpM, hp0⟩ := hj₁_int
    refine (valuation Ω).le_one_of_root_monic (hpM.map (Int.castRingHom Ω)) (fun n _ ↦ ?_) ?_
    · rw [Polynomial.coeff_map]
      exact valuation_intCast_le_one (valuation Ω) (p_int.coeff n)
    · rw [Polynomial.eval_map]
      have h := congrArg φ hp0
      rw [map_zero, Polynomial.hom_eval₂] at h
      have hcomp : φ.comp (algebraMap ℤ (SeparableClosure K)) = Int.castRingHom Ω :=
        RingHom.ext_int _ _
      rwa [hcomp] at h
  have hmonic_Ω : ∀ (P_h : Fin (N + 1) → (AwayInt M)[X]) (a : SeparableClosure K),
      a ^ (N + 1) + ∑ r : Fin (N + 1),
        (P_h r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
          a ^ (r : ℕ) = 0 →
      valuation Ω (φ a) ≤ 1 := fun P_h a hrel ↦ by
    refine valuation_le_one_of_monic_awayInt_j hM hM_eq_Ω hj_Ω P_h ?_
    have h1 := congrArg φ hrel
    simp only [map_zero, map_add, map_pow, map_sum, map_mul] at h1
    have hφ_eq : ∀ r : Fin (N + 1),
        φ ((P_h r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁) =
          (P_h r).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) (φ j₁) := fun r ↦ by
      rw [Polynomial.hom_eval₂]
      congr 1
      ext c
      change loc (γLift (algebraMap ℚ (SeparableClosure K) c.val)) = algebraMap ℚ Ω c.val
      rw [eq_ratCast, map_ratCast, map_ratCast, eq_ratCast]
    simp_rw [hφ_eq] at h1
    exact h1
  have hgk_Ω : ∀ k : ℕ, valuation Ω (loc (γLift (g_sep k))) ≤ 1 :=
    fun k ↦ hmonic_Ω (P_k k) (g_sep k) (hg_rel k)
  have hx₀_Ω : valuation Ω (algebraMap Kw Ω (algebraMap K Kw x₀)) ≤ 1 := by
    have h := hmonic_Ω P_G (algebraMap K (SeparableClosure K) x₀) hx₀_rel
    change valuation Ω (loc (γLift (algebraMap K (SeparableClosure K) x₀))) ≤ 1 at h
    rwa [γLift.commutes x₀, hloc_K x₀] at h
  have hx₀ : valuation Kw (algebraMap K Kw x₀) ≤ 1 :=
    (valuation_algebraMap_le_one_iff (A := Kw) (B := Ω) (algebraMap K Kw x₀)).mp hx₀_Ω
  refine ⟨hx₀, ?_⟩
  have hval_F : letI := F_loc.val.toAlgebra
      ValuativeExtension F_loc Ω := F_loc.val.valuativeExtension
  let _ := F_loc.val.toAlgebra
  have _ := hval_F
  set z₁ : F_loc := ιF x₁
  set Δ : F_loc := (z₁ - algebraMap Kw F_loc (algebraMap K Kw x₀) ^ ℓ) *
    (z₁ ^ ℓ - algebraMap Kw F_loc (algebraMap K Kw x₀))
  have hz₁_Ω : valuation Ω (F_loc.val z₁) ≤ 1 :=
    (valuation_algebraMap_le_one_iff (A := F_loc) (B := Ω) z₁).mpr hx₁
  have hΔ_Ω_eq : F_loc.val Δ =
      -(ℓ : Ω) * ∑ k ∈ Finset.range (ℓ + 1), loc (γLift (g_sep k)) * (F_loc.val z₁) ^ k := by
    have h := congrArg loc hsep_rel_γ
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum,
      hloc_F, hloc_K] at h
    have hF_z₀ : F_loc.val (algebraMap Kw F_loc (algebraMap K Kw x₀)) =
        algebraMap Kw Ω (algebraMap K Kw x₀) := F_loc.val.commutes _
    have hΔ_val : F_loc.val Δ =
        (F_loc.val z₁ - algebraMap Kw Ω (algebraMap K Kw x₀) ^ ℓ) *
          (F_loc.val z₁ ^ ℓ - algebraMap Kw Ω (algebraMap K Kw x₀)) := by
      simp only [Δ, map_mul, map_sub, map_pow, hF_z₀]
    rw [hΔ_val, eq_neg_of_add_eq_zero_left h, neg_mul]
  have hsum_le : valuation Ω
      (∑ k ∈ Finset.range (ℓ + 1), loc (γLift (g_sep k)) * (F_loc.val z₁) ^ k) ≤ 1 := by
    refine Valuation.map_sum_le (valuation Ω) fun k _ ↦ ?_
    rw [map_mul, map_pow]
    calc valuation Ω (loc (γLift (g_sep k))) * valuation Ω (F_loc.val z₁) ^ k
        ≤ 1 * 1 ^ k := mul_le_mul' (hgk_Ω k) (pow_le_pow_left' hz₁_Ω k)
      _ = 1 := by simp
  have hΔ_lt_Ω : valuation Ω (F_loc.val Δ) < 1 := by
    rw [hΔ_Ω_eq, map_mul, Valuation.map_neg]
    calc valuation Ω (ℓ : Ω) *
          valuation Ω (∑ k ∈ Finset.range (ℓ + 1), loc (γLift (g_sep k)) * (F_loc.val z₁) ^ k)
        ≤ valuation Ω (ℓ : Ω) * 1 := mul_le_mul_of_nonneg_left hsum_le zero_le
      _ = valuation Ω (ℓ : Ω) := mul_one _
      _ < 1 := hℓ_lt_Ω
  exact (valuation_algebraMap_lt_one_iff (A := F_loc) (B := Ω) Δ).mp hΔ_lt_Ω

open scoped Classical in
set_option maxHeartbeats 1000000 in
private theorem heegnerValue_frob_cong_denom_base_one_aux
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} {bez : D.FrickeBezout fr}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : DenomBaseOne D fr bez K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {M : ℤ} (hM : M ≠ 0) {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M) G)
    {x₀ : K} (hx₀_eq : base.ιK x₀ = G base.τ₁)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (q : KolyvaginPlaceAway K W p B₁)
    (f f_s : ℕ) [NeZero f] [NeZero f_s]
    (hf1 : f = 1) (hfs_eq : f_s = kolyvaginPrime K W p B₁ q)
    (hNfs : ¬ N ∣ f_s)
    (hnd_s : base.H.cls hK f_s hNfs ≠ base.H.cls' hK f_s hNfs)
    (hℓM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (hsplit : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    (γ : AbelianGal K (ringClassFieldOf K f_s)) :
    let ℓ := kolyvaginPrime K W p B₁ q
    let Kw := q.1.w.adicCompletion K
    let F_loc := ringClassLocalField K q.1.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
    let x₁ := γ.val (heegnerValue hK ψ base.H f_s ((hG.baseChange ℚ).ratExpr Fact.out) hNfs 1)
    let x₀_L : ringClassFieldOf K f := algebraMap K (ringClassFieldOf K f) x₀
    ∃ (hx₁ : valuation F_loc (ringClassToLocal K q.1.w f_s x₁) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K q.1.w f hsplit x₀_L) ≤ 1),
      residue 𝒪[F_loc] ⟨ringClassToLocal K q.1.w f_s x₁,
          ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F_loc]
          (residue 𝒪[Kw] ⟨ringClassSplitToLocal K q.1.w f hsplit x₀_L,
            ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ ℓ := by
  subst hf1
  subst hfs_eq
  dsimp only
  set ℓ := kolyvaginPrime K W p B₁ q
  have hℓ : ℓ.Prime := kolyvaginPrime_prime q
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]
    exact q.1.w.isPrime
  obtain ⟨j₁, P_G, P_k, g_sep, hj₁_int, hsep_rel, hx₀_rel, hg_rel⟩ :=
    kronecker_sep_rel_denom_base_one hK base ψ hψ hM hG hx₀_eq hinert hNfs hnd_s hℓM
  set F₁_base := heegnerValue hK ψ base.H ℓ ((hG.baseChange ℚ).ratExpr Fact.out) hNfs 1
  set F₁_sep : SeparableClosure K := (ringClassFieldOf K ℓ).val F₁_base
  obtain ⟨γLift, hγLift⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
    (K₁ := ringClassFieldOf K ℓ) (E := SeparableClosure K) γ.val
  set x₁ := γ.val F₁_base
  have hγLift_F₁ : γLift F₁_sep = (ringClassFieldOf K ℓ).val x₁ := by
    have h1 := AlgEquiv.restrictNormal_commutes γLift (ringClassFieldOf K ℓ) F₁_base
    change (ringClassFieldOf K ℓ).val ((AlgEquiv.restrictNormalHom (ringClassFieldOf K ℓ) γLift) F₁_base) =
      γLift F₁_sep at h1
    rw [hγLift] at h1
    exact h1.symm
  have hsep_rel_γ :
      ((ringClassFieldOf K ℓ).val x₁ - (algebraMap K (SeparableClosure K) x₀) ^ ℓ) *
        ((ringClassFieldOf K ℓ).val x₁ ^ ℓ - algebraMap K (SeparableClosure K) x₀) +
      (ℓ : SeparableClosure K) * ∑ k ∈ Finset.range (ℓ + 1),
        γLift (g_sep k) * (ringClassFieldOf K ℓ).val x₁ ^ k = 0 := by
    have h := congrArg γLift hsep_rel
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum,
      hγLift_F₁, γLift.commutes x₀] at h
    exact h
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w ℓ
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  let ιF := ringClassToLocal K q.1.w ℓ
  let ιKw := ringClassSplitToLocal K q.1.w 1 hsplit
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] ℓ := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h
    exact h
  have hchar_F : CharP 𝓀[F_loc] ℓ :=
    (RingHom.charP_iff_charP (algebraMap 𝓀[Kw] 𝓀[F_loc]) ℓ).mp hchar_Kw
  have hx₁ : valuation F_loc (ιF x₁) ≤ 1 :=
    valuation_heegnerValue_le_one hM hG hK ψ base.H ℓ hNfs (Or.inr base.hdiscr) hnd_s 1 hℓM
      (ιF.toRingHom.comp γ.val.toRingHom)
  have hιKw_x₀ : ιKw (algebraMap K (ringClassFieldOf K 1) x₀) = algebraMap K Kw x₀ :=
    ιKw.commutes x₀
  set z₁ : F_loc := ιF x₁
  set z₀ : Kw := ιKw (algebraMap K (ringClassFieldOf K 1) x₀)
  set Δ : F_loc := (z₁ - algebraMap Kw F_loc z₀ ^ ℓ) * (z₁ ^ ℓ - algebraMap Kw F_loc z₀)
  obtain ⟨hx₀_raw, hΔ_lt_raw⟩ :=
    local_bounds_denom_base_one hM hℓM q.1.w γLift hj₁_int hx₀_rel hg_rel hsep_rel_γ hx₁
  have hx₀ : valuation Kw z₀ ≤ 1 := by rwa [hιKw_x₀]
  have hΔ_lt_F : valuation F_loc Δ < 1 := by dsimp only [Δ]; rwa [hιKw_x₀]
  refine ⟨hx₁, hx₀, ?_⟩
  let x₁O : 𝒪[F_loc] := ⟨z₁, ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩
  let x₀O_Kw : 𝒪[Kw] := ⟨z₀, ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩
  let x₀O_F : 𝒪[F_loc] := algebraMap 𝒪[Kw] 𝒪[F_loc] x₀O_Kw
  let ΔO : 𝒪[F_loc] := (x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F)
  have hΔO_val : (ΔO : F_loc) = Δ := by
    let inc : 𝒪[F_loc] →+* F_loc := algebraMap 𝒪[F_loc] F_loc
    change inc ((x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F)) = Δ
    rw [inc.map_mul, inc.map_sub, inc.map_sub, inc.map_pow, inc.map_pow]
    rfl
  have hΔO_res0 : residue 𝒪[F_loc] ΔO = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    change valuation F_loc (ΔO : F_loc) < 1
    rw [hΔO_val]
    exact hΔ_lt_F
  have hkron : (residue 𝒪[F_loc] x₁O - (algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw)) ^ ℓ) *
      ((residue 𝒪[F_loc] x₁O) ^ ℓ - algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw)) = 0 := by
    let res := residue 𝒪[F_loc]
    have h : res ((x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F)) = 0 := hΔO_res0
    rw [res.map_mul, res.map_sub, res.map_sub, res.map_pow, res.map_pow] at h
    have hx₀_res : res x₀O_F = algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) :=
      (ResidueField.algebraMap_residue x₀O_Kw).symm
    rwa [hx₀_res] at h
  obtain ⟨e, he_base⟩ :=
    exists_pow_mul_isIntegral_int_heegnerValue hM hG hK ψ base.H ℓ hNfs (Or.inr base.hdiscr) hnd_s 1
  have he_x₁ : IsIntegral ℤ ((M : ringClassFieldOf K ℓ) ^ e * x₁) := by
    have h := he_base.map γ.val.toRingHom.toIntAlgHom
    have heq : γ.val.toRingHom.toIntAlgHom ((M : ringClassFieldOf K ℓ) ^ e * F₁_base) =
        (M : ringClassFieldOf K ℓ) ^ e * x₁ := by
      change γ.val ((M : ringClassFieldOf K ℓ) ^ e * F₁_base) = _
      rw [map_mul, map_pow, map_intCast]
    exact heq ▸ h
  have hx₁_sq : (residue 𝒪[F_loc] x₁O) ^ (ℓ ^ 2) = residue 𝒪[F_loc] x₁O :=
    ringClassToLocal_residue_pow_sq_of_pow_mul_int hK 1 ℓ ℓ (one_mul ℓ).symm hℓ hℓ.not_dvd_one
      q.1.w (kolyvaginPlace_asIdeal_eq hK q) hℓM he_x₁ hx₁
  have hres_eq : residue 𝒪[F_loc] x₁O =
      algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) ^ ℓ := by
    rcases mul_eq_zero.mp hkron with h1 | h2
    · exact sub_eq_zero.mp h1
    · have hu : algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) = (residue 𝒪[F_loc] x₁O) ^ ℓ :=
        (sub_eq_zero.mp h2).symm
      rw [hu, ← pow_mul, ← sq, hx₁_sq]
  exact hres_eq

open scoped Classical in
/-- **Coordinatewise Frobenius congruence at `s = {q}` (`s.erase q = ∅`) for `DenomBaseOne`**. -/
theorem heegnerValue_frob_cong_denom_base_one
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} {bez : D.FrickeBezout fr}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : DenomBaseOne D fr bez K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {M : ℤ} (hM : M ≠ 0) {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M) G)
    {x₀ : K} (hx₀_eq : base.ιK x₀ = G base.τ₁)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hempty : ¬ (s.erase q).Nonempty)
    (hℓM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    let ℓ := kolyvaginPrime K W p B₁ q
    let f := kolyvaginConductor (s.erase q)
    let f_s := kolyvaginConductor s
    let hsplit := kolyvagin_localGalois_le_erase hK s q
    let Kw := q.1.w.adicCompletion K
    let F_loc := ringClassLocalField K q.1.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
    let x₁ := γ.val (heegnerValue hK ψ base.H f_s ((hG.baseChange ℚ).ratExpr Fact.out)
      (not_dvd_kolyvaginConductor hK base.H s) 1)
    let x₀_L : ringClassFieldOf K f := algebraMap K (ringClassFieldOf K f) x₀
    ∃ (hx₁ : valuation F_loc (ringClassToLocal K q.1.w f_s x₁) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K q.1.w f hsplit x₀_L) ≤ 1),
      residue 𝒪[F_loc] ⟨ringClassToLocal K q.1.w f_s x₁,
          ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F_loc]
          (residue 𝒪[Kw] ⟨ringClassSplitToLocal K q.1.w f hsplit x₀_L,
            ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ ℓ := by
  have herase : s.erase q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  have hs_eq : s = {q} := by rw [← Finset.insert_erase hq, herase]; rfl
  have hf1 : kolyvaginConductor (s.erase q) = 1 := by
    rw [herase]; simp [kolyvaginConductor, conductorOf]
  have hfs_eq : kolyvaginConductor s = kolyvaginPrime K W p B₁ q := by
    rw [hs_eq]; simp [kolyvaginConductor, conductorOf]
  have hnd_s := cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩
  exact heegnerValue_frob_cong_denom_base_one_aux hK base ψ hψ hM hG hx₀_eq q
    (kolyvaginConductor (s.erase q)) (kolyvaginConductor s) hf1 hfs_eq
    (not_dvd_kolyvaginConductor hK base.H s) hnd_s hℓM (kolyvagin_localGalois_le_erase hK s q) γ

end SingletonCoord

/-! ## Curve-level Frobenius congruence `(S3)` for `DenomBridge` with `FrickeBezout` -/

section CurveAssembly

/-- Package of `IsGamma0Fn N (AwayInt M)` witnesses for all eight functions appearing in a
`DenomBridge` + `FrickeBezout` pair. -/
structure AwayWitness {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
    (M : ℤ) : Prop where
  hM : M ≠ 0
  hd : IsGamma0Fn N (AwayInt M) D.d
  hA : IsGamma0Fn N (AwayInt M) D.A
  hC : IsGamma0Fn N (AwayInt M) D.C
  hdf : IsGamma0Fn N (AwayInt M) (D.d ∘ fricke N)
  hAf : IsGamma0Fn N (AwayInt M) (D.A ∘ fricke N)
  hCf : IsGamma0Fn N (AwayInt M) (D.C ∘ fricke N)
  hu : IsGamma0Fn N (AwayInt M) bez.u
  hv : IsGamma0Fn N (AwayInt M) bez.v

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (base : DenomBaseOne D fr bez K hK)
  (ψ : SeparableClosure K →+* ℂ)

private theorem smul_pointChart1 {f : ℕ} [NeZero f] [DecidableEq (ringClassFieldOf K f)]
    (hNf : ¬ N ∣ f) (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    (hd : D.dVal hK ψ base.H f hNf 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K f)) :
    ∃ hns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
        (γ.val (D.AVal hK ψ base.H f hNf 1) / γ.val (D.dVal hK ψ base.H f hNf 1) ^ 2)
        (γ.val (D.CVal hK ψ base.H f hNf 1) / γ.val (D.dVal hK ψ base.H f hNf 1) ^ 3),
      γ • D.pointChart1 hK ψ base.H f hNf hunit hnd 1 hd = .some _ _ hns := by
  have hns0 := Affine.equation_iff_nonsingular.mp
    (D.equation_div_heegner hK ψ base.H f hNf hunit hnd 1 hd)
  have hns1 := ((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
    (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _).mpr hns0
  have heq : γ • D.pointChart1 hK ψ base.H f hNf hunit hnd 1 hd =
      .some (γ.val (D.AVal hK ψ base.H f hNf 1 / D.dVal hK ψ base.H f hNf 1 ^ 2))
        (γ.val (D.CVal hK ψ base.H f hNf 1 / D.dVal hK ψ base.H f hNf 1 ^ 3)) hns1 := by
    rw [AbelianGal.smul_def, DenomBridge.pointChart1]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ hns0) = _
    rw [Affine.Point.map_some]
    rfl
  simp only [map_div₀, map_pow] at heq hns1
  exact ⟨hns1, heq⟩

private theorem smul_pointChart2Raw {f : ℕ} [NeZero f] [DecidableEq (ringClassFieldOf K f)]
    (hNf : ¬ N ∣ f) (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    (hdf : D.dfVal hK ψ base.H f hNf 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K f)) :
    ∃ hns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
        (γ.val (D.AfVal hK ψ base.H f hNf 1) / γ.val (D.dfVal hK ψ base.H f hNf 1) ^ 2)
        (γ.val (D.CfVal hK ψ base.H f hNf 1) / γ.val (D.dfVal hK ψ base.H f hNf 1) ^ 3),
      γ • D.pointChart2Raw hK ψ base.H f hNf hunit hnd 1 hdf = .some _ _ hns := by
  have hns0 := Affine.equation_iff_nonsingular.mp
    (D.equation_div_fricke_heegner hK ψ base.H f hNf hunit hnd 1 hdf)
  have hns1 := ((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
    (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _).mpr hns0
  have heq : γ • D.pointChart2Raw hK ψ base.H f hNf hunit hnd 1 hdf =
      .some (γ.val (D.AfVal hK ψ base.H f hNf 1 / D.dfVal hK ψ base.H f hNf 1 ^ 2))
        (γ.val (D.CfVal hK ψ base.H f hNf 1 / D.dfVal hK ψ base.H f hNf 1 ^ 3)) hns1 := by
    rw [AbelianGal.smul_def, DenomBridge.pointChart2Raw]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ hns0) = _
    rw [Affine.Point.map_some]
    rfl
  simp only [map_div₀, map_pow] at heq hns1
  exact ⟨hns1, heq⟩

omit [Fact (Nat.Prime N)] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem smul_chart2_point {f : ℕ} [NeZero f] [DecidableEq (ringClassFieldOf K f)]
    (bez : D.FrickeBezout fr)
    (γ : AbelianGal K (ringClassFieldOf K f))
    (Q : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point) :
    γ • (ε • (Q - ratPointAt W K (ringClassFieldOf K f) fr.T₀)) =
      ε • (γ • Q - ratPointAt W K (ringClassFieldOf K f) fr.T₀) := by
  rcases bez.hε with rfl | rfl
  · rw [one_zsmul, one_zsmul, AbelianGal.smul_def, map_sub, ← AbelianGal.smul_def,
      ← AbelianGal.smul_def, smul_ratPointAt]
  · rw [neg_one_zsmul, neg_one_zsmul, AbelianGal.smul_def, map_neg, map_sub,
      ← AbelianGal.smul_def, ← AbelianGal.smul_def, smul_ratPointAt]

open scoped Classical in
/-- Helper packaging `ringClassRedAt_eq_ringClassFrobRedAt_of_coords` for quotient coordinates
`(A/d², C/d³)`, keeping all `heegnerValue` terms opaque to avoid expensive `isDefEq` unfolding. -/
private theorem ringClassRedAt_eq_frob_of_div {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (f_s f : ℕ) [NeZero f_s] [NeZero f]
    (hsplit : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    {P : ((W⁄K)⁄(ringClassFieldOf K f_s)).toAffine.Point}
    {A₁ C₁ d₁ : ringClassFieldOf K f_s} {hns₁ : _}
    (hP : P = .some (A₁ / d₁ ^ 2) (C₁ / d₁ ^ 3) hns₁)
    {Q : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point}
    {A₀ C₀ d₀ : ringClassFieldOf K f} {hns₀ : _}
    (hQ : Q = .some (A₀ / d₀ ^ 2) (C₀ / d₀ ^ 3) hns₀)
    (n : ℕ) (hn : Nat.card 𝓀[place.v.adicCompletion ℚ] = n) :
    let Kw := place.w.adicCompletion K
    let F := ringClassLocalField K place.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
    ∀ (hx₁ : valuation F (ringClassToLocal K place.w f_s A₁ /
          ringClassToLocal K place.w f_s d₁ ^ 2) ≤ 1)
      (hy₁ : valuation F (ringClassToLocal K place.w f_s C₁ /
          ringClassToLocal K place.w f_s d₁ ^ 3) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit A₀ /
          ringClassSplitToLocal K place.w f hsplit d₀ ^ 2) ≤ 1)
      (hy₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit C₀ /
          ringClassSplitToLocal K place.w f hsplit d₀ ^ 3) ≤ 1),
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s A₁ /
            ringClassToLocal K place.w f_s d₁ ^ 2,
          ((valuation F).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit A₀ /
            ringClassSplitToLocal K place.w f hsplit d₀ ^ 2,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ n →
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s C₁ /
            ringClassToLocal K place.w f_s d₁ ^ 3,
          ((valuation F).mem_valuationSubring_iff _).mpr hy₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit C₀ /
            ringClassSplitToLocal K place.w f hsplit d₀ ^ 3,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀⟩) ^ n →
      ringClassRedAt W place hgood f_s P =
        ringClassFrobRedAt W place hgood f_s f hsplit Q := by
  intro Kw F hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  let ιF := ringClassToLocal K place.w f_s
  let ιKw := ringClassSplitToLocal K place.w f hsplit
  have hmap_x₁ : ιF (A₁ / d₁ ^ 2) = ιF A₁ / ιF d₁ ^ 2 := by rw [map_div₀, map_pow]
  have hmap_y₁ : ιF (C₁ / d₁ ^ 3) = ιF C₁ / ιF d₁ ^ 3 := by rw [map_div₀, map_pow]
  have hmap_x₀ : ιKw (A₀ / d₀ ^ 2) = ιKw A₀ / ιKw d₀ ^ 2 := by rw [map_div₀, map_pow]
  have hmap_y₀ : ιKw (C₀ / d₀ ^ 3) = ιKw C₀ / ιKw d₀ ^ 3 := by rw [map_div₀, map_pow]
  have hx₁' : valuation F (ιF (A₁ / d₁ ^ 2)) ≤ 1 := hmap_x₁.symm ▸ hx₁
  have hy₁' : valuation F (ιF (C₁ / d₁ ^ 3)) ≤ 1 := hmap_y₁.symm ▸ hy₁
  have hx₀' : valuation Kw (ιKw (A₀ / d₀ ^ 2)) ≤ 1 := hmap_x₀.symm ▸ hx₀
  have hy₀' : valuation Kw (ιKw (C₀ / d₀ ^ 3)) ≤ 1 := hmap_y₀.symm ▸ hy₀
  refine ringClassRedAt_eq_ringClassFrobRedAt_of_coords W place hgood f_s f hsplit hP hQ n hn
    hx₁' hy₁' hx₀' hy₀' ?_ ?_
  · have h1 : (⟨ιF (A₁ / d₁ ^ 2), ((valuation F).mem_valuationSubring_iff _).mpr hx₁'⟩ : 𝒪[F]) =
        ⟨ιF A₁ / ιF d₁ ^ 2, ((valuation F).mem_valuationSubring_iff _).mpr hx₁⟩ := Subtype.ext hmap_x₁
    have h0 : (⟨ιKw (A₀ / d₀ ^ 2), ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀'⟩ : 𝒪[Kw]) =
        ⟨ιKw A₀ / ιKw d₀ ^ 2, ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩ := Subtype.ext hmap_x₀
    exact (congrArg (residue 𝒪[F]) h1).trans (hx_eq.trans
      (congrArg (fun z : 𝒪[Kw] ↦ algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] z) ^ n) h0.symm))
  · have h1 : (⟨ιF (C₁ / d₁ ^ 3), ((valuation F).mem_valuationSubring_iff _).mpr hy₁'⟩ : 𝒪[F]) =
        ⟨ιF C₁ / ιF d₁ ^ 3, ((valuation F).mem_valuationSubring_iff _).mpr hy₁⟩ := Subtype.ext hmap_y₁
    have h0 : (⟨ιKw (C₀ / d₀ ^ 3), ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀'⟩ : 𝒪[Kw]) =
        ⟨ιKw C₀ / ιKw d₀ ^ 3, ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀⟩ := Subtype.ext hmap_y₀
    exact (congrArg (residue 𝒪[F]) h1).trans (hy_eq.trans
      (congrArg (fun z : 𝒪[Kw] ↦ algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] z) ^ n) h0.symm))

open scoped Classical in
private theorem frob_cong_denom_nonempty_chart1 {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (hd₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        ((abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val
          (heegnerValue hK ψ base.H (kolyvaginConductor (s.erase q))
            ((hW.hd.baseChange ℚ).ratExpr Fact.out)
            (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1))) = 1) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            bez.point hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q))
              (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hne) 1) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd := cls_ne_cls'_of_nonempty_denom hK base hB₁_small hne
  have hnd_s := cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩
  have hNf := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  let ιF := ringClassToLocal K q.1.w f_s
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hd hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hA hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hC hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hd₀_ne_loc, hd₁_ne_loc, hx₁, hx₀, hx_eq⟩ :=
    frob_cong_div_pow ℓ 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ :=
    frob_cong_div_pow ℓ 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  have hd_s_ne : D.dVal hK ψ base.H f_s hNfs 1 ≠ 0 := by
    intro h0; apply hd₁_ne_loc
    change ιF (γ.val (D.dVal hK ψ base.H f_s hNfs 1)) = 0
    rw [h0, map_zero, map_zero]
  have hd_f_ne : D.dVal hK ψ base.H f hNf 1 ≠ 0 := by
    intro h0; apply hd₀_ne_loc
    change ιKw (hγ_proj.val (D.dVal hK ψ base.H f hNf 1)) = 0
    rw [h0, map_zero, map_zero]
  rw [bez.point_eq_chart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s_ne,
      bez.point_eq_chart1 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd 1 hd_f_ne]
  obtain ⟨hns₁, hP⟩ := smul_pointChart1 bez hK base ψ hNfs (Or.inr base.hdiscr) hnd_s hd_s_ne γ
  obtain ⟨hns₀, hQ⟩ := smul_pointChart1 bez hK base ψ hNf (Or.inr base.hdiscr) hnd hd_f_ne hγ_proj
  simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP hQ
  exact ringClassRedAt_eq_frob_of_div W q.1 (hgood q.1.v q.2) f_s f hsplit
    hP hQ ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

open scoped Classical in
private theorem frob_cong_denom_nonempty_chart2 {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_T : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      RatPointGoodAt W (Rat.HeightOneSpectrum.primesEquiv v : ℕ) fr.T₀)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (hdf₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        ((abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val
          (heegnerValue hK ψ base.H (kolyvaginConductor (s.erase q))
            ((hW.hdf.baseChange ℚ).ratExpr Fact.out)
            (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1))) = 1) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            bez.point hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q))
              (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hne) 1) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd := cls_ne_cls'_of_nonempty_denom hK base hB₁_small hne
  have hnd_s := cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩
  have hNf := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  let ιF := ringClassToLocal K q.1.w f_s
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hdf₁, hdf₀, hdf_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hdf hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hAf₁, hAf₀, hAf_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hAf hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hCf₁, hCf₀, hCf_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hCf hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hdf₀_ne_loc, hdf₁_ne_loc, hx₁, hx₀, hx_eq⟩ :=
    frob_cong_div_pow ℓ 2 hAf₁ hAf₀ hAf_eq hdf₁ hdf₀ hdf_eq hdf₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ :=
    frob_cong_div_pow ℓ 3 hCf₁ hCf₀ hCf_eq hdf₁ hdf₀ hdf_eq hdf₀_u
  have hdf_s_ne : D.dfVal hK ψ base.H f_s hNfs 1 ≠ 0 := by
    intro h0; apply hdf₁_ne_loc
    change ιF (γ.val (D.dfVal hK ψ base.H f_s hNfs 1)) = 0
    rw [h0, map_zero, map_zero]
  have hdf_f_ne : D.dfVal hK ψ base.H f hNf 1 ≠ 0 := by
    intro h0; apply hdf₀_ne_loc
    change ιKw (hγ_proj.val (D.dfVal hK ψ base.H f hNf 1)) = 0
    rw [h0, map_zero, map_zero]
  rw [bez.point_eq_chart2 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hdf_s_ne,
      bez.point_eq_chart2 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd 1 hdf_f_ne,
      smul_chart2_point bez γ, smul_chart2_point bez hγ_proj,
      map_zsmul, map_sub, map_zsmul, map_sub]
  congr 1; congr 1
  · obtain ⟨hns₁, hP⟩ := smul_pointChart2Raw bez hK base ψ hNfs (Or.inr base.hdiscr) hnd_s hdf_s_ne γ
    obtain ⟨hns₀, hQ⟩ := smul_pointChart2Raw bez hK base ψ hNf (Or.inr base.hdiscr) hnd hdf_f_ne hγ_proj
    simp only [DenomBridge.AfVal, DenomBridge.CfVal, DenomBridge.dfVal] at hP hQ
    exact ringClassRedAt_eq_frob_of_div W q.1 (hgood q.1.v q.2) f_s f hsplit
      hP hQ ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq
  · exact ringClassRedAt_ratPointAt_eq_frob W q (hgood q.1.v q.2) f_s f hsplit fr.T₀
      (hB₁_T q.1.v q.2)

open scoped Classical in
/-- **Curve-level `(S3)` when `(s.erase q).Nonempty`** for any `DenomBridge` with `FrickeBezout`,
keeping `B₁` finite. -/
theorem frob_cong_denom_nonempty {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bez.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (bez.m.den : ℤ)))
    (hB₁_T : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      RatPointGoodAt W (Rat.HeightOneSpectrum.primesEquiv v : ℕ) fr.T₀)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            bez.point hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q))
              (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small hne) 1) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] ℓ := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h
    exact h
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd := cls_ne_cls'_of_nonempty_denom hK base hB₁_small hne
  have hNf := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  let hγ_proj := abelianGalProj hle γ
  obtain ⟨_, hd₀, _⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hd hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨_, hdf₀, _⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hdf hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨_, hu₀, _⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hu hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨_, hv₀, _⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hv hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  have hbez_f :
      heegnerValue hK ψ base.H f ((hW.hu.baseChange ℚ).ratExpr Fact.out) hNf 1 *
        heegnerValue hK ψ base.H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNf 1 +
      heegnerValue hK ψ base.H f ((hW.hv.baseChange ℚ).ratExpr Fact.out) hNf 1 *
        heegnerValue hK ψ base.H f ((hW.hdf.baseChange ℚ).ratExpr Fact.out) hNf 1 =
      (bez.m : ringClassFieldOf K f) := by
    apply RatExpr.psiRCF_injective ψ f
    have hτ := heegnerTau_spec hK ψ base.H f hNf 1
    simp only [map_add, map_mul, map_ratCast]
    rw [psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd 1 hτ,
        psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd 1 hτ,
        psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd 1 hτ,
        psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd 1 hτ]
    exact bez.bezout _
  have hbez_Kw :
      ιKw (hγ_proj.val (heegnerValue hK ψ base.H f ((hW.hu.baseChange ℚ).ratExpr Fact.out) hNf 1)) *
        ιKw (hγ_proj.val (heegnerValue hK ψ base.H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNf 1)) +
      ιKw (hγ_proj.val (heegnerValue hK ψ base.H f ((hW.hv.baseChange ℚ).ratExpr Fact.out) hNf 1)) *
        ιKw (hγ_proj.val (heegnerValue hK ψ base.H f ((hW.hdf.baseChange ℚ).ratExpr Fact.out) hNf 1)) =
      (bez.m : Kw) := by
    have h := congrArg (ιKw.toRingHom.comp hγ_proj.val.toRingHom) hbez_f
    simpa [map_add, map_mul, map_ratCast] using h
  have hm_unit : valuation Kw (bez.m : Kw) = 1 :=
    valuation_ratCast_eq_one_of_not_dvd (hB₁_m q.1.v q.2).1 (hB₁_m q.1.v q.2).2
  rcases valuation_eq_one_or_of_bezout hu₀ hd₀ hv₀ hdf₀ hbez_Kw hm_unit with hd₀_u | hdf₀_u
  · exact frob_cong_denom_nonempty_chart1 bez hK base ψ hW hB₁_small hB₁_M hgood s q hq hne γ hd₀_u
  · exact frob_cong_denom_nonempty_chart2 bez hK base ψ hW hB₁_small hB₁_M hB₁_T hgood s q hq hne γ hdf₀_u

private theorem yK_eq_chart1_some (hd₀_ne : base.d₀ ≠ 0) :
    ∃ hnsK : (W⁄K).toAffine.Nonsingular (base.A₀ / base.d₀ ^ 2) (base.C₀ / base.d₀ ^ 3),
      base.yK = .some (base.A₀ / base.d₀ ^ 2) (base.C₀ / base.d₀ ^ 3) hnsK := by
  have hd₁_C_ne : D.d base.τ₁ ≠ 0 := by
    rw [← base.hd₀]; exact (map_ne_zero base.ιK).mpr hd₀_ne
  have hnsK : (W⁄K).toAffine.Nonsingular (base.A₀ / base.d₀ ^ 2) (base.C₀ / base.d₀ ^ 3) := by
    have hnsC := D.nonsingular_div hd₁_C_ne
    rw [← base.hA₀, ← base.hC₀, ← base.hd₀] at hnsC
    have h1 : (W⁄ℂ).toAffine.Nonsingular (base.ιK (base.A₀ / base.d₀ ^ 2))
        (base.ιK (base.C₀ / base.d₀ ^ 3)) := by
      simpa only [map_div₀, map_pow] using hnsC
    rw [← map_baseChange_K W K base.ιK] at h1
    exact (Affine.map_nonsingular (W⁄K).toAffine base.ιK.injective _ _).mp h1
  refine ⟨hnsK, ?_⟩
  apply mapPointKToC_injective W K base.ιK
  obtain ⟨_, e1⟩ := mapPointKToC_some W K base.ιK hnsK
  obtain ⟨_, e2⟩ := D.param_eq_some base.τ₁ hd₁_C_ne
  rw [base.hyK_C, e1, e2, Affine.Point.some.injEq]
  simp only [map_div₀, map_pow, base.hA₀, base.hC₀, base.hd₀, and_self]

private theorem map_yK_eq_chart2_some (L : Type*) [Field L] [DecidableEq L] [Algebra K L]
    [Algebra ℚ L] [IsScalarTower ℚ K L] (hdf₀_ne : base.df₀ ≠ 0) :
    ∃ hnsKf : (W⁄K).toAffine.Nonsingular (base.Af₀ / base.df₀ ^ 2) (base.Cf₀ / base.df₀ ^ 3),
      mapPointKToBaseChange W K L base.yK =
        ε • (mapPointKToBaseChange W K L
          (.some (base.Af₀ / base.df₀ ^ 2) (base.Cf₀ / base.df₀ ^ 3) hnsKf) -
          ratPointAt W K L fr.T₀) := by
  have hdf₁_C_ne : D.d (fricke N base.τ₁) ≠ 0 := by
    rw [← base.hdf₀]; exact (map_ne_zero base.ιK).mpr hdf₀_ne
  have hnsKf : (W⁄K).toAffine.Nonsingular (base.Af₀ / base.df₀ ^ 2) (base.Cf₀ / base.df₀ ^ 3) := by
    have hnsC := D.nonsingular_div hdf₁_C_ne
    rw [← base.hAf₀, ← base.hCf₀, ← base.hdf₀] at hnsC
    have h1 : (W⁄ℂ).toAffine.Nonsingular (base.ιK (base.Af₀ / base.df₀ ^ 2))
        (base.ιK (base.Cf₀ / base.df₀ ^ 3)) := by
      simpa only [map_div₀, map_pow] using hnsC
    rw [← map_baseChange_K W K base.ιK] at h1
    exact (Affine.map_nonsingular (W⁄K).toAffine base.ιK.injective _ _).mp h1
  let Q₀K : (W⁄K).toAffine.Point := .some (base.Af₀ / base.df₀ ^ 2) (base.Cf₀ / base.df₀ ^ 3) hnsKf
  have hyK_eq : base.yK = ε • (Q₀K - mapPointQToK W K fr.T₀) := by
    apply mapPointKToC_injective W K base.ιK
    obtain ⟨_, e1⟩ := mapPointKToC_some W K base.ιK hnsKf
    obtain ⟨_, e2⟩ := D.param_eq_some (fricke N base.τ₁) hdf₁_C_ne
    rw [base.hyK_C, map_zsmul, map_sub, mapPointKToC_mapPointQToK]
    have hQ₀C : mapPointKToC W K base.ιK Q₀K = D.base.param (fricke N base.τ₁) := by
      dsimp only [Q₀K]
      rw [e1, e2, Affine.Point.some.injEq]
      simp only [map_div₀, map_pow, base.hAf₀, base.hCf₀, base.hdf₀, and_self]
    rw [hQ₀C, fr.param_fricke base.τ₁, add_sub_cancel_right]
    rcases bez.hε with rfl | rfl
    · rw [one_zsmul, one_zsmul]
    · rw [neg_one_zsmul, neg_one_zsmul, neg_neg]
  refine ⟨hnsKf, ?_⟩
  rw [hyK_eq, ← mapPointKToBaseChange_mapPointQToK W K L fr.T₀]
  let φ : (W⁄K).toAffine.Point →+ ((W⁄K)⁄L).toAffine.Point :=
    { toFun := Affine.Point.mapAlong (algebraMap K L) (algebraMap K L).injective
      map_zero' := Affine.Point.mapAlong_zero _ _
      map_add' := Affine.Point.mapAlong_add _ _ }
  change φ (ε • (Q₀K - mapPointQToK W K fr.T₀)) = ε • (φ Q₀K - φ (mapPointQToK W K fr.T₀))
  rw [map_zsmul, map_sub]

open scoped Classical in
private theorem frob_cong_denom_singleton_chart1
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hempty : ¬ (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (hd₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        (algebraMap K (ringClassFieldOf K (kolyvaginConductor (s.erase q))) base.d₀)) = 1) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
              base.yK) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd_s := cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  let ιF := ringClassToLocal K q.1.w f_s
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hd base.hd₀ hB₁_small s q hq hempty hℓM γ
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hA base.hA₀ hB₁_small s q hq hempty hℓM γ
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hC base.hC₀ hB₁_small s q hq hempty hℓM γ
  obtain ⟨hd₀_ne_loc, hd₁_ne_loc, hx₁, hx₀, hx_eq⟩ :=
    frob_cong_div_pow ℓ 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ :=
    frob_cong_div_pow ℓ 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  have hd_s_ne : D.dVal hK ψ base.H f_s hNfs 1 ≠ 0 := by
    intro h0; apply hd₁_ne_loc
    change ιF (γ.val (D.dVal hK ψ base.H f_s hNfs 1)) = 0
    rw [h0, map_zero, map_zero]
  have hd₀_K_ne : base.d₀ ≠ 0 := by
    intro h0; apply hd₀_ne_loc; rw [h0, map_zero, map_zero]
  obtain ⟨hnsK, hyK_eq⟩ := yK_eq_chart1_some bez hK base hd₀_K_ne
  have hQ_ns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
      (algebraMap K (ringClassFieldOf K f) (base.A₀ / base.d₀ ^ 2))
      (algebraMap K (ringClassFieldOf K f) (base.C₀ / base.d₀ ^ 3)) :=
    (Affine.map_nonsingular (W⁄K).toAffine (algebraMap K (ringClassFieldOf K f)).injective
      _ _).mpr hnsK
  have hQ : hγ_proj • mapPointKToBaseChange W K (ringClassFieldOf K f) base.yK =
      .some (algebraMap K (ringClassFieldOf K f) (base.A₀ / base.d₀ ^ 2))
        (algebraMap K (ringClassFieldOf K f) (base.C₀ / base.d₀ ^ 3)) hQ_ns := by
    rw [AbelianGal.smul_def, mapPointKToBaseChange, hyK_eq, Affine.Point.mapAlong_some]
    change Affine.Point.map (W' := (W⁄K).toAffine) hγ_proj.val.toAlgHom (.some _ _ hQ_ns) = _
    rw [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hγ_proj.val.commutes _, hγ_proj.val.commutes _⟩
  rw [bez.point_eq_chart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s_ne]
  obtain ⟨hns₁, hP⟩ := smul_pointChart1 bez hK base ψ hNfs (Or.inr base.hdiscr) hnd_s hd_s_ne γ
  simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP
  simp only [map_div₀, map_pow] at hQ
  exact ringClassRedAt_eq_frob_of_div W q.1 (hgood q.1.v q.2) f_s f hsplit
    hP hQ ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

open scoped Classical in
private theorem frob_cong_denom_singleton_chart2
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_T : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      RatPointGoodAt W (Rat.HeightOneSpectrum.primesEquiv v : ℕ) fr.T₀)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hempty : ¬ (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (hdf₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        (algebraMap K (ringClassFieldOf K (kolyvaginConductor (s.erase q))) base.df₀)) = 1) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
              base.yK) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd_s := cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  let ιF := ringClassToLocal K q.1.w f_s
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hdf₁, hdf₀, hdf_eq⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hdf base.hdf₀ hB₁_small s q hq hempty hℓM γ
  obtain ⟨hAf₁, hAf₀, hAf_eq⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hAf base.hAf₀ hB₁_small s q hq hempty hℓM γ
  obtain ⟨hCf₁, hCf₀, hCf_eq⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hCf base.hCf₀ hB₁_small s q hq hempty hℓM γ
  obtain ⟨hdf₀_ne_loc, hdf₁_ne_loc, hx₁, hx₀, hx_eq⟩ :=
    frob_cong_div_pow ℓ 2 hAf₁ hAf₀ hAf_eq hdf₁ hdf₀ hdf_eq hdf₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ :=
    frob_cong_div_pow ℓ 3 hCf₁ hCf₀ hCf_eq hdf₁ hdf₀ hdf_eq hdf₀_u
  have hdf_s_ne : D.dfVal hK ψ base.H f_s hNfs 1 ≠ 0 := by
    intro h0; apply hdf₁_ne_loc
    change ιF (γ.val (D.dfVal hK ψ base.H f_s hNfs 1)) = 0
    rw [h0, map_zero, map_zero]
  have hdf₀_K_ne : base.df₀ ≠ 0 := by
    intro h0; apply hdf₀_ne_loc; rw [h0, map_zero, map_zero]
  obtain ⟨hnsKf, hmap_yK⟩ := map_yK_eq_chart2_some bez hK base (ringClassFieldOf K f) hdf₀_K_ne
  rw [bez.point_eq_chart2 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hdf_s_ne,
      hmap_yK, smul_chart2_point bez γ, smul_chart2_point bez hγ_proj,
      map_zsmul, map_sub, map_zsmul, map_sub]
  congr 1; congr 1
  · obtain ⟨hns₁, hP⟩ := smul_pointChart2Raw bez hK base ψ hNfs (Or.inr base.hdiscr) hnd_s hdf_s_ne γ
    have hQ_ns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
        (algebraMap K (ringClassFieldOf K f) (base.Af₀ / base.df₀ ^ 2))
        (algebraMap K (ringClassFieldOf K f) (base.Cf₀ / base.df₀ ^ 3)) :=
      (Affine.map_nonsingular (W⁄K).toAffine (algebraMap K (ringClassFieldOf K f)).injective
        _ _).mpr hnsKf
    have hQ : hγ_proj • mapPointKToBaseChange W K (ringClassFieldOf K f)
        (.some (base.Af₀ / base.df₀ ^ 2) (base.Cf₀ / base.df₀ ^ 3) hnsKf) =
        .some (algebraMap K (ringClassFieldOf K f) (base.Af₀ / base.df₀ ^ 2))
          (algebraMap K (ringClassFieldOf K f) (base.Cf₀ / base.df₀ ^ 3)) hQ_ns := by
      rw [AbelianGal.smul_def, mapPointKToBaseChange, Affine.Point.mapAlong_some]
      change Affine.Point.map (W' := (W⁄K).toAffine) hγ_proj.val.toAlgHom (.some _ _ hQ_ns) = _
      rw [Affine.Point.map_some, Affine.Point.some.injEq]
      exact ⟨hγ_proj.val.commutes _, hγ_proj.val.commutes _⟩
    simp only [DenomBridge.AfVal, DenomBridge.CfVal, DenomBridge.dfVal] at hP
    simp only [map_div₀, map_pow] at hQ
    exact ringClassRedAt_eq_frob_of_div W q.1 (hgood q.1.v q.2) f_s f hsplit
      hP hQ ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq
  · exact ringClassRedAt_ratPointAt_eq_frob W q (hgood q.1.v q.2) f_s f hsplit fr.T₀
      (hB₁_T q.1.v q.2)

open scoped Classical in
/-- **Curve-level `(S3)` when `s = {q}` (`s.erase q = ∅`)** for any `DenomBridge` with
`FrickeBezout`, keeping `B₁` finite. -/
theorem frob_cong_denom_singleton (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bez.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (bez.m.den : ℤ)))
    (hB₁_T : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      RatPointGoodAt W (Rat.HeightOneSpectrum.primesEquiv v : ℕ) fr.T₀)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hempty : ¬ (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • bez.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty_denom hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
              base.yK) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] ℓ := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h
    exact h
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  obtain ⟨_, hd₀, _⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hd base.hd₀ hB₁_small s q hq hempty hℓM γ
  obtain ⟨_, hdf₀, _⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hdf base.hdf₀ hB₁_small s q hq hempty hℓM γ
  obtain ⟨_, hu₀, _⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hu base.hu₀ hB₁_small s q hq hempty hℓM γ
  obtain ⟨_, hv₀, _⟩ := heegnerValue_frob_cong_denom_base_one hK base ψ hψ hW.hM hW.hv base.hv₀ hB₁_small s q hq hempty hℓM γ
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  have hbez_K : base.u₀ * base.d₀ + base.v₀ * base.df₀ = (bez.m : K) := by
    apply base.ιK.injective
    simp only [map_add, map_mul, map_ratCast, base.hu₀, base.hd₀, base.hv₀, base.hdf₀]
    exact bez.bezout base.τ₁
  have hbez_Kw :
      ιKw (algebraMap K (ringClassFieldOf K f) base.u₀) *
        ιKw (algebraMap K (ringClassFieldOf K f) base.d₀) +
      ιKw (algebraMap K (ringClassFieldOf K f) base.v₀) *
        ιKw (algebraMap K (ringClassFieldOf K f) base.df₀) =
      (bez.m : Kw) := by
    have h := congrArg (ιKw.toRingHom.comp (algebraMap K (ringClassFieldOf K f))) hbez_K
    simpa [map_add, map_mul, map_ratCast] using h
  have hm_unit : valuation Kw (bez.m : Kw) = 1 :=
    valuation_ratCast_eq_one_of_not_dvd (hB₁_m q.1.v q.2).1 (hB₁_m q.1.v q.2).2
  rcases valuation_eq_one_or_of_bezout hu₀ hd₀ hv₀ hdf₀ hbez_Kw hm_unit with hd₀_u | hdf₀_u
  · exact frob_cong_denom_singleton_chart1 bez hK base ψ hψ hW hB₁_small hB₁_M hgood s q hq hempty γ hd₀_u
  · exact frob_cong_denom_singleton_chart2 bez hK base ψ hψ hW hB₁_small hB₁_M hB₁_T hgood s q hq hempty γ hdf₀_u

end CurveAssembly

end TauTrack.HeegnerDenom
