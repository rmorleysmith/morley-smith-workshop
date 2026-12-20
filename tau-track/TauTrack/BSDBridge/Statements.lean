module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Meromorphic.RCLike
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import Mathlib.Analysis.Complex.HalfPlane
import all Mathlib.Basic.Real.Basic

/-!
# Faithful restatement of the BSD statements from `google-deepmind/formal-conjectures`

This module restates, verbatim up to enclosing namespace, the definitions used to formulate the
weak and strong Birch–Swinnerton-Dyer conjectures in `google-deepmind/formal-conjectures`
(Apache-2.0 licence), read on 14 Dec 2026 at commit `1888ddd409b7063999cf825847611f92f786f481`:

* `FormalConjectures/Wikipedia/HasseWeil.lean`: `HasMeromorphicContinuation`,
  `HasAnalyticContinuation`, `HasAnalyticContinuation.hasMeromorphicContinuation`,
  `HasMeromorphicContinuation.unique`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/MinimalDiscriminant.lean`:
  `minimalDiscriminantExponent`, `minimalDiscriminant`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/GlobalPeriod.lean`:
  `realPeriodIntegrand`, `realPeriod`, `complexPeriodIntegrand`, `complexPeriod`, `period`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Regulator.lean`:
  `canonicalHeight`, `neronTatePairing`, `neronTateMatrix`, `regulator`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Tamagawa.lean`:
  `nonsingularReduction`, `tamagawaNumber`, `tamagawaProduct`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/TateShafarevich.lean`:
  `galoisRepresentation`, `tateShafarevich`.
* `FormalConjectures/Millennium/BSD.lean`: `WeakBSD`, `bsdQuotient`, `StrongBSD`,
  `weakBSD_iff_tendsto`, `WeakBSD.tendsto`, `StrongBSD.weakBSD`.

## Dependencies already in Mathlib or Tau Ceti

* `WeierstrassCurve.LFunction`, `WeierstrassCurve.LSeries`, `WeierstrassCurve.Affine.Point.naiveHeight`,
  `ContinuousCohomology.tateShafarevich`, `NumberField.discr`, `Meromorphic`, `meromorphicOrderAt`,
  and `meromorphicTrailingCoeffAt` are already present in our pinned Mathlib and are used directly.
  In particular, `FormalConjecturesForMathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean`
  is a verbatim backport of Mathlib's `Mathlib.RepresentationTheory.Homological.ContCohomology.Sha`.
* In upstream `FormalConjectures/Millennium/BSD.lean`, `bsdQuotient` and `StrongBSD` require the
  instance `Module.Finite ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)`, which upstream supplies via
  `attribute [local instance] EllipticCurveRank.mordell_weil` (an unproved `sorry` theorem of type
  `Module.Finite ℤ E.Point`). Here, `TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated`
  proves the identical instance `WeierstrassCurve.Affine.moduleFinite_point_of_numberField`, so
  `bsdQuotient` and `StrongBSD` retain their exact upstream signatures with no `sorry`.

All definitions live under `TauTrack.BSDBridge.FormalConjectures` to avoid name collisions with
Tau Ceti's `WeierstrassCurve.realPeriod`, `WeierstrassCurve.tamagawaProduct`,
`WeierstrassCurve.Affine.Point.canonicalHeight`, `WeierstrassCurve.Affine.regulator`, and
`WeierstrassCurve.bsdQuotient`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.BSDBridge.FormalConjectures

open IsDedekindDomain NumberField MeasureTheory
open scoped NumberField Topology

/-! ### `FormalConjectures/Wikipedia/HasseWeil.lean` -/

section HasseWeil

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K}

/-- Verbatim restatement of `HasseWeil.HasMeromorphicContinuation`. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Verbatim restatement of `HasseWeil.HasAnalyticContinuation`. -/
def HasAnalyticContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Verbatim restatement of `HasseWeil.HasAnalyticContinuation.hasMeromorphicContinuation`. -/
theorem HasAnalyticContinuation.hasMeromorphicContinuation {L : ℂ → ℂ}
    (hL : HasAnalyticContinuation E L) : HasMeromorphicContinuation E L :=
  ⟨fun z ↦ (hL.1 z).meromorphicAt, hL.2⟩

/-- Verbatim restatement of `HasseWeil.HasMeromorphicContinuation.unique`. -/
theorem HasMeromorphicContinuation.unique {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') (x : ℂ) :
    L =ᶠ[𝓝[≠] x] L' := by
  have h2 : meromorphicOrderAt (L - L') 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (by norm_num)) fun s hs ↦ sub_eq_zero.2 ((hL.2 s hs).trans (hL'.2 s hs).symm)
  have key : meromorphicOrderAt (L - L') x = ⊤ := not_not.1 fun hx ↦
    (hL.1.sub hL'.1).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨x, hx⟩ 2 h2
  exact (meromorphicOrderAt_eq_top_iff.1 key).mono fun s hs ↦ sub_eq_zero.1 hs

end HasseWeil

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/MinimalDiscriminant.lean` -/

section MinimalDiscriminant

variable {K : Type*} [Field K] [NumberField K]

/-- Verbatim restatement of `WeierstrassCurve.minimalDiscriminantExponent`. -/
def minimalDiscriminantExponent (W : WeierstrassCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
    (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat

/-- Verbatim restatement of `WeierstrassCurve.minimalDiscriminant`. -/
def minimalDiscriminant (W : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ minimalDiscriminantExponent W v

end MinimalDiscriminant

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/GlobalPeriod.lean` -/

section GlobalPeriod

/-- Verbatim restatement of `WeierstrassCurve.realPeriodIntegrand`. -/
def realPeriodIntegrand (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
  (√(W.Ψ₂Sq.eval x))⁻¹

/-- Verbatim restatement of `WeierstrassCurve.realPeriod`. -/
def realPeriod (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x, realPeriodIntegrand W x

/-- Verbatim restatement of `WeierstrassCurve.complexPeriodIntegrand`. -/
def complexPeriodIntegrand (W : WeierstrassCurve ℂ) (x : ℂ) : ℝ :=
  ‖W.Ψ₂Sq.eval x‖⁻¹

/-- Verbatim restatement of `WeierstrassCurve.complexPeriod`. -/
def complexPeriod (W : WeierstrassCurve ℂ) : ℝ :=
  4 * ∫ x : ℂ, complexPeriodIntegrand W x

open scoped Classical in
/-- Verbatim restatement of `WeierstrassCurve.period`. -/
def period {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) : ℝ :=
  (|(Algebra.norm ℚ E.Δ : ℝ)| / (minimalDiscriminant E).absNorm) ^ (1 / 12 : ℝ) *
    ∏ v : NumberField.InfinitePlace K,
      if hv : v.IsReal then realPeriod (E.map <| NumberField.InfinitePlace.embedding_of_isReal hv)
        else complexPeriod (E.map v.embedding)

end GlobalPeriod

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Regulator.lean` -/

section Regulator

variable {K : Type*} [DecidableEq K] [Field K] [Height.AdmissibleAbsValues K]
  {W : WeierstrassCurve.Affine K}

/-- Verbatim restatement of `WeierstrassCurve.Affine.Point.canonicalHeight`. -/
def canonicalHeight (P : W.Point) : ℝ :=
  Filter.atTop.limUnder fun n : ℕ ↦ (2 ^ n • P).naiveHeight / 4 ^ n

/-- Verbatim restatement of `WeierstrassCurve.Affine.Point.neronTatePairing`. -/
def neronTatePairing (P Q : W.Point) : ℝ :=
  (canonicalHeight (P + Q) - canonicalHeight P - canonicalHeight Q) / 2

/-- Verbatim restatement of `WeierstrassCurve.Affine.Point.neronTateMatrix`. -/
def neronTateMatrix {ι : Type*} (P : ι → W.Point) : Matrix ι ι ℝ :=
  @Matrix.gram _ _ ℝ ⟨neronTatePairing⟩ P

/-- Verbatim restatement of `WeierstrassCurve.Affine.Point.regulator`. -/
def regulator (W : WeierstrassCurve.Affine K)
    [Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)] : ℝ :=
  |(neronTateMatrix
    (Quotient.out ∘ Module.finBasis ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point))).det|

end Regulator

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Tamagawa.lean` -/

section Tamagawa

/-- Verbatim restatement of `WeierstrassCurve.Projective.nonsingularReduction`. -/
def nonsingularReduction {R : Type*} [CommRing R] [IsLocalRing R] (K : Type*) [CommRing K]
    [Algebra R K] (W : WeierstrassCurve.Projective R) : Set (W.baseChange K).Point :=
  {P : (W.baseChange K).Point | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
    (W.map <| IsLocalRing.residue R).Nonsingular (IsLocalRing.residue R <| q ·)}

/-- Verbatim restatement of `WeierstrassCurve.Projective.tamagawaNumber`. -/
def tamagawaNumber {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve.Projective R) : ℕ :=
  Nat.card <| Set.range fun P : (W.baseChange K).Point ↦ (P + ·) '' nonsingularReduction K W

/-- Verbatim restatement of `WeierstrassCurve.Projective.tamagawaProduct`. -/
def tamagawaProduct {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve.Projective K) :
    ℕ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), tamagawaNumber (v.adicCompletion K)
    (((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).integralModel
      (v.adicCompletionIntegers K)).toProjective

end Tamagawa

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/TateShafarevich.lean` -/

section TateShafarevich

universe u

private lemma absoluteGaloisGroup_one_toAlgHom {K : Type*} [Field K] :
    (1 : Field.absoluteGaloisGroup K).toAlgHom = AlgHom.id K (AlgebraicClosure K) := rfl

private lemma absoluteGaloisGroup_mul_toAlgHom {K : Type*} [Field K]
    (σ τ : Field.absoluteGaloisGroup K) :
    (σ * τ).toAlgHom = σ.toAlgHom.comp τ.toAlgHom := rfl

private lemma point_map_id' {R S F : Type*} [CommRing R] [CommRing S]
    [Field F] {W' : WeierstrassCurve.Affine R} [DecidableEq F] [Algebra R S] [Algebra R F]
    [Algebra S F] [IsScalarTower R S F] (P : (W'.baseChange F).Point) :
    WeierstrassCurve.Affine.Point.map (AlgHom.id S F) P = P := by
  cases P <;> rfl

private lemma continuousLinearMap_mk_apply {R S M M₂ : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} [TopologicalSpace M] [AddCommMonoid M] [TopologicalSpace M₂]
    [AddCommMonoid M₂] [Module R M] [Module S M₂] (toLinearMap : M →ₛₗ[σ] M₂)
    (cont : Continuous toLinearMap.toFun) (m : M) :
    ContinuousLinearMap.mk toLinearMap cont m = toLinearMap m := rfl

variable {K : Type u} [Field K] (W : WeierstrassCurve.Affine K)

/-- The geometric non-singular points with the discrete topology (local, matching upstream). -/
local instance instTopologicalSpaceGeometricPoint :
    TopologicalSpace (W.baseChange (AlgebraicClosure K)).Point := ⊥

local instance instDiscreteTopologyGeometricPoint :
    DiscreteTopology (W.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩

open scoped Classical in
/-- Verbatim restatement of `WeierstrassCurve.Affine.galoisRepresentation`. -/
def galoisRepresentation : TopRep.{u} ℤ (Field.absoluteGaloisGroup K) := .of <|
  .ofMonoidHom {
    toFun σ := { __ := (WeierstrassCurve.Affine.Point.map (W' := W) σ.toAlgHom).toIntLinearMap }
    map_one' := by
      ext P
      simp [absoluteGaloisGroup_one_toAlgHom, point_map_id']
    map_mul' σ τ := by
      ext P
      simp [continuousLinearMap_mk_apply, absoluteGaloisGroup_mul_toAlgHom,
        WeierstrassCurve.Affine.Point.map_map] }

/-- Verbatim restatement of `WeierstrassCurve.Affine.tateShafarevich`. -/
def tateShafarevich [NumberField K] :
    AddSubgroup (continuousCohomology.{0, u, u} 1 (galoisRepresentation W)) :=
  ContinuousCohomology.tateShafarevich.{u, u, u}
      (fun v : InfinitePlace K ↦ v.Completion) (galoisRepresentation W) 1 ⊓
    ContinuousCohomology.tateShafarevich.{u, u, u}
      (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K) (galoisRepresentation W) 1

end TateShafarevich

/-! ### `FormalConjectures/Millennium/BSD.lean` -/

section BSD

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K)

/-- Verbatim restatement of `WeierstrassCurve.Affine.NumberField.WeakBSD`. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- Verbatim restatement of `WeierstrassCurve.Affine.NumberField.bsdQuotient`.
The finite-generation instance for `E.Point ⧸ Submodule.torsion ℤ E.Point` comes from Tau Ceti's
proved Mordell–Weil theorem `WeierstrassCurve.Affine.moduleFinite_point_of_numberField`. -/
def bsdQuotient [E.IsElliptic] : ℝ :=
  period E * regulator E * Nat.card (tateShafarevich E) * tamagawaProduct E.toProjective /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

/-- Verbatim restatement of `WeierstrassCurve.Affine.NumberField.StrongBSD`. -/
def StrongBSD [E.IsElliptic] : Prop := ∃ L : ℂ → ℂ,
  HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
    Finite (tateShafarevich E) ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

open Filter

/-- Verbatim restatement of `WeierstrassCurve.Affine.NumberField.weakBSD_iff_tendsto`. -/
theorem weakBSD_iff_tendsto {L : ℂ → ℂ} (hL : HasMeromorphicContinuation E L) :
    WeakBSD E ↔ ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun s ↦ L s / (s - 1) ^ Module.finrank ℤ E.Point) (𝓝[≠] 1) (𝓝 c) := by
  have hg : MeromorphicAt (fun s : ℂ ↦ (s - 1) ^ Module.finrank ℤ E.Point) 1 := by fun_prop
  rw [tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero ((hL.1 1).fun_div hg),
    fun_meromorphicOrderAt_div (hL.1 1) hg, fun_meromorphicOrderAt_pow_id_sub_const,
    LinearOrderedAddCommGroupWithTop.sub_eq_zero (by simp)]
  constructor
  · rintro ⟨F, hF, hord⟩
    exact (meromorphicOrderAt_congr (hL.unique hF 1)).trans hord
  · exact fun hord ↦ ⟨L, hL, hord⟩

/-- Verbatim restatement of `WeierstrassCurve.Affine.NumberField.WeakBSD.tendsto`. -/
theorem WeakBSD.tendsto (h : WeakBSD E) {L : ℂ → ℂ} (hL : HasMeromorphicContinuation E L) :
    Tendsto (fun s ↦ L s / (s - 1) ^ Module.finrank ℤ E.Point) (𝓝[≠] 1)
      (𝓝 (meromorphicTrailingCoeffAt L 1)) := by
  obtain ⟨F, hF, hord⟩ := h
  have horder := (meromorphicOrderAt_congr (hL.unique hF 1)).trans hord
  simpa [horder, smul_eq_mul, div_eq_inv_mul] using!
    (hL.1 1).tendsto_nhds_meromorphicTrailingCoeffAt

/-- Verbatim restatement of `WeierstrassCurve.Affine.NumberField.StrongBSD.weakBSD`. -/
theorem StrongBSD.weakBSD [E.IsElliptic] (h : StrongBSD E) : WeakBSD E :=
  ⟨h.choose, h.choose_spec.left, h.choose_spec.right.left⟩

end BSD

end TauTrack.BSDBridge.FormalConjectures
