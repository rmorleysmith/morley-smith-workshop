/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.FrobCongDenom
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Monoidal.DayConvolution
import all Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import all TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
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
import all TauTrack.HeegnerBridge.BaseOne.HeckeOrbitOne
import all TauTrack.HeegnerBridge.Bridge
import all TauTrack.HeegnerBridge.CMValues
import all TauTrack.HeegnerBridge.Congruence.AwayInt
import all TauTrack.HeegnerBridge.Congruence.HeckeKronecker
import all TauTrack.HeegnerBridge.Heegner
import all TauTrack.HeegnerBridge.Instances.GenusOneFricke
import all TauTrack.HeegnerBridge.Points
import all TauTrack.HeegnerBridge.SystemConj
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.HeegnerDenom.Bridge
import all TauTrack.HeegnerDenom.FrobCongDenom
import all TauTrack.Hub.ConductorTower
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
import TauCeti.Analysis.Normed.Unbundled.RootBound
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RingTheory.AdjoinRoot.Idempotent
import TauCeti.RingTheory.Polynomial.FactorDegrees
import TauCeti.RingTheory.Polynomial.RootEnumeration
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.PowerSeries.GaussNorm
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.Heegner.Level11HeegnerSystem

/-!
# Class-number-one base data and conductor-1 Frobenius congruence for Hecke charts

Provides the `FrickeBezout`-free analogue of `DenomBaseOne` and `heegnerValue_frob_cong_denom_base_one`:

* `HeckeBaseOne D fr K hK`: class-number-one base data at conductor `1` for a `DenomBridge N W`
  with `FrickeRelation ε` and nonvanishing base denominator `d₀ ≠ 0` (`ιK d₀ = D.d τ₁`). Notice
  that `HeckeBaseOne` is independent of the separating Hecke prime `ℓ`, so a single base datum can
  be paired with multiple `HeckeBezout ℓ` certificates.
* `HeckeBaseOne.ofDVal` and `HeckeBaseOne.ofPolyJ`: constructors automatically extracting
  `(A₀, C₀)` from `yK` (and `d₀ = P(j(τ₁))` when `D.d = P(j)`).
* Zero-duplication extraction of the conductor-1 `HeckeOrbitOne` results (`cls_ne_cls'_of_nonempty_hecke`,
  `j_tau1_eq_jPic_one_hecke`, `natCard_pic_of_inert_hecke`, `sum_hecke_one_eq_sum_heegnerTau_hecke`,
  `exists_primitiveRep_isHeegnerPoint_one_hecke`).
* `valuation_eq_one_of_not_dvd_trace_norm`: in a quadratic field `K/ℚ`, `x · (Tr(x) − x) = N(x)`
  forces `valuation Kw (algebraMap K Kw x) = 1` away from primes dividing `(Tr x).den`, `(N x).num`,
  and `(N x).den`.
* `heegnerValue_frob_cong_hecke_base_one`: coordinatewise Frobenius congruence at `s = {q}`
  (`s.erase q = ∅`), requiring no `FrickeBezout`.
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

/-! ## `HeckeBaseOne` structure and constructors -/

/-- **Class-number-one Heegner base data for a Hecke chart** (`FrickeBezout`-free, independent of
the separating Hecke prime `ℓ`): records the conductor-1 CM point `τ₁`, `yK ∈ W(K)`, and
`d₀, A₀, C₀ ∈ K` with `d₀ ≠ 0`. -/
structure HeckeBaseOne {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : DenomBridge N W) {ε : ℤ} (fr : D.base.FrickeRelation ε)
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
  hd₀ : ιK d₀ = D.d τ₁
  hA₀ : ιK A₀ = D.A τ₁
  hC₀ : ιK C₀ = D.C τ₁
  hd₀_ne : d₀ ≠ 0

/-- Constructor for `HeckeBaseOne` extracting `(A₀, C₀)` automatically from `yK` and any nonzero
`d₀ : K` with `ιK d₀ = D.d τ₁`. -/
def HeckeBaseOne.ofDVal {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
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
    (d₀ : K) (hd₀ : ιK d₀ = D.d τ₁) (hd₀_ne : d₀ ≠ 0) :
    HeckeBaseOne D fr K hK := by
  have hd₁_ne : D.d τ₁ ≠ 0 := by rw [← hd₀]; exact (map_ne_zero ιK).mpr hd₀_ne
  have hex : ∃ x₁ y₁ : K, ιK x₁ = D.A τ₁ / D.d τ₁ ^ 2 ∧ ιK y₁ = D.C τ₁ / D.d τ₁ ^ 3 := by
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
      A₀ := hex.choose * d₀ ^ 2
      C₀ := hex.choose_spec.choose * d₀ ^ 3
      hd₀ := hd₀
      hA₀ := by
        rw [map_mul, map_pow, hex.choose_spec.choose_spec.1, hd₀,
          div_mul_cancel₀ _ (pow_ne_zero 2 hd₁_ne)]
      hC₀ := by
        rw [map_mul, map_pow, hex.choose_spec.choose_spec.2, hd₀,
          div_mul_cancel₀ _ (pow_ne_zero 3 hd₁_ne)]
      hd₀_ne := hd₀_ne }

/-- Polynomial-in-`j` constructor for `HeckeBaseOne`: when `D.d τ = P(j(τ))` and `j(τ₁) = j₀ ∈ ℚ`
with `P.eval j₀ ≠ 0`, derives `d₀, A₀, C₀` automatically. -/
def HeckeBaseOne.ofPolyJ {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (P : ℚ[X]) (hd_eq : ∀ τ : ℍ, D.d τ = Polynomial.aeval (j τ) P)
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
    (j₀ : ℚ) (hj₀ : j τ₁ = (j₀ : ℂ)) (hPj₀ : P.eval j₀ ≠ 0) :
    HeckeBaseOne D fr K hK :=
  HeckeBaseOne.ofDVal hK hdiscr hCl H hmul hne ιK τ₁ yK hyK_C hlat_top hlat_bot hconj_τ₁
    ((P.eval j₀ : ℚ) : K)
    (by
      rw [map_ratCast, hd_eq τ₁, hj₀]
      have h := Polynomial.aeval_algebraMap_apply ℂ j₀ P
      simpa [Polynomial.aeval_def] using h.symm)
    (Rat.cast_ne_zero.mpr hPj₀)

/-! ## Reuse of `HeckeOrbitOne` via a dummy `HeegnerBaseOne` -/

section DummyBaseOne

def W_triv_h : WeierstrassCurve ℚ := ⟨0, 0, 1, 0, 0⟩

@[no_expose] instance : W_triv_h.IsElliptic := by
  refine ⟨⟨(-27 : ℚ), (-27 : ℚ)⁻¹, by norm_num, by norm_num⟩, ?_⟩
  show ((-27 : ℚ) : ℚ) = W_triv_h.Δ
  norm_num [W_triv_h, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

@[no_expose] def B_triv_h (N : ℕ) [NeZero N] : ModularBridge N W_triv_h where
  x := fun _ ↦ 0
  y := fun _ ↦ 0
  hx := IsGamma0Fn.const (0 : ℚ)
  hy := IsGamma0Fn.const (0 : ℚ)
  equation _ := by
    rw [Affine.equation_iff]
    simp [W_triv_h, WeierstrassCurve.baseChange]

@[no_expose] def F_triv_h (N : ℕ) [NeZero N] : (B_triv_h N).FrickeRelation 1 where
  T₀ := 0
  isOfFinAddOrder_T₀ := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, one_nsmul 0⟩
  pointC_fricke _ := by
    have h0 : ratPointC W_triv_h (0 : W_triv_h.toAffine.Point) = 0 := Affine.Point.mapAlong_zero _ _
    rw [h0, one_zsmul, add_zero]
    rfl

/-- Attach a dummy `HeegnerBaseOne` to reuse all conductor-1 `HeckeOrbitOne` theorems. -/
def HeckeBaseOne.toDummyHeegnerBaseOne {N : ℕ} [Fact N.Prime] [NeZero N]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] {hK : Module.finrank ℚ K = 2}
    (base : HeckeBaseOne D fr K hK) : HeegnerBaseOne (B_triv_h N) (F_triv_h N) K hK where
  hdiscr := base.hdiscr
  hCl := base.hCl
  H := base.H
  hmul := base.hmul
  hne := base.hne
  ιK := base.ιK
  τ₁ := base.τ₁
  yK := .some 0 0 (by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    simp [W_triv_h, WeierstrassCurve.baseChange])
  hyK_C := by
    obtain ⟨_, e⟩ := mapPointKToC_some W_triv_h K base.ιK (x := (0 : K)) (y := (0 : K)) (by
      rw [Affine.nonsingular_iff', Affine.equation_iff]
      simp [W_triv_h, WeierstrassCurve.baseChange])
    rw [e, ModularBridge.pointC, Affine.Point.some.injEq]
    simp [B_triv_h]
  hlat_top := base.hlat_top
  hlat_bot := base.hlat_bot
  hconj_τ₁ := by
    have h0 : ratPointC W_triv_h (F_triv_h N).T₀ = 0 := Affine.Point.mapAlong_zero _ _
    rw [h0, one_zsmul, add_zero, ModularBridge.pointC, conjPointC_some]
    congr 1

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2)

theorem cls_ne_cls'_of_nonempty_hecke (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁ : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty) :
    base.H.cls hK (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) ≠
      base.H.cls' hK (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) :=
  cls_ne_cls'_of_lt hK base.H (kolyvaginConductor s) base.hmul base.hne
    (not_dvd_kolyvaginConductor hK base.H s) (lt_conductor_sq_mul_abs_discr_of_nonempty hB₁ hs)

theorem j_tau1_eq_jPic_one_hecke (base : HeckeBaseOne D fr K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK) :
    j base.τ₁ = jPic K hK ψ 1 1 :=
  j_tau1_eq_jPic_one hK base.toDummyHeegnerBaseOne ψ hψ

theorem natCard_pic_of_inert_hecke (base : HeckeBaseOne D fr K hK)
    {q : ℕ} [Fact q.Prime] [NeZero q] (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) :
    Nat.card (Pic (intAddMulOrder K q)) = q + 1 :=
  natCard_pic_of_inert_baseOne hK base.toDummyHeegnerBaseOne hinert

set_option maxHeartbeats 1000000 in
theorem sum_hecke_one_eq_sum_heegnerTau_hecke (base : HeckeBaseOne D fr K hK)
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

theorem exists_primitiveRep_isHeegnerPoint_one_hecke (base : HeckeBaseOne D fr K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {q : ℕ} [Fact q.Prime] [NeZero q]
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNq : ¬ N ∣ q) :
    ∃ A ∈ primitiveReps (q : ℤ),
      IsHeegnerPoint hK ψ base.H q hNq 1 (toGLReal (natCast_int_ne_zero q) A • base.τ₁) :=
  exists_primitiveRep_isHeegnerPoint_one_base hK base.toDummyHeegnerBaseOne ψ hψ hinert hNq

end DummyBaseOne

/-! ## Quadratic trace-norm unit criterion -/

/-- **Quadratic trace-norm unit lemma**: in an imaginary quadratic Galois field `K/ℚ`,
`x · (Tr(x) − x) = N(x)`, so if `valuation L (ι x) ≤ 1` and the residue characteristic `ℓ` divides
none of `(Tr x).den`, `(N x).num`, `(N x).den`, then `valuation L (ι x) = 1`. -/
theorem valuation_eq_one_of_not_dvd_trace_norm {K : Type} {L : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    [Field L] [CharZero L] [ValuativeRel L] {ℓ : ℕ} [CharP 𝓀[L] ℓ] (ι : K →+* L)
    {x : K} (hx_le : valuation L (ι x) ≤ 1)
    (htr_den : ¬ ((ℓ : ℤ) ∣ ((Algebra.trace ℚ K x).den : ℤ)))
    (hnm_num : ¬ ((ℓ : ℤ) ∣ (Algebra.norm ℚ x).num))
    (hnm_den : ¬ ((ℓ : ℤ) ∣ ((Algebra.norm ℚ x).den : ℤ))) :
    valuation L (ι x) = 1 := by
  let ιC : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨σ, h1σ, -⟩ := exists_conjAut hK ιC
  have htr : algebraMap ℚ K (Algebra.trace ℚ K x) = x + σ x := algebraMap_trace_eq hK h1σ x
  have hnm : algebraMap ℚ K (Algebra.norm ℚ x) = x * σ x := algebraMap_norm_eq hK h1σ x
  have hquad : x * (algebraMap ℚ K (Algebra.trace ℚ K x) - x) =
      algebraMap ℚ K (Algebra.norm ℚ x) := by
    rw [htr, hnm]; ring
  have hL : ι x * ((Algebra.trace ℚ K x : L) - ι x) = (Algebra.norm ℚ x : L) := by
    have h := congrArg ι hquad
    simpa [map_mul, map_sub, eq_ratCast, map_ratCast] using h
  have htr_le : valuation L (Algebra.trace ℚ K x : L) ≤ 1 := by
    have hden_u : valuation L (((Algebra.trace ℚ K x).den : ℤ) : L) = 1 :=
      valuation_intCast_eq_one_of_not_dvd htr_den
    rw [← Rat.num_div_den (Algebra.trace ℚ K x), Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      map_div₀, show (((Algebra.trace ℚ K x).den : ℕ) : L) = (((Algebra.trace ℚ K x).den : ℤ) : L) by simp,
      hden_u, div_one]
    exact valuation_intCast_le_one (valuation L) _
  have hsub_le : valuation L ((Algebra.trace ℚ K x : L) - ι x) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (Valuation.map_add _ _ _).trans (max_le htr_le (by rw [Valuation.map_neg]; exact hx_le))
  have hnm_u : valuation L (Algebra.norm ℚ x : L) = 1 :=
    valuation_ratCast_eq_one_of_not_dvd hnm_num hnm_den
  have hmul : valuation L (ι x) * valuation L ((Algebra.trace ℚ K x : L) - ι x) = 1 := by
    rw [← map_mul, hL, hnm_u]
  refine le_antisymm hx_le (not_lt.mp fun hlt ↦ ?_)
  have hprod_lt : valuation L (ι x) * valuation L ((Algebra.trace ℚ K x : L) - ι x) < 1 :=
    calc valuation L (ι x) * valuation L ((Algebra.trace ℚ K x : L) - ι x)
        ≤ valuation L (ι x) * 1 := mul_le_mul_of_nonneg_left hsub_le zero_le
      _ = valuation L (ι x) := mul_one _
      _ < 1 := hlt
  exact hprod_lt.ne hmul

/-! ## Coordinatewise Frobenius congruence at `s = {q}` for `HeckeBaseOne` -/

section SingletonCoord

private theorem exists_preimage_root_of_ne_zero' {L : Type*} [Field L] [CharZero L]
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
            (R.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := hsplits.eq_prod_roots
        have hmap_prod : R.map ψ = Polynomial.C (ψ R.leadingCoeff) *
            (R.roots.map fun a ↦ Polynomial.X - Polynomial.C (ψ a)).prod := by
          conv_lhs => rw [hprod]
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
          congr 1
          exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp [Function.comp_apply])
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

private theorem valuation_algebraMap_le_one_iff' {A B : Type*} [Field A] [ValuativeRel A]
    [Field B] [ValuativeRel B] [Algebra A B] [ValuativeExtension A B] (x : A) :
    valuation B (algebraMap A B x) ≤ 1 ↔ valuation A x ≤ 1 := by
  rw [← (valuation A).map_one, ← (valuation A).vle_iff_le,
    ← (valuation B).map_one, ← map_one (algebraMap A B), ← (valuation B).vle_iff_le]
  exact ValuativeExtension.vle_iff_vle (A := A) (B := B)

private theorem valuation_algebraMap_lt_one_iff' {A B : Type*} [Field A] [ValuativeRel A]
    [Field B] [ValuativeRel B] [Algebra A B] [ValuativeExtension A B] (x : A) :
    valuation B (algebraMap A B x) < 1 ↔ valuation A x < 1 := by
  constructor <;> intro h <;> by_contra hge <;> push Not at hge
  · have hvle : (1 : A) ≤ᵥ x := by rw [(valuation A).vle_iff_le, map_one]; exact hge
    have hge' := (valuation B).vle_iff_le.mp ((ValuativeExtension.vle_iff_vle (A := A) (B := B)).mpr hvle)
    rw [map_one] at hge'
    exact not_lt_of_ge hge' h
  · have hvle : (algebraMap A B 1) ≤ᵥ algebraMap A B x := by
      rw [(valuation B).vle_iff_le, map_one]; exact hge
    have hge' := (valuation A).vle_iff_le.mp ((ValuativeExtension.vle_iff_vle (A := A) (B := B)).mp hvle)
    rw [map_one] at hge'
    exact not_lt_of_ge hge' h

private theorem valuation_le_one_of_monic_awayInt_j' {N : ℕ} {Ω : Type*} [Field Ω] [CharZero Ω]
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
      rw [hx, map_div₀, map_intCast, map_pow, map_intCast, mul_div_cancel₀ _ (pow_ne_zero k hMF)]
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
    have hpos : (0 : _) < v (z ^ (N + 1)) := by
      rw [map_pow]; exact zero_lt_one.trans_le (one_le_pow₀ hgt.le)
    refine Valuation.map_sum_lt v hpos.ne' fun k _ ↦ ?_
    rw [map_mul, map_pow, map_pow]
    calc v ((P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω) * v z ^ (k : ℕ)
        ≤ 1 * v z ^ (k : ℕ) := mul_le_mul_of_nonneg_right (hPk_le k) zero_le
      _ = v z ^ (k : ℕ) := one_mul _
      _ < v z ^ (N + 1) := pow_lt_pow_right₀ hgt k.isLt
  have heq : v (∑ k : Fin (N + 1),
      (P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω * z ^ (k : ℕ)) =
      v (z ^ (N + 1)) := by
    rw [eq_neg_of_add_eq_zero_left hrel, Valuation.map_neg]
  exact hsum_lt.ne heq

private theorem kronecker_sep_rel_hecke_base_one
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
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
    exists_primitiveRep_isHeegnerPoint_one_hecke hK base ψ hψ hinert hNℓ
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
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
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
    have hQ_ev : Q.eval (G τ') = (G τ' - G base.τ₁ ^ ℓ) * (G τ' ^ ℓ - G base.τ₁) := by simp [Q]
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
    exact h1.trans (j_tau1_eq_jPic_one_hecke hK base ψ hψ).symm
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
    obtain ⟨a, haψ, ha_root⟩ := exists_preimage_root_of_ne_zero' ψ Q_sep.natDegree Q_sep le_rfl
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

private theorem local_bounds_hecke_base_one
    {N ℓ : ℕ} [NeZero ℓ] {M : ℤ} (hM : M ≠ 0) (hℓM : ¬ ((ℓ : ℤ) ∣ M))
    {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) [CharP 𝓀[w.adicCompletion K] ℓ]
    {x₀ : K} {x₁ : ringClassFieldOf K ℓ}
    {j₁ : SeparableClosure K} {P_G : Fin (N + 1) → (AwayInt M)[X]}
    {P_k : ℕ → Fin (N + 1) → (AwayInt M)[X]} {g_sep : ℕ → SeparableClosure K}
    (γLift : AbsoluteGaloisGroup K) (hj₁_int : IsIntegral ℤ j₁)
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
    simpa using (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := valuation Kw)
      (x := (ℓ : 𝒪[Kw]))).mp hnu
  have hℓ_lt_Ω : valuation Ω (ℓ : Ω) < 1 := by
    simpa only [map_natCast] using
      (valuation_algebraMap_lt_one_iff' (A := Kw) (B := Ω) (ℓ : Kw)).mpr hℓ_lt_Kw
  have hM_eq_Kw : valuation Kw (M : Kw) = 1 := valuation_intCast_eq_one_of_not_dvd hℓM
  have hM_eq_Ω : valuation Ω (M : Ω) = 1 := by
    refine le_antisymm (valuation_intCast_le_one (valuation Ω) M) (not_lt.mp fun hlt ↦ ?_)
    have h : valuation Ω (algebraMap Kw Ω (M : Kw)) < 1 := by simpa only [map_intCast] using hlt
    have hKw := (valuation_algebraMap_lt_one_iff' (A := Kw) (B := Ω) (M : Kw)).mp h
    rw [hM_eq_Kw] at hKw
    exact lt_irrefl _ hKw
  let φ : SeparableClosure K →+* Ω := loc.toRingHom.comp γLift.toRingHom
  have hj_Ω : valuation Ω (φ j₁) ≤ 1 := by
    obtain ⟨p_int, hpM, hp0⟩ := hj₁_int
    refine (valuation Ω).le_one_of_root_monic (hpM.map (Int.castRingHom Ω)) (fun n _ ↦ ?_) ?_
    · rw [Polynomial.coeff_map]; exact valuation_intCast_le_one (valuation Ω) (p_int.coeff n)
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
    refine valuation_le_one_of_monic_awayInt_j' hM hM_eq_Ω hj_Ω P_h ?_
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
    (valuation_algebraMap_le_one_iff' (A := Kw) (B := Ω) (algebraMap K Kw x₀)).mp hx₀_Ω
  refine ⟨hx₀, ?_⟩
  let _ := F_loc.val.toAlgebra
  have _ : ValuativeExtension F_loc Ω := F_loc.val.valuativeExtension
  set z₁ : F_loc := ιF x₁
  set Δ : F_loc := (z₁ - algebraMap Kw F_loc (algebraMap K Kw x₀) ^ ℓ) *
    (z₁ ^ ℓ - algebraMap Kw F_loc (algebraMap K Kw x₀))
  have hz₁_Ω : valuation Ω (F_loc.val z₁) ≤ 1 :=
    (valuation_algebraMap_le_one_iff' (A := F_loc) (B := Ω) z₁).mpr hx₁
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
  exact (valuation_algebraMap_lt_one_iff' (A := F_loc) (B := Ω) Δ).mp hΔ_lt_Ω

open scoped Classical in
set_option maxHeartbeats 1000000 in
private theorem heegnerValue_frob_cong_hecke_base_one_aux
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {M : ℤ} (hM : M ≠ 0) {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M) G)
    {x₀ : K} (hx₀_eq : base.ιK x₀ = G base.τ₁)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (q : KolyvaginPlaceAway K W p B₁) (f f_s : ℕ) [NeZero f] [NeZero f_s]
    (hf1 : f = 1) (hfs_eq : f_s = kolyvaginPrime K W p B₁ q) (hNfs : ¬ N ∣ f_s)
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
    kronecker_sep_rel_hecke_base_one hK base ψ hψ hM hG hx₀_eq hinert hNfs hnd_s hℓM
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
    local_bounds_hecke_base_one hM hℓM q.1.w γLift hj₁_int hx₀_rel hg_rel hsep_rel_γ hx₁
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
/-- **Coordinatewise Frobenius congruence at `s = {q}` (`s.erase q = ∅`) for `HeckeBaseOne`**. -/
theorem heegnerValue_frob_cong_hecke_base_one
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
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
  have hnd_s := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩
  exact heegnerValue_frob_cong_hecke_base_one_aux hK base ψ hψ hM hG hx₀_eq q
    (kolyvaginConductor (s.erase q)) (kolyvaginConductor s) hf1 hfs_eq
    (not_dvd_kolyvaginConductor hK base.H s) hnd_s hℓM (kolyvagin_localGalois_le_erase hK s q) γ

end SingletonCoord

end TauTrack.HeegnerDenom
