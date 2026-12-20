/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.SystemConj
public import TauTrack.HeegnerBridge.NonDegenerate
public import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Basic
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Group.Subgroup.Defs
import all Mathlib.Algebra.Group.Subgroup.Map
import all Mathlib.Algebra.GroupWithZero.Units.Basic
import all Mathlib.Algebra.Module.Submodule.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Finset.Image
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.Set.Operations
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import all Mathlib.Order.PrimeIdeal
import all Mathlib.RingTheory.Coprime.Basic
import all Mathlib.RingTheory.Ideal.Defs
import all Mathlib.RingTheory.Ideal.Maps
import all Mathlib.RingTheory.Ideal.Prime
import all Mathlib.RingTheory.Ideal.Span
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Index
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Class
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.NumberTheory.NumberField.Global.Orders.ProperIdeal
import all TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.RingTheory.MvPowerSeries.Primitive.Basic
import all TauCeti.RingTheory.PowerSeries.Primitive
import all TauCeti.Topology.PathComponent
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.HeegnerBridge.Bridge
import all TauTrack.HeegnerBridge.Heegner
import all TauTrack.HeegnerBridge.Points
import all TauTrack.HeegnerBridge.Roots
import all TauTrack.HeegnerBridge.SystemConj
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.HeegnerBridge.Transport
import all TauTrack.Kolyvagin.KolyvaginSystem
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import all TauTrack.Siegel.EvenQuatGram
import all TauTrack.Szpiro.ShaThree11
import TauCeti.Algebra.CharP.Frobenius.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Basis
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified
import TauCeti.NumberTheory.Chebotarev.Crossing.TaggedCount
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Units.Conjugate
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Class-number-one Heegner base data and level-free conductor-1 Hecke-orbit theorem

When an imaginary quadratic field `K` has class number `1`, the two split primes `𝔫, 𝔫'` above `N`
have the same class `[𝔫] = [𝔫'] = 1` in `Pic(O₁)`, so the generic non-degeneracy hypothesis
`hnd1 : H.cls 1 ≠ H.cls' 1` of `TauTrack.HeegnerBridge.System` fails at conductor `1`.

This module supplies the level-free base data and conductor-1 Hecke-orbit infrastructure needed to
construct a full `RingClassHeegnerPoints` system without `hnd1`:

* `HeegnerBaseOne`: the minimal arithmetic data at conductor `1` (a prime `N` splitting as
  `H.𝔫 * H.𝔫' = (N)` with `H.𝔫 ≠ H.𝔫'`, a complex embedding `ιK : K →+* ℂ`, a base point `τ₁ : ℍ`
  with lattices `⟨1, Nτ₁⟩ = ιK(𝓞_K)` and `⟨N, Nτ₁⟩ = ιK(H.𝔫')`, a rational base point
  `yK ∈ W(K)` mapping to `B.pointC τ₁`, and the conjugation relation at `τ₁`).
* `baseOneSmallPrimes`, `finite_baseOneSmallPrimes`, `cls_ne_cls'_of_nonempty`: excluding the
  finitely many primes with `q²|D| ≤ 4N²` (plus `N`) ensures non-degeneracy `H.cls f_s ≠ H.cls' f_s`
  for EVERY nonempty Kolyvagin conductor `s` via `NonDegenerate.cls_ne_cls'_of_lt`.
* `hecke_orbit_isHeegnerPoint_one`: for any inert prime `q ≠ N` and any `A ∈ primitiveReps q`,
  `A • τ₁` is a Heegner point of conductor `q` for some class `c' ∈ Pic(O_q)`. The proof works for
  every prime level `N` via coprime ideals in `O_q`: `S_top` is an invertible proper `O_q`-ideal
  `I` and `I'_int = H.𝔫' ∩ O_q` is coprime to `J = q * I` (`N ∈ I'_int`, `q² ∈ J`), so
  `I'_int * J = I'_int ⊓ J`, yielding `S_bot = I' * I`.
* `sum_hecke_one_eq_sum_heegnerTau`, `exists_primitiveRep_isHeegnerPoint_one_base`: the conductor-1
  Hecke sum equals the sum over `Pic(O_q)`, and some `A ∈ primitiveReps q` lifts `τ₁` to a Heegner
  point of the trivial class `1 ∈ Pic(O_q)`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open IsDedekindDomain
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open scoped MatrixGroups Manifold PeriodPair nonZeroDivisors

noncomputable section

namespace TauTrack.HeegnerBridge.BaseOne

/-! ## Transport of `K`-rational points to `W(ℂ)` -/

section PointKTransport

variable (W : WeierstrassCurve ℚ)

/-- The curve `W⁄K` mapped along any `ι : K →+* ℂ` is `W⁄ℂ`. -/
theorem map_baseChange_K (K : Type*) [Field K] [Algebra ℚ K] (ι : K →+* ℂ) :
    (W⁄K).map ι = W⁄ℂ := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg W.map (Subsingleton.elim _ _)

/-- Push a point of `(W⁄K)(K)` to `W(ℂ)` along a ring homomorphism `ι : K →+* ℂ`. -/
def mapPointKToC (K : Type*) [Field K] [Algebra ℚ K] [DecidableEq K] (ι : K →+* ℂ) :
    (W⁄K).toAffine.Point →+ (W⁄ℂ).toAffine.Point :=
  letI := Classical.decEq ℂ
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ => V.toAffine.Point)
    (map_baseChange_K W K ι)).toAddMonoidHom.comp
    { toFun := Affine.Point.mapAlong ι ι.injective
      map_zero' := Affine.Point.mapAlong_zero _ _
      map_add' := Affine.Point.mapAlong_add _ _ }

theorem mapPointKToC_some (K : Type*) [Field K] [Algebra ℚ K] [DecidableEq K] (ι : K →+* ℂ)
    {x y : K} (hns : (W⁄K).toAffine.Nonsingular x y) :
    ∃ hns' : (W⁄ℂ).toAffine.Nonsingular (ι x) (ι y),
      mapPointKToC W K ι (.some x y hns) = .some (ι x) (ι y) hns' := by
  let _ := Classical.decEq ℂ
  have h1 : mapPointKToC W K ι (.some x y hns) =
      AddEquiv.cast (M := fun V : WeierstrassCurve ℂ => V.toAffine.Point)
        (map_baseChange_K W K ι)
        (Affine.Point.mapAlong ι ι.injective (.some x y hns)) := rfl
  rw [h1, Affine.Point.mapAlong_some, AddEquiv.cast_apply,
    Affine.Point.cast_some (map_baseChange_K W K ι)]
  exact ⟨_, rfl⟩

theorem mapPointKToC_some_eq_pointC {N : ℕ} [NeZero N] [W.IsElliptic] (B : ModularBridge N W)
    (K : Type*) [Field K] [Algebra ℚ K] [DecidableEq K] (ι : K →+* ℂ)
    {x y : K} {hns : (W⁄K).toAffine.Nonsingular x y} {τ : ℍ}
    (hx : ι x = B.x τ) (hy : ι y = B.y τ) :
    mapPointKToC W K ι (.some x y hns) = B.pointC τ := by
  obtain ⟨_, h⟩ := mapPointKToC_some W K ι hns
  rw [h, ModularBridge.pointC, Affine.Point.some.injEq]
  exact ⟨hx, hy⟩

theorem mapPointCoeffToC_basePointCoeff (K : Type*) [Field K] [Algebra ℚ K] [DecidableEq K]
    (ψ : SeparableClosure K →+* ℂ) (P : (W⁄K).toAffine.Point) :
    mapPointCoeffToC W K ψ ((W⁄K).basePointCoeff P) =
      mapPointKToC W K (ψ.comp (algebraMap K (SeparableClosure K))) P := by
  let _ := Classical.decEq (AlgebraicClosure K)
  cases P with
  | zero =>
    change mapPointCoeffToC W K ψ ((W⁄K).basePointCoeff 0) =
      mapPointKToC W K (ψ.comp (algebraMap K (SeparableClosure K))) 0
    rw [map_zero, map_zero, map_zero]
  | some x y hns =>
    rw [WeierstrassCurve.basePointCoeff_some, mapPointCoeffToC, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    obtain ⟨_, e1⟩ := mapPointToC_some W K (SeparableClosure K) ψ
      (x := algebraMap K (SeparableClosure K) x) (y := algebraMap K (SeparableClosure K) y)
      (((W⁄K).toAffine.baseChange_nonsingular (Algebra.ofId K (SeparableClosure K)).injective
        x y).mpr hns)
    obtain ⟨_, e2⟩ := mapPointKToC_some W K (ψ.comp (algebraMap K (SeparableClosure K))) hns
    rw [e1, e2]
    rfl

theorem mapPointToC_mapAlong (K L : Type*) [Field K] [Algebra ℚ K] [DecidableEq K]
    [Field L] [DecidableEq L] [Algebra K L] (φ : L →+* ℂ) (P : (W⁄K).toAffine.Point) :
    mapPointToC W K L φ (Affine.Point.mapAlong (algebraMap K L) (algebraMap K L).injective P) =
      mapPointKToC W K (φ.comp (algebraMap K L)) P := by
  cases P with
  | zero =>
    change mapPointToC W K L φ
        (Affine.Point.mapAlong (algebraMap K L) (algebraMap K L).injective 0) =
      mapPointKToC W K (φ.comp (algebraMap K L)) 0
    rw [Affine.Point.mapAlong_zero]
    change mapPointToC W K L φ 0 = mapPointKToC W K (φ.comp (algebraMap K L)) 0
    rw [map_zero, map_zero]
  | some x y hns =>
    rw [Affine.Point.mapAlong_some]
    have hns' : ((W⁄K)⁄L).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y) :=
      (Affine.map_nonsingular (W⁄K).toAffine (algebraMap K L).injective x y).mpr hns
    change mapPointToC W K L φ (.some (algebraMap K L x) (algebraMap K L y) hns') = _
    obtain ⟨_, e1⟩ := mapPointToC_some W K L φ hns'
    obtain ⟨_, e2⟩ := mapPointKToC_some W K (φ.comp (algebraMap K L)) hns
    rw [e1, e2]
    rfl

end PointKTransport

/-! ## Class-number-one Heegner base data -/

/-- **Class-number-one Heegner base data** for a modular bridge `B : ModularBridge N W` with
Fricke relation `F : B.FrickeRelation ε` over an imaginary quadratic Galois field `K` of class
number `1` in which `N` splits as `H.𝔫 * H.𝔫' = (N)` (`H.𝔫 ≠ H.𝔫'`). -/
structure HeegnerBaseOne {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (B : ModularBridge N W) {ε : ℤ} (F : B.FrickeRelation ε)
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
  hyK_C : mapPointKToC W K ιK yK = B.pointC τ₁
  hlat_top : ((scaleGL N • τ₁).periodPair.lattice : Set ℂ) =
    ιK '' (Set.range (algebraMap (𝓞 K) K))
  hlat_bot : (((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr (Fact.out : N.Prime).ne_zero)) •
    τ₁.periodPair).lattice : Set ℂ) =
    ιK '' (algebraMap (𝓞 K) K '' (H.𝔫' : Set (𝓞 K)))
  hconj_τ₁ : conjPointC W (B.pointC τ₁) = ε • B.pointC τ₁ + ratPointC W F.T₀

section BaseHelpers

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {B : ModularBridge N W} {ε : ℤ} {F : B.FrickeRelation ε}
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  {hK : Module.finrank ℚ K = 2}

/-- The base point `base.yK` is affine (nonzero) and its coordinates map to `(B.x τ₁, B.y τ₁)`. -/
theorem HeegnerBaseOne.exists_yK_some (base : HeegnerBaseOne B F K hK) :
    ∃ (x₀ y₀ : K) (hns₀ : (W⁄K).toAffine.Nonsingular x₀ y₀),
      base.yK = .some x₀ y₀ hns₀ ∧ base.ιK x₀ = B.x base.τ₁ ∧ base.ιK y₀ = B.y base.τ₁ := by
  cases h : base.yK with
  | zero =>
    exfalso
    have h0 : mapPointKToC W K base.ιK base.yK = 0 := by
      rw [h]; exact map_zero (mapPointKToC W K base.ιK)
    rw [base.hyK_C, ModularBridge.pointC] at h0
    cases h0
  | some x₀ y₀ hns₀ =>
    obtain ⟨_, hmap⟩ := mapPointKToC_some W K base.ιK hns₀
    have heq : mapPointKToC W K base.ιK (.some x₀ y₀ hns₀) = B.pointC base.τ₁ := by
      rw [← h]; exact base.hyK_C
    rw [hmap, ModularBridge.pointC, Affine.Point.some.injEq] at heq
    exact ⟨x₀, y₀, hns₀, rfl, heq.1, heq.2⟩

end BaseHelpers

/-! ## Non-degeneracy for nonempty conductors -/

section SmallPrimes

/-- Rational primes `v` with `p_v² · |discr K| ≤ 4 N²`, together with the level prime `N`.
Excluding this finite set guarantees `4 N² < f_s² · |discr K|` for every nonempty Kolyvagin
conductor `s`. -/
def baseOneSmallPrimes (N : ℕ) (K : Type) [Field K] [NumberField K] :
    Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ^ 2 * |NumberField.discr K| ≤
      4 * (N : ℤ) ^ 2} ∪
    {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = N}

theorem finite_baseOneSmallPrimes (N : ℕ) (K : Type) [Field K] [NumberField K] :
    (baseOneSmallPrimes N K).Finite := by
  have hinj : Function.Injective
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    fun a b hab ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hab)
  refine Set.Finite.union ?_ ?_
  · have hD1 : (1 : ℤ) ≤ |NumberField.discr K| :=
      Int.one_le_abs (NumberField.discr_ne_zero K)
    have hsub :
        {v : HeightOneSpectrum (𝓞 ℚ) |
          ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ^ 2 * |NumberField.discr K| ≤
            4 * (N : ℤ) ^ 2} ⊆
        (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
          ((Finset.range (2 * N + 1) : Finset ℕ) : Set ℕ) := by
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
      set q : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
      have hsq : (q : ℤ) ^ 2 ≤ 4 * (N : ℤ) ^ 2 := by
        nlinarith [sq_nonneg (q : ℤ)]
      have hle : (q : ℤ) ≤ 2 * (N : ℤ) := by nlinarith
      omega
    exact (Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Finset.finite_toSet _)).subset hsub
  · have hsub :
        {v : HeightOneSpectrum (𝓞 ℚ) | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = N} ⊆
        (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹' {N} :=
      fun _ hv ↦ hv
    exact (Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Set.finite_singleton N)).subset hsub

theorem lt_conductor_sq_mul_abs_discr_of_nonempty
    {N : ℕ} {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty) :
    4 * (N : ℤ) ^ 2 < ((kolyvaginConductor s : ℕ) : ℤ) ^ 2 * |NumberField.discr K| := by
  obtain ⟨q, hq⟩ := hs
  have hnot : q.1.v ∉ baseOneSmallPrimes N K := fun h ↦ q.2 (hB₁ h)
  have hlt_q :
      4 * (N : ℤ) ^ 2 < ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ) ^ 2 * |NumberField.discr K| := by
    have h1 : ¬ (((Rat.HeightOneSpectrum.primesEquiv q.1.v : ℕ) : ℤ) ^ 2 *
        |NumberField.discr K| ≤ 4 * (N : ℤ) ^ 2) := fun h ↦ hnot (Or.inl h)
    exact lt_of_not_ge h1
  have hdvd : kolyvaginPrime K W p B₁ q ∣ kolyvaginConductor s :=
    Finset.dvd_prod_of_mem (kolyvaginPrime K W p B₁) hq
  have hle : kolyvaginPrime K W p B₁ q ≤ kolyvaginConductor s :=
    Nat.le_of_dvd (NeZero.pos _) hdvd
  have hleZ : ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ) ≤ (kolyvaginConductor s : ℤ) := by
    exact_mod_cast hle
  have hsq : ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ) ^ 2 ≤ (kolyvaginConductor s : ℤ) ^ 2 := by
    nlinarith [Int.natCast_nonneg (kolyvaginPrime K W p B₁ q)]
  have hD0 : 0 ≤ |NumberField.discr K| := abs_nonneg _
  nlinarith

/-- For any nonempty Kolyvagin conductor `s` avoiding `baseOneSmallPrimes N K`, the split primes
`base.H.𝔫` and `base.H.𝔫'` have distinct classes in `Pic(O_{f_s})`. -/
theorem cls_ne_cls'_of_nonempty
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {B : ModularBridge N W} {ε : ℤ} {F : B.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁ : baseOneSmallPrimes N K ⊆ B₁)
    {s : Finset (KolyvaginPlaceAway K W p B₁)} (hs : s.Nonempty) :
    base.H.cls hK (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) ≠
      base.H.cls' hK (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) :=
  cls_ne_cls'_of_lt hK base.H (kolyvaginConductor s) base.hmul base.hne
    (not_dvd_kolyvaginConductor hK base.H s)
    (lt_conductor_sq_mul_abs_discr_of_nonempty hB₁ hs)

end SmallPrimes

/-! ## Conductor-1 `j`-invariants and `Pic(O_q)` cardinality -/

section ConductorOneBasic

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {B : ModularBridge N W} {ε : ℤ} {F : B.FrickeRelation ε}
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2)

omit [IsGalois ℚ K] [DecidableEq K] in
private theorem j_eq_jPic_of_homothetic
    {ιK : K →+* ℂ} {ψ : SeparableClosure K →+* ℂ}
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = ιK)
    (m : ℕ) [NeZero m] (I : (intAddMulOrder K m).invertibleProperFractionalIdeals)
    (τ : ℍ) (u : ℂˣ)
    (hτ : ((u • τ.periodPair).lattice : Set ℂ) =
      ιK '' (I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K m).toSubalgebra) K)) :
    TauCeti.ModularForm.j τ = jPic K hK ψ m ((intAddMulOrder K m).mkPic I) := by
  rw [jPic, hψ, jPicOfEmbedding_mkPic_eq hK ιK m I hτ]
  have h := PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul
    (L := τ.periodPair) (L' := u • τ.periodPair) (c := u) rfl
  rw [h, UpperHalfPlane.weierstrassCurve_j_periodPair]

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem carrier_one_order_one :
    (((1 : (intAddMulOrder K 1).invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors (intAddMulOrder K 1).toSubalgebra) K) : Set K) =
      Set.range (algebraMap (𝓞 K) K) := by
  ext x
  change x ∈ (1 : FractionalIdeal (nonZeroDivisors (intAddMulOrder K 1).toSubalgebra) K) ↔ _
  rw [FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨w, hw⟩ := (intAddMulOrder K 1).toRingOfIntegersEquiv.surjective a
    exact ⟨w.1, congrArg Subtype.val hw⟩
  · rintro ⟨w, rfl⟩
    have hw : w ∈ (intAddMulOrder K 1).toRingOfIntegers := by
      rw [mem_toRingOfIntegers_intAddMulOrder]
      exact ⟨0, w, by simp⟩
    exact ⟨(intAddMulOrder K 1).toRingOfIntegersEquiv ⟨w, hw⟩, rfl⟩

/-- The `j`-invariant of `base.τ₁` equals the conductor-1 singular modulus `jPic 1 1`. -/
theorem j_tau1_eq_jPic_one (base : HeegnerBaseOne B F K hK) (ψ : SeparableClosure K →+* ℂ)
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK) :
    TauCeti.ModularForm.j base.τ₁ = jPic K hK ψ 1 1 := by
  have hN : N.Prime := Fact.out
  have hN1 : ¬ N ∣ 1 := hN.not_dvd_one
  let O₁ := intAddMulOrder K 1
  let I' : O₁.invertibleProperFractionalIdeals :=
    O₁.integralIdealsAwayConductorToInvertible
      (O₁.integralIdealsAwayConductorEquiv.symm (base.H.primeTo' hK 1 hN1))
  have hI'_set :
      ((I' : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) : Set K) =
        algebraMap (𝓞 K) K '' (base.H.𝔫' : Set (𝓞 K)) := by
    ext x
    change x ∈ (I' : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) ↔ _
    rw [O₁.coe_integralIdealsAwayConductorToInvertible_apply, FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨w, hw⟩ := O₁.toRingOfIntegersEquiv.surjective a
      have hw' : w.1 ∈ base.H.𝔫' := by
        rw [← hw] at ha
        simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
          HeegnerPrime.primeTo'] using ha
      exact ⟨w.1, hw', congrArg Subtype.val hw⟩
    · rintro ⟨w, hw, rfl⟩
      have hwO : w ∈ O₁.toRingOfIntegers := by
        rw [mem_toRingOfIntegers_intAddMulOrder]
        exact ⟨0, w, by simp⟩
      refine ⟨O₁.toRingOfIntegersEquiv ⟨w, hwO⟩, ?_, rfl⟩
      simpa [NumberFieldOrder.coe_integralIdealsAwayConductorEquiv_symm_apply,
        HeegnerPrime.primeTo'] using hw
  have hlat :
      ((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hN.ne_zero) • base.τ₁.periodPair).lattice : Set ℂ) =
        base.ιK '' (I' : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) := by
    rw [base.hlat_bot, hI'_set]
  have hj := j_eq_jPic_of_homothetic hK hψ 1 I' base.τ₁
    (Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hN.ne_zero)) hlat
  have hsub : Subsingleton (Pic (intAddMulOrder K 1)) :=
    (Nat.card_eq_one_iff_unique.mp base.hCl).1
  rw [Subsingleton.elim (O₁.mkPic I') (1 : Pic (intAddMulOrder K 1))] at hj
  exact hj

/-- The `j`-invariant of `N · base.τ₁` equals the conductor-1 singular modulus `jPic 1 1`. -/
theorem jN_tau1_eq_jPic_one (base : HeegnerBaseOne B F K hK) (ψ : SeparableClosure K →+* ℂ)
    (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK) :
    jN N base.τ₁ = jPic K hK ψ 1 1 := by
  let O₁ := intAddMulOrder K 1
  have hlat :
      (((1 : ℂˣ) • (scaleGL N • base.τ₁).periodPair).lattice : Set ℂ) =
        base.ιK '' ((1 : O₁.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) := by
    rw [one_smul, base.hlat_top]
    congr 1
    exact (carrier_one_order_one (K := K)).symm
  have hj := j_eq_jPic_of_homothetic hK hψ 1 1 (scaleGL N • base.τ₁) 1 hlat
  simpa [jN, map_one] using hj

/-- When `h(K) = 1` and `discr K ≠ -4, -3`, `|Pic(O_q)| = q + 1` for every inert prime `q`. -/
theorem natCard_pic_of_inert_baseOne (base : HeegnerBaseOne B F K hK) {q : ℕ} [Fact q.Prime]
    [NeZero q] (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) :
    Nat.card (Pic (intAddMulOrder K q)) = q + 1 := by
  have hq : q.Prime := Fact.out
  have hker := natCard_ker_mapPic_of_inert hK 1 hq.not_dvd_one hinert (Or.inr base.hdiscr)
  have hsub : Subsingleton (Pic (intAddMulOrder K 1)) :=
    (Nat.card_eq_one_iff_unique.mp base.hCl).1
  have hker_eq : (conductorOrderHom hK 1 q).mapPic.ker = ⊤ := by
    ext c
    simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
    exact Subsingleton.elim _ _
  have hcard1q : Nat.card (Pic (intAddMulOrder K (1 * q))) = q + 1 := by
    rw [← hker, hker_eq]
    exact (Nat.card_congr (Equiv.Set.univ _)).symm
  have heq : Pic (intAddMulOrder K q) = Pic (intAddMulOrder K (1 * q)) := by
    congr 2; exact (one_mul q).symm
  rw [heq]
  exact hcard1q

end ConductorOneBasic

/-! ## Level-free conductor-1 Hecke-orbit theorem -/

section HeckeOrbitOne

private theorem coe_toGLReal_shiftMat_smul {q : ℕ} [NeZero q] (b : Fin q) (τ : ℍ) :
    ((toGLReal (natCast_int_ne_zero q) (shiftMat q b) • τ : ℍ) : ℂ) =
      ((τ : ℂ) + (b : ℂ)) / (q : ℂ) := by
  have hdet : 0 < ((toGLReal (natCast_int_ne_zero q) (shiftMat q b)).det : ℝ) := by
    rw [det_toGLReal]
    exact_mod_cast NeZero.pos q
  have hmat : ∀ r c : Fin 2,
      ((toGLReal (natCast_int_ne_zero q) (shiftMat q b) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) r c = ((shiftMat q b).val r c : ℝ) := fun _ _ ↦ rfl
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hmat]
  change ((((1 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((b : ℤ) : ℝ) : ℂ)) /
    ((((0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((q : ℤ) : ℝ) : ℂ)) = _
  simp

private def orbitScaleUnit (q : ℕ) [NeZero q] (i : Fin (q + 1)) : ℂˣ :=
  Fin.cases 1 (fun _ ↦ Units.mk0 (q : ℂ) (Nat.cast_ne_zero.mpr (NeZero.ne q))) i

/-- Level-free sublattice inclusions and relative indices for the Hecke orbit at prime level `N`
and prime determinant `q`. -/
private theorem heckeLat_sub_and_index_general {N q : ℕ} [Fact N.Prime] [NeZero N]
    [Fact q.Prime] [NeZero q] (τ : ℍ) (i : Fin (q + 1)) :
    let hN : N.Prime := Fact.out
    let uN : ℂˣ := Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hN.ne_zero)
    let uq : ℂˣ := orbitScaleUnit q i
    let τ' : ℍ := toGLReal (natCast_int_ne_zero q) (orbitMat q i) • τ
    let L_top : PeriodPair := uq • (scaleGL N • τ').periodPair
    let L_bot : PeriodPair := (uN * uq) • τ'.periodPair
    L_top.lattice ≤ (scaleGL N • τ).periodPair.lattice ∧
    L_top.lattice.toAddSubgroup.relIndex (scaleGL N • τ).periodPair.lattice.toAddSubgroup = q ∧
    L_bot.lattice ≤ (uN • τ.periodPair).lattice ∧
    L_bot.lattice.toAddSubgroup.relIndex (uN • τ.periodPair).lattice.toAddSubgroup = q ∧
    L_bot.lattice ≤ L_top.lattice ∧
    L_bot.lattice.toAddSubgroup.relIndex L_top.lattice.toAddSubgroup = N := by
  have hN : N.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  set uN : ℂˣ := Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hN.ne_zero)
  set zN : ℍ := scaleGL N • τ
  have hω1_bot : (uN • τ.periodPair).ω₁ = (zN : ℂ) := by
    simp [uN, zN, coe_scaleGL_smul]
  have hω2_bot : (uN • τ.periodPair).ω₂ = (N : ℂ) := by
    simp [uN]
  refine Fin.cases ?_ (fun b ↦ ?_) i
  · -- `i = 0`, `orbitMat q 0 = infMat q`, `τ' = q • τ`, `uq = 1`
    set τ' : ℍ := toGLReal (natCast_int_ne_zero q) (orbitMat q 0) • τ
    have hτ' : (τ' : ℂ) = (q : ℂ) * (τ : ℂ) := by
      simp only [τ', orbitMat, Fin.cons_zero, toGLReal_infMat_smul, coe_scaleGL_smul]
    have huq : orbitScaleUnit q 0 = 1 := rfl
    have htop1 : (orbitScaleUnit q 0 • (scaleGL N • τ').periodPair).ω₁ = (q : ℂ) * (zN : ℂ) := by
      rw [huq]; simp [coe_scaleGL_smul, hτ', zN]; ring
    have htop2 : (orbitScaleUnit q 0 • (scaleGL N • τ').periodPair).ω₂ = 1 := by
      rw [huq]; simp
    have hbot1 : ((uN * orbitScaleUnit q 0) • τ'.periodPair).ω₁ = (q : ℂ) * (zN : ℂ) := by
      rw [huq, mul_one]; simp [uN, hτ', zN, coe_scaleGL_smul]; ring
    have hbot2 : ((uN * orbitScaleUnit q 0) • τ'.periodPair).ω₂ = (N : ℂ) := by
      rw [huq, mul_one]; simp [uN]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      rw [htop1, htop2]
      refine PeriodPair.mem_lattice.mpr ⟨m * (q : ℤ), n, ?_⟩
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      push_cast; ring
    · have h1 : ((q : ℤ) : ℂ) * zN.periodPair.ω₁ + ((0 : ℤ) : ℂ) * zN.periodPair.ω₂ =
          (orbitScaleUnit q 0 : ℂ) * (scaleGL N • τ').periodPair.ω₁ := by
        rw [← PeriodPair.smul_ω₁, htop1]; simp
      have h2 : ((0 : ℤ) : ℂ) * zN.periodPair.ω₁ + ((1 : ℤ) : ℂ) * zN.periodPair.ω₂ =
          (orbitScaleUnit q 0 : ℂ) * (scaleGL N • τ').periodPair.ω₂ := by
        rw [← PeriodPair.smul_ω₂, htop2]; simp
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (orbitScaleUnit q 0) h1 h2]
      simp
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      rw [hbot1, hbot2]
      refine PeriodPair.mem_lattice.mpr ⟨m * (q : ℤ), n, ?_⟩
      rw [hω1_bot, hω2_bot]; push_cast; ring
    · have h1 : ((q : ℤ) : ℂ) * (uN • τ.periodPair).ω₁ +
          ((0 : ℤ) : ℂ) * (uN • τ.periodPair).ω₂ =
          ((uN * orbitScaleUnit q 0 : ℂˣ) : ℂ) * τ'.periodPair.ω₁ := by
        rw [← PeriodPair.smul_ω₁, hbot1, hω1_bot, hω2_bot]; push_cast; ring
      have h2 : ((0 : ℤ) : ℂ) * (uN • τ.periodPair).ω₁ +
          ((1 : ℤ) : ℂ) * (uN • τ.periodPair).ω₂ =
          ((uN * orbitScaleUnit q 0 : ℂˣ) : ℂ) * τ'.periodPair.ω₂ := by
        rw [← PeriodPair.smul_ω₂, hbot2, hω1_bot, hω2_bot]; push_cast; ring
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (uN * orbitScaleUnit q 0) h1 h2]
      simp
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m, (N : ℤ) * n, ?_⟩
      rw [hbot1, hbot2, htop1, htop2]; push_cast; ring
    · have h1 : ((1 : ℤ) : ℂ) * (orbitScaleUnit q 0 • (scaleGL N • τ').periodPair).ω₁ +
          ((0 : ℤ) : ℂ) * (orbitScaleUnit q 0 • (scaleGL N • τ').periodPair).ω₂ =
          ((uN * orbitScaleUnit q 0 : ℂˣ) : ℂ) * τ'.periodPair.ω₁ := by
        rw [← PeriodPair.smul_ω₁, hbot1, htop1, htop2]; push_cast; ring
      have h2 : ((0 : ℤ) : ℂ) * (orbitScaleUnit q 0 • (scaleGL N • τ').periodPair).ω₁ +
          ((N : ℤ) : ℂ) * (orbitScaleUnit q 0 • (scaleGL N • τ').periodPair).ω₂ =
          ((uN * orbitScaleUnit q 0 : ℂˣ) : ℂ) * τ'.periodPair.ω₂ := by
        rw [← PeriodPair.smul_ω₂, hbot2, htop1, htop2]; push_cast; ring
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (uN * orbitScaleUnit q 0) h1 h2]
      simp
  · -- `i = b.succ`, `orbitMat q b.succ = shiftMat q b`, `τ' = (τ + b) / q`, `uq = q`
    set τ' : ℍ := toGLReal (natCast_int_ne_zero q) (orbitMat q b.succ) • τ
    have hτ' : (τ' : ℂ) = ((τ : ℂ) + (b : ℂ)) / (q : ℂ) := by
      simp only [τ', orbitMat, Fin.cons_succ]
      exact coe_toGLReal_shiftMat_smul b τ
    have huq : orbitScaleUnit q b.succ = Units.mk0 (q : ℂ) hqC := rfl
    have htop1 : (orbitScaleUnit q b.succ • (scaleGL N • τ').periodPair).ω₁ =
        (zN : ℂ) + (N : ℂ) * (b : ℂ) := by
      rw [huq]
      simp only [PeriodPair.smul_ω₁, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        coe_scaleGL_smul, hτ', zN]
      field_simp [hqC]
    have htop2 : (orbitScaleUnit q b.succ • (scaleGL N • τ').periodPair).ω₂ = (q : ℂ) := by
      rw [huq]; simp
    have hbot1 : ((uN * orbitScaleUnit q b.succ) • τ'.periodPair).ω₁ =
        (zN : ℂ) + (N : ℂ) * (b : ℂ) := by
      rw [huq]
      simp only [PeriodPair.smul_ω₁, Units.val_mul, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
        hτ', uN, zN, coe_scaleGL_smul]
      field_simp [hqC]
    have hbot2 : ((uN * orbitScaleUnit q b.succ) • τ'.periodPair).ω₂ = (N : ℂ) * (q : ℂ) := by
      rw [huq]; simp [uN]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      rw [htop1, htop2]
      refine PeriodPair.mem_lattice.mpr ⟨m, m * ((N : ℤ) * (b : ℤ)) + n * (q : ℤ), ?_⟩
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      push_cast; ring
    · have h1 : ((1 : ℤ) : ℂ) * zN.periodPair.ω₁ +
          (((N : ℤ) * (b : ℤ) : ℤ) : ℂ) * zN.periodPair.ω₂ =
          (orbitScaleUnit q b.succ : ℂ) * (scaleGL N • τ').periodPair.ω₁ := by
        rw [← PeriodPair.smul_ω₁, htop1]; simp
      have h2 : ((0 : ℤ) : ℂ) * zN.periodPair.ω₁ + ((q : ℤ) : ℂ) * zN.periodPair.ω₂ =
          (orbitScaleUnit q b.succ : ℂ) * (scaleGL N • τ').periodPair.ω₂ := by
        rw [← PeriodPair.smul_ω₂, htop2]; simp
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (orbitScaleUnit q b.succ) h1 h2]
      simp
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      rw [hbot1, hbot2]
      refine PeriodPair.mem_lattice.mpr ⟨m, m * (b : ℤ) + n * (q : ℤ), ?_⟩
      rw [hω1_bot, hω2_bot]; push_cast; ring
    · have h1 : ((1 : ℤ) : ℂ) * (uN • τ.periodPair).ω₁ +
          ((b : ℤ) : ℂ) * (uN • τ.periodPair).ω₂ =
          ((uN * orbitScaleUnit q b.succ : ℂˣ) : ℂ) * τ'.periodPair.ω₁ := by
        rw [← PeriodPair.smul_ω₁, hbot1, hω1_bot, hω2_bot]; push_cast; ring
      have h2 : ((0 : ℤ) : ℂ) * (uN • τ.periodPair).ω₁ +
          ((q : ℤ) : ℂ) * (uN • τ.periodPair).ω₂ =
          ((uN * orbitScaleUnit q b.succ : ℂˣ) : ℂ) * τ'.periodPair.ω₂ := by
        rw [← PeriodPair.smul_ω₂, hbot2, hω1_bot, hω2_bot]; push_cast; ring
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (uN * orbitScaleUnit q b.succ) h1 h2]
      simp
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m, (N : ℤ) * n, ?_⟩
      rw [hbot1, hbot2, htop1, htop2]; push_cast; ring
    · have h1 : ((1 : ℤ) : ℂ) * (orbitScaleUnit q b.succ • (scaleGL N • τ').periodPair).ω₁ +
          ((0 : ℤ) : ℂ) * (orbitScaleUnit q b.succ • (scaleGL N • τ').periodPair).ω₂ =
          ((uN * orbitScaleUnit q b.succ : ℂˣ) : ℂ) * τ'.periodPair.ω₁ := by
        rw [← PeriodPair.smul_ω₁, hbot1, htop1, htop2]; push_cast; ring
      have h2 : ((0 : ℤ) : ℂ) * (orbitScaleUnit q b.succ • (scaleGL N • τ').periodPair).ω₁ +
          ((N : ℤ) : ℂ) * (orbitScaleUnit q b.succ • (scaleGL N • τ').periodPair).ω₂ =
          ((uN * orbitScaleUnit q b.succ : ℂˣ) : ℂ) * τ'.periodPair.ω₂ := by
        rw [← PeriodPair.smul_ω₂, hbot2, htop1, htop2]; push_cast; ring
      rw [PeriodPair.relIndex_lattice_smul_eq_natAbs (uN * orbitScaleUnit q b.succ) h1 h2]
      simp

/-- An index-`q` `ℤ`-sublattice of `𝓞 K` (inside `K`) for an inert prime `q` is an invertible
proper `O_q`-fractional ideal. -/
private theorem index_inert_sublattice_one_isProper
    {K : Type} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {q : ℕ} [Fact q.Prime] [NeZero q] (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (S : AddSubgroup K)
    (hS_le : S ≤ ((intAddMulOrder K 1).toSubalgebra.toSubring).toAddSubgroup)
    (hS_idx : S.relIndex ((intAddMulOrder K 1).toSubalgebra.toSubring).toAddSubgroup = q) :
    ∃ I : (intAddMulOrder K q).invertibleProperFractionalIdeals,
      ∀ x : K, x ∈ S ↔
        x ∈ (I : FractionalIdeal (nonZeroDivisors (intAddMulOrder K q).toSubalgebra) K) := by
  have hq : q.Prime := Fact.out
  let O₁ := intAddMulOrder K 1
  let Oq := intAddMulOrder K q
  let O₁_add : AddSubgroup K := O₁.toSubalgebra.toSubring.toAddSubgroup
  have hq_mem : ∀ y ∈ O₁_add, (q : K) * y ∈ S := by
    intro y hy
    have hcard : Nat.card (O₁_add ⧸ S.addSubgroupOf O₁_add) = q := by
      rw [← AddSubgroup.index_eq_card]; exact hS_idx
    have : Finite (O₁_add ⧸ S.addSubgroupOf O₁_add) :=
      Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
    have h0 : q • (QuotientAddGroup.mk (⟨y, hy⟩ : O₁_add) : O₁_add ⧸ S.addSubgroupOf O₁_add) = 0 := by
      rw [← hcard]; exact card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    simpa [AddSubgroup.mem_addSubgroupOf, nsmul_eq_mul] using h0
  let R : Subring K :=
    { carrier := {x : K | ∀ y ∈ S, x * y ∈ S}
      mul_mem' := fun hx hy z hz ↦ by rw [mul_assoc]; exact hx _ (hy z hz)
      one_mem' := fun z hz ↦ by rwa [one_mul]
      add_mem' := fun hx hy z hz ↦ by rw [add_mul]; exact S.add_mem (hx z hz) (hy z hz)
      zero_mem' := fun z _ ↦ by rw [zero_mul]; exact S.zero_mem
      neg_mem' := fun hx z hz ↦ by rw [neg_mul]; exact S.neg_mem (hx z hz) }
  have hOq_le_R : Oq.toSubalgebra.toSubring ≤ R := by
    intro x hx y hy
    obtain ⟨w, hw⟩ := Oq.toRingOfIntegersEquiv.surjective ⟨x, hx⟩
    obtain ⟨a, z, haz⟩ := mem_toRingOfIntegers_intAddMulOrder.mp w.2
    have hxe : x = (a : K) + (q : K) * (z : K) := by
      have h1 : (w.1 : K) = x := congrArg (fun t : Oq.toSubalgebra ↦ (t : K)) hw
      have h2 := congrArg (algebraMap (𝓞 K) K) haz
      rw [map_add, map_mul, map_intCast, map_natCast] at h2
      rw [← h1]
      exact h2
    rw [hxe, add_mul]
    refine S.add_mem (by simpa [zsmul_eq_mul] using S.zsmul_mem hy a) ?_
    have hzO₁ : (z : K) ∈ O₁.toSubalgebra := by
      have hz' : z ∈ O₁.toRingOfIntegers := by
        rw [mem_toRingOfIntegers_intAddMulOrder]; exact ⟨0, z, by simp⟩
      exact (O₁.toRingOfIntegersEquiv ⟨z, hz'⟩).2
    have hzy : (z : K) * y ∈ O₁_add := O₁.toSubalgebra.mul_mem hzO₁ (hS_le hy)
    simpa [mul_assoc] using hq_mem _ hzy
  have hR_le_O₁ : R ≤ O₁.toSubalgebra.toSubring := by
    intro x hx
    have hS_ne : S.toIntSubmodule ≠ ⊥ := by
      intro hbot
      have hqS : (q : K) ∈ S := by
        have h1 : (1 : K) ∈ O₁_add := O₁.toSubalgebra.one_mem
        simpa using hq_mem 1 h1
      have hq0 : (q : K) = 0 := by
        have hm : (q : K) ∈ S.toIntSubmodule := hqS
        rw [hbot] at hm
        exact hm
      exact (Nat.cast_ne_zero.mpr hq.ne_zero) hq0
    have hO₁_fg : (Subalgebra.toSubmodule O₁.toSubalgebra).FG := by
      obtain ⟨b, hb⟩ := O₁.exists_basis_restrictScalars_eq_span
        (O₁.invertible_isProper 1).ne_zero
      have hcarrier : (Subalgebra.toSubmodule O₁.toSubalgebra : Set K) =
          (Submodule.span ℤ (Set.range b) : Set K) := by
        rw [← hb]
        ext z
        change z ∈ O₁.toSubalgebra ↔
          z ∈ (1 : FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K)
        rw [FractionalIdeal.mem_one_iff]
        exact ⟨fun hz ↦ ⟨⟨z, hz⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
      have hmod : Subalgebra.toSubmodule O₁.toSubalgebra = Submodule.span ℤ (Set.range b) :=
        SetLike.coe_injective hcarrier
      rw [hmod]
      exact Submodule.fg_span (Set.finite_range b)
    have hS_fg : S.toIntSubmodule.FG := by
      have : Module.Finite ℤ (Subalgebra.toSubmodule O₁.toSubalgebra) :=
        Module.Finite.iff_fg.mpr hO₁_fg
      let S' : Submodule ℤ (Subalgebra.toSubmodule O₁.toSubalgebra) :=
        S.toIntSubmodule.comap (Submodule.subtype _)
      have hfg' : S'.FG := IsNoetherian.noetherian S'
      have hmap : S'.map (Submodule.subtype _) = S.toIntSubmodule :=
        Submodule.map_comap_eq_self (by
          intro z hz
          exact ⟨⟨z, hS_le hz⟩, rfl⟩)
      rw [← hmap]
      exact hfg'.map _
    have hx_int : IsIntegral ℤ x :=
      isIntegral_of_smul_mem_submodule S.toIntSubmodule hS_ne hS_fg x fun y hy ↦ hx y hy
    let xO : 𝓞 K := ⟨x, hx_int⟩
    have hw : xO ∈ O₁.toRingOfIntegers := by
      dsimp only [O₁]
      rw [mem_toRingOfIntegers_intAddMulOrder]
      exact ⟨0, xO, by simp⟩
    exact (O₁.toRingOfIntegersEquiv ⟨xO, hw⟩).2
  -- `[O₁ : O_q] = q` is prime, so `R = O₁` or `R = O_q`.
  have hidx_O : Oq.toSubalgebra.toSubring.toAddSubgroup.relIndex O₁_add = q := by
    let emb : 𝓞 K →+ K := (algebraMap (𝓞 K) K).toAddMonoidHom
    have h1 : Oq.toSubalgebra.toSubring.toAddSubgroup =
        (Subalgebra.toSubmodule Oq.toRingOfIntegers).toAddSubgroup.map emb := by
      ext z
      simp only [Subring.mem_toAddSubgroup, Subalgebra.mem_toSubring, AddSubgroup.mem_map,
        Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, emb]
      constructor
      · intro hz
        obtain ⟨w, hw⟩ := Oq.toRingOfIntegersEquiv.surjective ⟨z, hz⟩
        exact ⟨w.1, w.2, congrArg Subtype.val hw⟩
      · rintro ⟨w, hw, rfl⟩
        exact hw
    have h2 : O₁_add = (Subalgebra.toSubmodule O₁.toRingOfIntegers).toAddSubgroup.map emb := by
      ext z
      simp only [O₁_add, Subring.mem_toAddSubgroup, Subalgebra.mem_toSubring, AddSubgroup.mem_map,
        Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, emb]
      constructor
      · intro hz
        obtain ⟨w, hw⟩ := O₁.toRingOfIntegersEquiv.surjective ⟨z, hz⟩
        exact ⟨w.1, w.2, congrArg Subtype.val hw⟩
      · rintro ⟨w, hw, rfl⟩
        exact hw
    rw [h1, h2, AddSubgroup.relIndex_map_map_of_injective _ _ RingOfIntegers.coe_injective]
    have hle_B : (Subalgebra.toSubmodule Oq.toRingOfIntegers).toAddSubgroup ≤
        (Subalgebra.toSubmodule O₁.toRingOfIntegers).toAddSubgroup :=
      toRingOfIntegers_le_toRingOfIntegers_iff.mpr
        ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr (one_dvd q))
    have hmul := AddSubgroup.relIndex_mul_index hle_B
    have hi1 : (Subalgebra.toSubmodule Oq.toRingOfIntegers).toAddSubgroup.index = q := by
      rw [← index_eq_addSubgroup_index, index_intAddMulOrder, hK, pow_one]
    have hi2 : (Subalgebra.toSubmodule O₁.toRingOfIntegers).toAddSubgroup.index = 1 := by
      rw [← index_eq_addSubgroup_index, index_intAddMulOrder, hK, pow_one]
    rw [hi1, hi2, mul_one] at hmul
    exact hmul
  have hR_eq_Oq : R = Oq.toSubalgebra.toSubring := by
    have hmul_R := AddSubgroup.relIndex_mul_relIndex
      Oq.toSubalgebra.toSubring.toAddSubgroup R.toAddSubgroup O₁_add hOq_le_R hR_le_O₁
    rw [hidx_O] at hmul_R
    rcases (Nat.dvd_prime hq).mp ⟨R.toAddSubgroup.relIndex O₁_add, hmul_R.symm⟩ with h1 | hq'
    · exact (Subring.toAddSubgroup_injective
        (le_antisymm hOq_le_R (AddSubgroup.relIndex_eq_one.mp h1))).symm
    · exfalso
      rw [hq'] at hmul_R
      have h1 : R.toAddSubgroup.relIndex O₁_add = 1 :=
        Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using hmul_R)
      have hR_O₁ : R = O₁.toSubalgebra.toSubring :=
        Subring.toAddSubgroup_injective (le_antisymm hR_le_O₁ (AddSubgroup.relIndex_eq_one.mp h1))
      -- Then `S` corresponds to an ideal `M` of `𝓞 K` with `(q) ≤ M` and `absNorm M = q`.
      let M : Ideal (𝓞 K) :=
        { carrier := {w : 𝓞 K | algebraMap (𝓞 K) K w ∈ S}
          add_mem' := fun ha hb ↦ by
            change algebraMap (𝓞 K) K (_ + _) ∈ S
            rw [map_add]; exact S.add_mem ha hb
          zero_mem' := by
            change algebraMap (𝓞 K) K 0 ∈ S
            rw [map_zero]; exact S.zero_mem
          smul_mem' := fun c _ hx ↦ by
            change algebraMap (𝓞 K) K (c * _) ∈ S
            rw [map_mul]
            have hcO₁ : algebraMap (𝓞 K) K c ∈ O₁.toSubalgebra := by
              have hc' : c ∈ O₁.toRingOfIntegers := by
                dsimp only [O₁]
                rw [mem_toRingOfIntegers_intAddMulOrder]; exact ⟨0, c, by simp⟩
              exact (O₁.toRingOfIntegersEquiv ⟨c, hc'⟩).2
            have hcR : algebraMap (𝓞 K) K c ∈ R := hR_O₁ ▸ hcO₁
            exact hcR _ hx }
      have hq_le_M : Ideal.span {(q : 𝓞 K)} ≤ M := by
        rw [Ideal.span_singleton_le_iff_mem]
        change algebraMap (𝓞 K) K (q : 𝓞 K) ∈ S
        rw [map_natCast]
        simpa using hq_mem 1 O₁.toSubalgebra.one_mem
      have hM_idx : M.toAddSubgroup.index = q := by
        let emb : 𝓞 K →+ K := (algebraMap (𝓞 K) K).toAddMonoidHom
        have hMmap : M.toAddSubgroup.map emb = S := by
          ext z
          simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, emb]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact hw
          · intro hz
            have hz1 : z ∈ O₁.toSubalgebra := hS_le hz
            obtain ⟨w, hw⟩ := O₁.toRingOfIntegersEquiv.surjective ⟨z, hz1⟩
            have hwz : algebraMap (𝓞 K) K w.1 = z := congrArg Subtype.val hw
            exact ⟨w.1, show algebraMap (𝓞 K) K w.1 ∈ S from hwz.symm ▸ hz, hwz⟩
        have htopmap : (⊤ : AddSubgroup (𝓞 K)).map emb = O₁_add := by
          ext z
          simp only [AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, emb]
          change (∃ w : 𝓞 K, algebraMap (𝓞 K) K w = z) ↔ z ∈ O₁.toSubalgebra
          constructor
          · rintro ⟨w, rfl⟩
            have hw : w ∈ O₁.toRingOfIntegers := by
              dsimp only [O₁]
              rw [mem_toRingOfIntegers_intAddMulOrder]; exact ⟨0, w, by simp⟩
            exact (O₁.toRingOfIntegersEquiv ⟨w, hw⟩).2
          · intro hz
            obtain ⟨w, hw⟩ := O₁.toRingOfIntegersEquiv.surjective ⟨z, hz⟩
            exact ⟨w.1, congrArg Subtype.val hw⟩
        rw [← AddSubgroup.relIndex_top_right,
          ← AddSubgroup.relIndex_map_map_of_injective M.toAddSubgroup (⊤ : AddSubgroup (𝓞 K))
            (show Function.Injective emb from RingOfIntegers.coe_injective),
          hMmap, htopmap]
        exact hS_idx
      have hne_bot : Ideal.span {(q : 𝓞 K)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hq.ne_zero
      have hmax : (Ideal.span {(q : 𝓞 K)}).IsMaximal := hinert.isMaximal hne_bot
      by_cases htop : M = ⊤
      · have h1 : M.toAddSubgroup.index = 1 := by
          rw [htop, Submodule.top_toAddSubgroup, AddSubgroup.index_top]
        exact hq.ne_one (hM_idx.symm.trans h1)
      · have heq := hmax.eq_of_le htop hq_le_M
        have hnorm : Ideal.absNorm M = q := by
          rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
          change Nat.card (𝓞 K ⧸ M.toAddSubgroup) = q
          rw [← AddSubgroup.index_eq_card]
          exact hM_idx
        have hnorm_q : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ 2 := by
          rw [Ideal.absNorm_span_singleton]
          have hcast : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
          rw [hcast, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis K),
            ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hK]
          simp [Int.natAbs_pow]
        rw [← heq, hnorm_q] at hnorm
        nlinarith [hq.two_le]
  -- Package `S` as an invertible proper `O_q`-fractional ideal.
  let S_mod : Submodule Oq.toSubalgebra K :=
    { carrier := S
      add_mem' := fun ha hb ↦ S.add_mem ha hb
      zero_mem' := S.zero_mem
      smul_mem' := fun a _ hx ↦ (hOq_le_R a.2) _ hx }
  have hS_frac : IsFractional (nonZeroDivisors Oq.toSubalgebra) S_mod := by
    let qO : Oq.toSubalgebra := (q : Oq.toSubalgebra)
    have hqO_ne : qO ≠ 0 := by
      intro h0
      exact (Nat.cast_ne_zero.mpr hq.ne_zero) (congrArg Subtype.val h0)
    refine ⟨qO, mem_nonZeroDivisors_of_ne_zero hqO_ne, fun b hb ↦ ?_⟩
    have hb1 : b ∈ O₁.toSubalgebra := hS_le hb
    obtain ⟨w, hw⟩ := O₁.toRingOfIntegersEquiv.surjective ⟨b, hb1⟩
    have hqb : (q : 𝓞 K) * w.1 ∈ Oq.toRingOfIntegers := by
      rw [mem_toRingOfIntegers_intAddMulOrder]
      exact ⟨0, w.1, by simp⟩
    refine ⟨Oq.toRingOfIntegersEquiv ⟨(q : 𝓞 K) * w.1, hqb⟩, ?_⟩
    change algebraMap (𝓞 K) K ((q : 𝓞 K) * w.1) = (q : K) * b
    rw [map_mul, map_natCast]
    exact congrArg ((q : K) * ·) (congrArg Subtype.val hw)
  let F_S : FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K := ⟨S_mod, hS_frac⟩
  have hFS_proper : Oq.IsProperFractionalIdeal F_S := by
    rw [Oq.isProperFractionalIdeal_def]
    ext x
    rw [Oq.mem_multiplierRing_iff]
    change (∀ y ∈ S, x * y ∈ S) ↔ x ∈ Oq.toSubalgebra
    change x ∈ R ↔ x ∈ Oq.toSubalgebra.toSubring
    rw [hR_eq_Oq]
  have hFS_unit : IsUnit F_S := IsProperFractionalIdeal.isUnit_of_finrank_eq_two hK hFS_proper
  exact ⟨hFS_unit.unit, fun x ↦ by rw [hFS_unit.unit_spec]; rfl⟩

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {B : ModularBridge N W} {ε : ℤ} {F : B.FrickeRelation ε}
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2)

/-- **Level-free conductor-1 Hecke-orbit theorem**: for any prime `q ≠ N` inert in `K` and any
primitive representative `A ∈ primitiveReps q`, the point `A • base.τ₁` is a Heegner point of
conductor `q` for some class `c' ∈ Pic(O_q)`. -/
theorem hecke_orbit_isHeegnerPoint_one (base : HeegnerBaseOne B F K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {q : ℕ} [Fact q.Prime] [NeZero q]
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNq : ¬ N ∣ q)
    {A : FixedDetMatrix (Fin 2) ℤ (q : ℤ)} (hA : A ∈ primitiveReps (q : ℤ)) :
    ∃ c' : Pic (intAddMulOrder K q),
      IsHeegnerPoint hK ψ base.H q hNq c'
        (toGLReal (natCast_int_ne_zero q) A • base.τ₁) := by
  classical
  have hN : N.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hA' : A ∈ Finset.univ.image (orbitMat q) := by
    rw [← primitiveReps_eq_image_orbitMat hq]; exact hA
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA'
  set uN : ℂˣ := Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hN.ne_zero)
  set uq : ℂˣ := orbitScaleUnit q i
  set τ' : ℍ := toGLReal (natCast_int_ne_zero q) (orbitMat q i) • base.τ₁
  set L_top : PeriodPair := uq • (scaleGL N • τ').periodPair
  set L_bot : PeriodPair := (uN * uq) • τ'.periodPair
  obtain ⟨htop_sub, htop_idx, hbot_sub_base, _, hbot_sub_top, hbot_idx_top⟩ :=
    heckeLat_sub_and_index_general (N := N) (q := q) base.τ₁ i
  -- Pull back `L_top` and `L_bot` to `AddSubgroup K`.
  let S_top : AddSubgroup K := L_top.lattice.toAddSubgroup.comap base.ιK.toAddMonoidHom
  let S_bot : AddSubgroup K := L_bot.lattice.toAddSubgroup.comap base.ιK.toAddMonoidHom
  let O₁ := intAddMulOrder K 1
  let Oq := intAddMulOrder K q
  let O₁_add : AddSubgroup K := O₁.toSubalgebra.toSubring.toAddSubgroup
  let H_add : AddSubgroup K := base.H.𝔫'.toAddSubgroup.map (algebraMap (𝓞 K) K).toAddMonoidHom
  have hO₁_set : (O₁_add : Set K) = Set.range (algebraMap (𝓞 K) K) := by
    ext x
    change x ∈ O₁.toSubalgebra ↔ x ∈ Set.range (algebraMap (𝓞 K) K)
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := O₁.toRingOfIntegersEquiv.surjective ⟨x, hx⟩
      exact ⟨w.1, congrArg Subtype.val hw⟩
    · rintro ⟨w, rfl⟩
      have hw : w ∈ O₁.toRingOfIntegers := by
        rw [mem_toRingOfIntegers_intAddMulOrder]; exact ⟨0, w, by simp⟩
      exact (O₁.toRingOfIntegersEquiv ⟨w, hw⟩).2
  have hH_set : (H_add : Set K) = algebraMap (𝓞 K) K '' (base.H.𝔫' : Set (𝓞 K)) := rfl
  have hStop_im : (L_top.lattice : Set ℂ) = base.ιK '' (S_top : Set K) := by
    ext z; constructor
    · intro hz
      have hz0 : z ∈ ((scaleGL N • base.τ₁).periodPair.lattice : Set ℂ) := htop_sub hz
      rw [base.hlat_top] at hz0
      obtain ⟨x, _, rfl⟩ := hz0
      exact ⟨x, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  have hSbot_im : (L_bot.lattice : Set ℂ) = base.ιK '' (S_bot : Set K) := by
    ext z; constructor
    · intro hz
      have hz0 : z ∈ ((uN • base.τ₁.periodPair).lattice : Set ℂ) := hbot_sub_base hz
      rw [base.hlat_bot] at hz0
      obtain ⟨x, _, rfl⟩ := hz0
      exact ⟨x, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  have hStop_le_O₁ : S_top ≤ O₁_add := fun x hx ↦ by
    have hz : base.ιK x ∈ ((scaleGL N • base.τ₁).periodPair.lattice : Set ℂ) := htop_sub hx
    rw [base.hlat_top, ← hO₁_set] at hz
    obtain ⟨y, hy, hyx⟩ := hz
    rwa [← base.ιK.injective hyx]
  have hSbot_le_H : S_bot ≤ H_add := fun x hx ↦ by
    have hz : base.ιK x ∈ ((uN • base.τ₁.periodPair).lattice : Set ℂ) := hbot_sub_base hx
    rw [base.hlat_bot, ← hH_set] at hz
    obtain ⟨y, hy, hyx⟩ := hz
    rwa [← base.ιK.injective hyx]
  have hSbot_le_Stop : S_bot ≤ S_top := fun _ hx ↦ hbot_sub_top hx
  have hStop_idx : S_top.relIndex O₁_add = q := by
    have h1 : S_top.map base.ιK.toAddMonoidHom = L_top.lattice.toAddSubgroup := by
      ext z; change z ∈ base.ιK '' (S_top : Set K) ↔ z ∈ (L_top.lattice : Set ℂ)
      rw [hStop_im]
    have h2 : O₁_add.map base.ιK.toAddMonoidHom = (scaleGL N • base.τ₁).periodPair.lattice.toAddSubgroup := by
      ext z; change z ∈ base.ιK '' (O₁_add : Set K) ↔ z ∈ ((scaleGL N • base.τ₁).periodPair.lattice : Set ℂ)
      rw [hO₁_set, base.hlat_top]
    rw [← AddSubgroup.relIndex_map_map_of_injective _ _
      (show Function.Injective base.ιK.toAddMonoidHom from base.ιK.injective), h1, h2]
    exact htop_idx
  have hSbot_idx_Stop : S_bot.relIndex S_top = N := by
    have h1 : S_bot.map base.ιK.toAddMonoidHom = L_bot.lattice.toAddSubgroup := by
      ext z; change z ∈ base.ιK '' (S_bot : Set K) ↔ z ∈ (L_bot.lattice : Set ℂ)
      rw [hSbot_im]
    have h2 : S_top.map base.ιK.toAddMonoidHom = L_top.lattice.toAddSubgroup := by
      ext z; change z ∈ base.ιK '' (S_top : Set K) ↔ z ∈ (L_top.lattice : Set ℂ)
      rw [hStop_im]
    rw [← AddSubgroup.relIndex_map_map_of_injective _ _
      (show Function.Injective base.ιK.toAddMonoidHom from base.ιK.injective), h1, h2]
    exact hbot_idx_top
  -- Step 3: `S_top` is an invertible proper `O_q`-fractional ideal `I`.
  obtain ⟨I, hI_mem⟩ := index_inert_sublattice_one_isProper hK hinert S_top hStop_le_O₁ hStop_idx
  -- Step 4: `S_bot = S_top ⊓ H_add`.
  have hq_mem_Stop : (q : K) ∈ S_top := by
    have hcard : Nat.card (O₁_add ⧸ S_top.addSubgroupOf O₁_add) = q := by
      rw [← AddSubgroup.index_eq_card]; exact hStop_idx
    have : Finite (O₁_add ⧸ S_top.addSubgroupOf O₁_add) :=
      Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
    have h0 : q • (QuotientAddGroup.mk (⟨(1 : K), O₁.toSubalgebra.one_mem⟩ : O₁_add) :
        O₁_add ⧸ S_top.addSubgroupOf O₁_add) = 0 := by
      rw [← hcard]; exact card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    simpa [AddSubgroup.mem_addSubgroupOf, nsmul_eq_mul] using h0
  have hcop_Nq : IsCoprime (N : ℤ) (q : ℤ) :=
    (Nat.prime_iff_prime_int.mp hN).coprime_iff_not_dvd.mpr (by exact_mod_cast hNq)
  have hN_mem_H : (N : 𝓞 K) ∈ base.H.𝔫' := by
    have := Ideal.absNorm_mem base.H.𝔫'
    rwa [base.H.absNorm_𝔫'] at this
  have hq_not_mem_H : (q : K) ∉ H_add := by
    intro hmem
    obtain ⟨w, hw, hwq⟩ := hmem
    have hweq : w = (q : 𝓞 K) := RingOfIntegers.coe_injective (by simpa using hwq)
    subst hweq
    obtain ⟨a, b, hab⟩ := hcop_Nq
    have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * (N : 𝓞 K) + (b : 𝓞 K) * (q : 𝓞 K) := by
      exact_mod_cast hab.symm
    have h1H : (1 : 𝓞 K) ∈ base.H.𝔫' := by
      rw [h1]
      exact base.H.𝔫'.add_mem (base.H.𝔫'.mul_mem_left _ hN_mem_H) (base.H.𝔫'.mul_mem_left _ hw)
    have htop : base.H.𝔫' = ⊤ := (Ideal.eq_top_iff_one _).mpr h1H
    have habs := base.H.absNorm_𝔫'
    rw [htop, Ideal.absNorm_top] at habs
    exact hN.ne_one habs.symm
  have hSbot_eq_inf : S_bot = S_top ⊓ H_add := by
    have hle1 : S_bot ≤ S_top ⊓ H_add := le_inf hSbot_le_Stop hSbot_le_H
    have hle2 : S_top ⊓ H_add ≤ S_top := inf_le_left
    have hmul_idx := AddSubgroup.relIndex_mul_relIndex S_bot (S_top ⊓ H_add) S_top hle1 hle2
    rw [hSbot_idx_Stop] at hmul_idx
    rcases (Nat.dvd_prime hN).mp ⟨(S_top ⊓ H_add).relIndex S_top, hmul_idx.symm⟩ with h1 | hN'
    · exact le_antisymm hle1 (AddSubgroup.relIndex_eq_one.mp h1)
    · exfalso
      rw [hN'] at hmul_idx
      have h1 : (S_top ⊓ H_add).relIndex S_top = 1 :=
        Nat.eq_of_mul_eq_mul_left hN.pos (by simpa using hmul_idx)
      have heq : S_top ⊓ H_add = S_top := le_antisymm hle2 (AddSubgroup.relIndex_eq_one.mp h1)
      have hq_inf : (q : K) ∈ S_top ⊓ H_add := heq.symm ▸ hq_mem_Stop
      exact hq_not_mem_H hq_inf.2
  -- Step 5: Coprime ideals `I'_int` and `J_int = q * I` in `O_q` give `S_bot = I' * I`.
  let I' : Oq.invertibleProperFractionalIdeals :=
    Oq.integralIdealsAwayConductorToInvertible
      (Oq.integralIdealsAwayConductorEquiv.symm (base.H.primeTo' hK q hNq))
  let I'_int : Ideal Oq.toSubalgebra :=
    ((base.H.𝔫'.comap Oq.toRingOfIntegers.val).map Oq.toRingOfIntegersEquiv.toRingHom)
  have hI'_coe :
      (I' : FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) =
        (I'_int : FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) := by
    rw [Oq.coe_integralIdealsAwayConductorToInvertible_apply]
    rfl
  let J_frac : FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K :=
    FractionalIdeal.spanSingleton (nonZeroDivisors Oq.toSubalgebra) (q : K) *
      (I : FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K)
  have hJ_le_one : J_frac ≤ 1 := by
    intro x hx
    rw [FractionalIdeal.mem_singleton_mul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyO₁ : y ∈ O₁.toSubalgebra := hStop_le_O₁ ((hI_mem y).mpr hy)
    obtain ⟨w, hw⟩ := O₁.toRingOfIntegersEquiv.surjective ⟨y, hyO₁⟩
    have hqw : (q : 𝓞 K) * w.1 ∈ Oq.toRingOfIntegers := by
      rw [mem_toRingOfIntegers_intAddMulOrder]; exact ⟨0, w.1, by simp⟩
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨Oq.toRingOfIntegersEquiv ⟨(q : 𝓞 K) * w.1, hqw⟩, ?_⟩
    change algebraMap (𝓞 K) K ((q : 𝓞 K) * w.1) = (q : K) * y
    rw [map_mul, map_natCast]
    exact congrArg ((q : K) * ·) (congrArg Subtype.val hw)
  let J_int : Ideal Oq.toSubalgebra :=
    { carrier := {a : Oq.toSubalgebra | (a : K) ∈ J_frac}
      add_mem' := fun ha hb ↦ J_frac.val.add_mem ha hb
      zero_mem' := J_frac.val.zero_mem
      smul_mem' := fun c _ hx ↦ J_frac.val.smul_mem c hx }
  have hJ_coe : (J_int : FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) = J_frac := by
    apply FractionalIdeal.ext
    intro x
    rw [FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp (hJ_le_one hx)
      exact ⟨a, hx, rfl⟩
  have hN_mem_I' : (N : Oq.toSubalgebra) ∈ I'_int := by
    dsimp only [I'_int]
    rw [Ideal.mem_map_iff_of_surjective Oq.toRingOfIntegersEquiv.toRingHom
      Oq.toRingOfIntegersEquiv.surjective]
    refine ⟨(N : Oq.toRingOfIntegers), ?_, map_natCast _ N⟩
    change (N : 𝓞 K) ∈ base.H.𝔫'
    exact hN_mem_H
  have hq2_mem_J : ((q : Oq.toSubalgebra) ^ 2) ∈ J_int := by
    change (((q : Oq.toSubalgebra) ^ 2 : Oq.toSubalgebra) : K) ∈ J_frac
    rw [FractionalIdeal.mem_singleton_mul]
    refine ⟨(q : K), (hI_mem (q : K)).mp hq_mem_Stop, ?_⟩
    push_cast; ring
  have hcop_ideals : IsCoprime I'_int J_int := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have hcop2 : IsCoprime (N : ℤ) ((q : ℤ) ^ 2) := hcop_Nq.pow_right
    obtain ⟨u, v, huv⟩ := hcop2
    have h1 : (1 : Oq.toSubalgebra) =
        (u : Oq.toSubalgebra) * (N : Oq.toSubalgebra) +
          (v : Oq.toSubalgebra) * (q : Oq.toSubalgebra) ^ 2 := by
      exact_mod_cast huv.symm
    rw [h1]
    exact Submodule.add_mem_sup (I'_int.mul_mem_left _ hN_mem_I') (J_int.mul_mem_left _ hq2_mem_J)
  have hmul_eq_inf : I'_int * J_int = I'_int ⊓ J_int :=
    Ideal.mul_eq_inf_of_isCoprime hcop_ideals
  have hI'_int_iff : ∀ a : Oq.toSubalgebra, a ∈ I'_int ↔ (a : K) ∈ H_add := by
    intro a
    dsimp only [I'_int]
    rw [Ideal.mem_map_iff_of_surjective Oq.toRingOfIntegersEquiv.toRingHom
      Oq.toRingOfIntegersEquiv.surjective]
    constructor
    · rintro ⟨w, hw, hwa⟩
      refine ⟨w.1, hw, ?_⟩
      exact congrArg (fun t : Oq.toSubalgebra ↦ (t : K)) hwa
    · rintro ⟨w, hw, hwa⟩
      obtain ⟨u, hu⟩ := Oq.toRingOfIntegersEquiv.surjective a
      have huw : u.1 = w := RingOfIntegers.coe_injective (by
        have h1 : (u.1 : K) = (a : K) := congrArg (fun t : Oq.toSubalgebra ↦ (t : K)) hu
        exact h1.trans hwa.symm)
      refine ⟨u, show u.1 ∈ base.H.𝔫' from huw.symm ▸ hw, hu⟩
  have hSbot_eq_mul : ∀ x : K, x ∈ S_bot ↔
      x ∈ ((I' * I : Oq.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) := by
    intro x
    have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hq_iff :
        x ∈ ((I' * I : Oq.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) ↔
        (q : K) * x ∈ ((I'_int ⊓ J_int : Ideal Oq.toSubalgebra) :
          FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) := by
      rw [← hmul_eq_inf, FractionalIdeal.coeIdeal_mul, hJ_coe, ← hI'_coe]
      have hcomm : (I' : FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) * J_frac =
          FractionalIdeal.spanSingleton (nonZeroDivisors Oq.toSubalgebra) (q : K) *
            ((I' * I : Oq.invertibleProperFractionalIdeals) :
              FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) := by
        simp only [J_frac, Units.val_mul]
        ring
      rw [hcomm, FractionalIdeal.mem_singleton_mul]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ mul_left_cancel₀ hqK hyx ▸ hy⟩
    rw [hq_iff, FractionalIdeal.mem_coeIdeal, hSbot_eq_inf]
    constructor
    · rintro ⟨hx_top, hx_H⟩
      have hqx_J : (q : K) * x ∈ J_frac :=
        FractionalIdeal.mem_singleton_mul.mpr ⟨x, (hI_mem x).mp hx_top, rfl⟩
      obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp (hJ_le_one hqx_J)
      have ha_eq : (a : K) = (q : K) * x := ha
      have ha_J : a ∈ J_int := show (a : K) ∈ J_frac from ha_eq.symm ▸ hqx_J
      have ha_H : (a : K) ∈ H_add := by
        obtain ⟨w, hw, hwx⟩ := hx_H
        refine ⟨(q : 𝓞 K) * w, base.H.𝔫'.mul_mem_left _ hw, ?_⟩
        change algebraMap (𝓞 K) K ((q : 𝓞 K) * w) = (a : K)
        rw [map_mul, map_natCast, ha_eq]
        exact congrArg ((q : K) * ·) hwx
      exact ⟨a, ⟨(hI'_int_iff a).mpr ha_H, ha_J⟩, ha_eq⟩
    · rintro ⟨a, ⟨ha_I', ha_J⟩, ha_eq⟩
      have hqx_J : (q : K) * x ∈ J_frac := ha_eq ▸ ha_J
      obtain ⟨y, hy, hyx⟩ := FractionalIdeal.mem_singleton_mul.mp hqx_J
      have hxy : x = y := mul_left_cancel₀ hqK hyx
      subst hxy
      have hx_top : x ∈ S_top := (hI_mem x).mpr hy
      refine ⟨hx_top, ?_⟩
      have hqx_H : (q : K) * x ∈ H_add := ha_eq ▸ (hI'_int_iff a).mp ha_I'
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := hqx_H
      have hy_O₁ : x ∈ O₁_add := hStop_le_O₁ hx_top
      rw [← SetLike.mem_coe, hO₁_set] at hy_O₁
      obtain ⟨w, rfl⟩ := hy_O₁
      have hw₁_w : w₁ = (q : 𝓞 K) * w := RingOfIntegers.coe_injective (by
        rw [map_mul, map_natCast]; exact hw₁_eq)
      obtain ⟨u, v, huv⟩ := hcop_Nq
      have hw_split : w = (u : 𝓞 K) * w * (N : 𝓞 K) + (v : 𝓞 K) * w₁ := by
        have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * (N : 𝓞 K) + (v : 𝓞 K) * (q : 𝓞 K) := by
          exact_mod_cast huv.symm
        calc w = 1 * w := (one_mul w).symm
          _ = ((u : 𝓞 K) * (N : 𝓞 K) + (v : 𝓞 K) * (q : 𝓞 K)) * w := by rw [h1]
          _ = (u : 𝓞 K) * w * (N : 𝓞 K) + (v : 𝓞 K) * ((q : 𝓞 K) * w) := by ring
          _ = (u : 𝓞 K) * w * (N : 𝓞 K) + (v : 𝓞 K) * w₁ := by rw [hw₁_w]
      refine ⟨w, ?_, rfl⟩
      rw [hw_split]
      exact base.H.𝔫'.add_mem (base.H.𝔫'.mul_mem_left _ hN_mem_H) (base.H.𝔫'.mul_mem_left _ hw₁)
  -- Step 6: Evaluate `j(τ')` and `j(N τ')` via `jPicOfEmbedding_mkPic_eq`.
  have hlat_top' :
      ((uq • (scaleGL N • τ').periodPair).lattice : Set ℂ) =
        base.ιK '' (I : FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) := by
    rw [hStop_im]; congr 1; ext x; exact hI_mem x
  have hlat_bot' :
      (((uN * uq) • τ'.periodPair).lattice : Set ℂ) =
        base.ιK '' ((I' * I : Oq.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors Oq.toSubalgebra) K) := by
    rw [hSbot_im]; congr 1; ext x; exact hSbot_eq_mul x
  have hjN' : jN N τ' = jPic K hK ψ q (Oq.mkPic I) :=
    j_eq_jPic_of_homothetic hK hψ q I (scaleGL N • τ') uq hlat_top'
  have hj' : TauCeti.ModularForm.j τ' = jPic K hK ψ q (base.H.cls' hK q hNq * Oq.mkPic I) := by
    have h := j_eq_jPic_of_homothetic hK hψ q (I' * I) τ' (uN * uq) hlat_bot'
    rwa [map_mul] at h
  refine ⟨base.H.cls' hK q hNq * Oq.mkPic I, hj', ?_⟩
  rw [hjN', ← mul_assoc, base.H.cls_mul_cls' hK q base.hmul hNq, one_mul]

/-- **Conductor-1 Hecke sum equals the sum over `Pic(O_q)`**: for any inert prime `q ≠ N` and any
monoid-valued function `Φ` depending only on the Heegner class at conductor `q`, the Hecke sum at
`base.τ₁` equals the sum over all `c' ∈ Pic(O_q)`. -/
theorem sum_hecke_one_eq_sum_heegnerTau (base : HeegnerBaseOne B F K hK)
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
        Φ (heegnerTau hK ψ base.H q hNq c') := by
  classical
  have hq : q.Prime := Fact.out
  have hq0 : (q : ℤ) ≠ 0 := natCast_int_ne_zero q
  have hker := natCard_ker_mapPic_of_inert hK 1 hq.not_dvd_one hinert (Or.inr base.hdiscr)
  have hex : ∀ A : FixedDetMatrix (Fin 2) ℤ (q : ℤ), A ∈ primitiveReps (q : ℤ) →
      ∃ c' : Pic (intAddMulOrder K q),
        IsHeegnerPoint hK ψ base.H q hNq c' (toGLReal hq0 A • base.τ₁) :=
    fun A hA ↦ hecke_orbit_isHeegnerPoint_one hK base ψ hψ hinert hNq hA
  set g : FixedDetMatrix (Fin 2) ℤ (q : ℤ) → Pic (intAddMulOrder K q) := fun A ↦
    if hA : A ∈ primitiveReps (q : ℤ) then (hex A hA).choose else 1 with hg
  have hgspec : ∀ A (hA : A ∈ primitiveReps (q : ℤ)),
      IsHeegnerPoint hK ψ base.H q hNq (g A) (toGLReal hq0 A • base.τ₁) := fun A hA ↦ by
    simp only [hg, hA, ↓reduceDIte]
    exact (hex A hA).choose_spec
  have hnodup : ((primitiveReps (q : ℤ)).val.map fun A ↦
      TauCeti.ModularForm.j (toGLReal hq0 A • base.τ₁)).Nodup := by
    have h := (nodup_roots_modularPolyAt_jPic hK ψ 1 (p := q) 1 ∅ (by simp)
      (by rw [hker]; simp)).1
    rw [← j_tau1_eq_jPic_one hK base ψ hψ, modularPolyAt_j hq, roots_cyclicIsogenyPolynomial] at h
    exact h
  have hinj : Set.InjOn g (primitiveReps (q : ℤ)) := by
    intro A hA B hB hAB
    refine Multiset.inj_on_of_nodup_map hnodup A hA B hB ?_
    rw [(hgspec A hA).1, (hgspec B hB).1, hAB]
  have himg : (primitiveReps (q : ℤ)).image g = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, card_primitiveReps hq, ← Nat.card_eq_fintype_card,
      natCard_pic_of_inert_baseOne hK base hinert]
  rw [← himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  exact hΦ (g A) _ _ (hgspec A hA) (heegnerTau_spec hK ψ base.H q hNq (g A))

/-- **Trivial-class Hecke lift at conductor `1`**: for any inert prime `q ≠ N`, there exists
`A ∈ primitiveReps q` such that `A • base.τ₁` is a Heegner point for the trivial class
`1 ∈ Pic(O_q)`. -/
theorem exists_primitiveRep_isHeegnerPoint_one_base (base : HeegnerBaseOne B F K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {q : ℕ} [Fact q.Prime] [NeZero q]
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNq : ¬ N ∣ q) :
    ∃ A ∈ primitiveReps (q : ℤ),
      IsHeegnerPoint hK ψ base.H q hNq 1 (toGLReal (natCast_int_ne_zero q) A • base.τ₁) := by
  classical
  let _ : Fintype (Pic (intAddMulOrder K q)) := Fintype.ofFinite _
  have hq : q.Prime := Fact.out
  have hq0 : (q : ℤ) ≠ 0 := natCast_int_ne_zero q
  have hker := natCard_ker_mapPic_of_inert hK 1 hq.not_dvd_one hinert (Or.inr base.hdiscr)
  have hex : ∀ A : FixedDetMatrix (Fin 2) ℤ (q : ℤ), A ∈ primitiveReps (q : ℤ) →
      ∃ c' : Pic (intAddMulOrder K q),
        IsHeegnerPoint hK ψ base.H q hNq c' (toGLReal hq0 A • base.τ₁) :=
    fun A hA ↦ hecke_orbit_isHeegnerPoint_one hK base ψ hψ hinert hNq hA
  let g : FixedDetMatrix (Fin 2) ℤ (q : ℤ) → Pic (intAddMulOrder K q) := fun A ↦
    if hA : A ∈ primitiveReps (q : ℤ) then (hex A hA).choose else 1
  have hgspec : ∀ A (hA : A ∈ primitiveReps (q : ℤ)),
      IsHeegnerPoint hK ψ base.H q hNq (g A) (toGLReal hq0 A • base.τ₁) := fun A hA ↦ by
    simp only [g, hA, ↓reduceDIte]
    exact (hex A hA).choose_spec
  have hnodup : ((primitiveReps (q : ℤ)).val.map fun A ↦
      TauCeti.ModularForm.j (toGLReal hq0 A • base.τ₁)).Nodup := by
    have h := (nodup_roots_modularPolyAt_jPic hK ψ 1 (p := q) 1 ∅ (by simp)
      (by rw [hker]; simp)).1
    rw [← j_tau1_eq_jPic_one hK base ψ hψ, modularPolyAt_j hq, roots_cyclicIsogenyPolynomial] at h
    exact h
  have hinj : Set.InjOn g (primitiveReps (q : ℤ)) := by
    intro A hA B hB hAB
    refine Multiset.inj_on_of_nodup_map hnodup A hA B hB ?_
    rw [(hgspec A hA).1, (hgspec B hB).1, hAB]
  have himg : (primitiveReps (q : ℤ)).image g = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, card_primitiveReps hq, ← Nat.card_eq_fintype_card,
      natCard_pic_of_inert_baseOne hK base hinert]
  have h1_mem : (1 : Pic (intAddMulOrder K q)) ∈ (primitiveReps (q : ℤ)).image g := by
    rw [himg]; exact Finset.mem_univ 1
  obtain ⟨A, hA, hgA⟩ := Finset.mem_image.mp h1_mem
  exact ⟨A, hA, hgA ▸ hgspec A hA⟩

end HeckeOrbitOne

end TauTrack.HeegnerBridge.BaseOne
