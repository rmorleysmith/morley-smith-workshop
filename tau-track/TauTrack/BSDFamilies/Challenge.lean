/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Quadratic twists at four prime levels

The four unconditional statements compute the central ratio and reduce strong BSD to
a cardinality. The five further family statements display their four arithmetic inputs
in `Cited`. The three individual twists take only the inputs they use.

The BSD definitions adapt Google DeepMind's formal-conjectures (Apache-2.0) via
TauTrack.BSDBridge.Statements. Strong BSD includes finite generation of the free quotient
explicitly so that its regulator can be formed here. See the entry README for provenance.
-/

@[expose] public section
noncomputable section
namespace BSDFamilies
namespace FormalConjectures

open IsDedekindDomain NumberField MeasureTheory
open scoped NumberField Topology

/-- A meromorphic function on ℂ agreeing with the Hasse–Weil series on `Re(s) > 3/2`. -/
def HasMeromorphicContinuation {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

section MinimalDiscriminant

variable {K : Type*} [Field K] [NumberField K]

/-- Exponent of the local minimal discriminant at the finite place v, computed in Kᵥ. -/
def minimalDiscriminantExponent (W : WeierstrassCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
    (v.adicCompletion K) ((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat

/-- Minimal discriminant ideal, the product of the finite prime powers with those exponents. -/
def minimalDiscriminant (W : WeierstrassCurve K) : Ideal (𝓞 K) :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), v.asIdeal ^ minimalDiscriminantExponent W v

end MinimalDiscriminant

section GlobalPeriod

/-- Inverse square root of Ψ₂² = 4x³ + b₂x² + 2b₄x + b₆, zero on the nonpositive locus. -/
def realPeriodIntegrand (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
  (√(W.Ψ₂Sq.eval x))⁻¹

/-- Full real period of this equation, integrating the absolute invariant differential on both sheets. -/
def realPeriod (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x, realPeriodIntegrand W x

/-- Reciprocal of the complex absolute value of Ψ₂² = 4x³ + b₂x² + 2b₄x + b₆. -/
def complexPeriodIntegrand (W : WeierstrassCurve ℂ) (x : ℂ) : ℝ :=
  ‖W.Ψ₂Sq.eval x‖⁻¹

/-- Complex period in the BSD normalization, four times the integral over the complex x-plane. -/
def complexPeriod (W : WeierstrassCurve ℂ) : ℝ :=
  4 * ∫ x : ℂ, complexPeriodIntegrand W x

open scoped Classical in
/-- Product of archimedean periods scaled by the twelfth root of the absolute discriminant
norm divided by the norm of the minimal discriminant ideal. Over ℚ this is the full real
period of a global minimal equation. -/
def period {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) : ℝ :=
  (|(Algebra.norm ℚ E.Δ : ℝ)| / (minimalDiscriminant E).absNorm) ^ (1 / 12 : ℝ) *
    ∏ v : NumberField.InfinitePlace K,
      if hv : v.IsReal then realPeriod (E.map <| NumberField.InfinitePlace.embedding_of_isReal hv)
        else complexPeriod (E.map v.embedding)

end GlobalPeriod

section Regulator

variable {K : Type*} [DecidableEq K] [Field K] [Height.AdmissibleAbsValues K]
  {W : WeierstrassCurve.Affine K}

/-- Canonical height in the x-height normalization, the limit of hₓ(2ⁿP)/4ⁿ. -/
def canonicalHeight (P : W.Point) : ℝ :=
  Filter.atTop.limUnder fun n : ℕ ↦ (2 ^ n • P).naiveHeight / 4 ^ n

/-- Néron–Tate pairing by polarization of the canonical height, with the factor 1/2. -/
def neronTatePairing (P Q : W.Point) : ℝ :=
  (canonicalHeight (P + Q) - canonicalHeight P - canonicalHeight Q) / 2

/-- Gram matrix of the Néron–Tate pairing on the given points. -/
def neronTateMatrix {ι : Type*} (P : ι → W.Point) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ neronTatePairing (P i) (P j)

/-- Absolute Gram determinant on lifts of an integral basis modulo torsion, one in rank zero. -/
def regulator (W : WeierstrassCurve.Affine K)
    [Module.Finite ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point)] : ℝ :=
  |(neronTateMatrix
    (Quotient.out ∘ Module.finBasis ℤ (W.Point ⧸ Submodule.torsion ℤ W.Point))).det|

end Regulator

section Tamagawa

/-- Points represented by integral projective coordinates reducing to a nonsingular point. -/
def nonsingularReduction {R : Type*} [CommRing R] [IsLocalRing R] (K : Type*) [CommRing K]
    [Algebra R K] (W : WeierstrassCurve.Projective R) : Set (W.baseChange K).Point :=
  {P : (W.baseChange K).Point | ∃ q : Fin 3 → R, P.point = ⟦(algebraMap R K <| q ·)⟧ ∧
    (W.map <| IsLocalRing.residue R).Nonsingular (IsLocalRing.residue R <| q ·)}

/-- Local index of the nonsingular reduction subgroup, counted by its distinct translates. -/
def tamagawaNumber {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type*)
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve.Projective R) : ℕ :=
  Nat.card <| Set.range fun P : (W.baseChange K).Point ↦ (P + ·) '' nonsingularReduction K W

/-- Product of local Tamagawa numbers of minimal equations over all finite completions. -/
def tamagawaProduct {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve.Projective K) :
    ℕ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), tamagawaNumber (v.adicCompletion K)
    (((W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).integralModel
      (v.adicCompletionIntegers K)).toProjective

end Tamagawa

section TateShafarevich

universe u

/-- The identity Galois automorphism induces the identity algebra map. -/
lemma absoluteGaloisGroup_one_toAlgHom {K : Type*} [Field K] :
    (1 : Field.absoluteGaloisGroup K).toAlgHom = AlgHom.id K (AlgebraicClosure K) := rfl

/-- Multiplication of Galois automorphisms induces composition of their algebra maps. -/
lemma absoluteGaloisGroup_mul_toAlgHom {K : Type*} [Field K]
    (σ τ : Field.absoluteGaloisGroup K) :
    (σ * τ).toAlgHom = σ.toAlgHom.comp τ.toAlgHom := rfl

/-- The identity algebra map fixes every point of the base-changed affine curve. -/
lemma point_map_id' {R S F : Type*} [CommRing R] [CommRing S]
    [Field F] {W' : WeierstrassCurve.Affine R} [DecidableEq F] [Algebra R S] [Algebra R F]
    [Algebra S F] [IsScalarTower R S F] (P : (W'.baseChange F).Point) :
    WeierstrassCurve.Affine.Point.map (AlgHom.id S F) P = P := by
  cases P <;> rfl

/-- A continuous semilinear map acts by its underlying semilinear map. -/
lemma continuousLinearMap_mk_apply {R S M M₂ : Type*} [Semiring R] [Semiring S]
    {σ : R →+* S} [TopologicalSpace M] [AddCommMonoid M] [TopologicalSpace M₂]
    [AddCommMonoid M₂] [Module R M] [Module S M₂] (toLinearMap : M →ₛₗ[σ] M₂)
    (cont : Continuous toLinearMap.toFun) (m : M) :
    ContinuousLinearMap.mk toLinearMap cont m = toLinearMap m := rfl

variable {K : Type u} [Field K] (W : WeierstrassCurve.Affine K)

/-- The discrete topology on the geometric nonsingular points. -/
local instance instTopologicalSpaceGeometricPoint :
    TopologicalSpace (W.baseChange (AlgebraicClosure K)).Point := ⊥

/-- The geometric point module is discrete for continuous Galois cohomology. -/
local instance instDiscreteTopologyGeometricPoint :
    DiscreteTopology (W.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩

open scoped Classical in
/-- Absolute Galois action on the discrete group of geometric points over the algebraic closure. -/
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

/-- Tate–Shafarevich group, the subgroup of continuous H¹ with trivial restrictions
at every archimedean and every finite completion. -/
def tateShafarevich [NumberField K] :
    AddSubgroup (continuousCohomology.{0, u, u} 1 (galoisRepresentation W)) :=
  ContinuousCohomology.tateShafarevich.{u, u, u}
      (fun v : InfinitePlace K ↦ v.Completion) (galoisRepresentation W) 1 ⊓
    ContinuousCohomology.tateShafarevich.{u, u, u}
      (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K) (galoisRepresentation W) 1

end TateShafarevich

section BSD

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K)

/-- Existence of a meromorphic continuation whose order at 1 equals the Mordell–Weil rank. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

/-- The BSD leading term predicted by the period, regulator, order of Ш and Tamagawa
product, divided by the square root of the absolute field discriminant and squared torsion order. -/
def bsdQuotient [E.IsElliptic]
    [Module.Finite ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)] : ℝ :=
  period E * regulator E * Nat.card (tateShafarevich E) * tamagawaProduct E.toProjective /
      (|(discr K : ℝ)|.sqrt * (Nat.card <| AddCommGroup.torsion E.Point) ^ 2 : ℝ)

/-- Weak BSD with the same continuation satisfying the leading coefficient formula and
with finite Ш. Finite generation modulo torsion is included to define the regulator. -/
def StrongBSD [E.IsElliptic] : Prop :=
  ∃ _hf : Module.Finite ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point), ∃ L : ℂ → ℂ,
    HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point ∧
      Finite (tateShafarevich E) ∧ meromorphicTrailingCoeffAt L 1 = bsdQuotient E

end BSD
end FormalConjectures

open WeierstrassCurve IsDedekindDomain IsLocalRing

/-! ## Equations and ternary counts -/

/-- The curve 17a1 over ℚ, in coefficient order a₁, a₂, a₃, a₄, a₆. -/
def E17Q : WeierstrassCurve ℚ :=
  (⟨1, -1, 1, -1, -14⟩ : WeierstrassCurve ℤ).baseChange ℚ

/-- The equation at level 17 has nonzero discriminant. -/
instance elliptic17 : E17Q.IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, E17Q, baseChange, map_Δ]
  norm_num [Δ, b₂, b₄, b₆, b₈]

/-- The curve 73a1 over ℚ, in coefficient order a₁, a₂, a₃, a₄, a₆. -/
def E73Q : WeierstrassCurve ℚ :=
  (⟨1, -1, 0, 4, -3⟩ : WeierstrassCurve ℤ).baseChange ℚ

/-- The equation at level 73 has nonzero discriminant. -/
instance elliptic73 : E73Q.IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, E73Q, baseChange, map_Δ]
  norm_num [Δ, b₂, b₄, b₆, b₈]

/-- The curve 89b1 over ℚ, in coefficient order a₁, a₂, a₃, a₄, a₆. -/
def E89Q : WeierstrassCurve ℚ :=
  (⟨1, 1, 0, 4, 5⟩ : WeierstrassCurve ℤ).baseChange ℚ

/-- The equation at level 89 has nonzero discriminant. -/
instance elliptic89 : E89Q.IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, E89Q, baseChange, map_Δ]
  norm_num [Δ, b₂, b₄, b₆, b₈]

/-- The curve 113a1 over ℚ, in coefficient order a₁, a₂, a₃, a₄, a₆. -/
def E113Q : WeierstrassCurve ℚ :=
  (⟨1, -2, 0, 4, -7⟩ : WeierstrassCurve ℤ).baseChange ℚ

/-- The equation at level 113 has nonzero discriminant. -/
instance elliptic113 : E113Q.IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, E113Q, baseChange, map_Δ]
  norm_num [Δ, b₂, b₄, b₆, b₈]

/-- Quadratic twist for X² − tX + n, of discriminant t² − 4n. The coefficients retain
the original integral model convention, including in residue characteristic two. -/
def twist (E : WeierstrassCurve ℚ) (t n : ℚ) : WeierstrassCurve ℚ where
  a₁ := t * E.a₁
  a₂ := (t ^ 2 - 4 * n) * E.a₂ - n * E.a₁ ^ 2
  a₃ := (t ^ 2 - 4 * n) * t * E.a₃
  a₄ := (t ^ 2 - 4 * n) ^ 2 * E.a₄ - 2 * (t ^ 2 - 4 * n) * n * E.a₁ * E.a₃
  a₆ := (t ^ 2 - 4 * n) ^ 3 * E.a₆ - (t ^ 2 - 4 * n) ^ 2 * n * E.a₃ ^ 2

/-- A twist of an elliptic equation by a negative prime is elliptic. -/
theorem twist_elliptic {q : ℕ} [hp : Fact q.Prime] {t n : ℚ}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (ht : t ^ 2 - 4 * n = -(q : ℚ)) :
    (twist E t n).IsElliptic := by
  have hΔ : (twist E t n).Δ = (t ^ 2 - 4 * n) ^ 6 * E.Δ := by
    simp only [Δ, b₂, b₄, b₆, b₈, twist]
    ring
  rw [isElliptic_iff, isUnit_iff_ne_zero, hΔ, ht]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
    (isUnit_iff_ne_zero.mp E.isUnit_Δ)

/-- The ternary quadratic form `yᵀ S y` in integer coordinates. -/
def tf (S : Matrix (Fin 3) (Fin 3) ℤ) (a b c : ℤ) : ℤ :=
  S 0 0 * a * a + S 1 1 * b * b + S 2 2 * c * c + (S 0 1 + S 1 0) * a * b +
    (S 0 2 + S 2 0) * a * c + (S 1 2 + S 2 1) * b * c

/-- The integer points where the ternary form `tf S` takes the value `n`. -/
def ternSet (S : Matrix (Fin 3) (Fin 3) ℤ) (n : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {y | tf S y.1 y.2.1 y.2.2 = n}

/-- The 2 symmetric matrices at level 17 in the order of the Brandt classes.
Each quadratic form is xᵀSx, without a factor of 1/2. -/
def gram17 : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![3, 1, -1; 1, 23, 11; -1, 11, 23],
    !![7, 3, 2; 3, 11, -4; 2, -4, 20]]

/-- Signed Brandt eigenvector for 17a1 in the same class order as `gram17`. -/
def psi17_0 : Fin 2 → ℤ := ![1, -1]

/-- Number of integral representations of −D by form i at level 17, counting all signs. -/
def emb17 (D : ℤ) (i : Fin 2) : ℕ := (ternSet (gram17 i) (-D)).ncard

/-- Signed sum of the level-17 representation counts, before halving. -/
def amp17 (D : ℤ) : ℤ := ∑ i, psi17_0 i * (emb17 D i : ℤ)

/-- The 6 symmetric matrices at level 73 in the order of the Brandt classes.
Each quadratic form is xᵀSx, without a factor of 1/2. -/
def gram73 : Fin 6 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![7, 3, -2; 3, 43, 20; -2, 20, 84],
    !![11, 4, -2; 4, 28, -14; -2, -14, 80],
    !![20, 6, -8; 6, 31, -17; -8, -17, 47],
    !![20, 6, 8; 6, 31, 17; 8, 17, 47],
    !![15, -4, 1; -4, 40, -10; 1, -10, 39],
    !![15, -4, -1; -4, 40, 10; -1, 10, 39]]

/-- Signed Brandt eigenvector for 73a1 in the same class order as `gram73`. -/
def psi73_0 : Fin 6 → ℤ := ![1, -1, -1, -1, 1, 1]

/-- Number of integral representations of −D by form i at level 73, counting all signs. -/
def emb73 (D : ℤ) (i : Fin 6) : ℕ := (ternSet (gram73 i) (-D)).ncard

/-- Signed sum of the level-73 representation counts, before halving. -/
def amp73 (D : ℤ) : ℤ := ∑ i, psi73_0 i * (emb73 D i : ℤ)

/-- The 8 symmetric matrices at level 89 in the order of the Brandt classes.
Each quadratic form is xᵀSx, without a factor of 1/2. -/
def gram89 : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![3, 1, -1; 1, 119, 59; -1, 59, 119],
    !![12, -4, -6; -4, 31, 2; -6, 2, 92],
    !![23, -1, -6; -1, 31, 8; -6, 8, 48],
    !![23, -1, 6; -1, 31, -8; 6, -8, 48],
    !![19, -9, -5; -9, 23, -7; -5, -7, 95],
    !![15, 2, 1; 2, 24, 12; 1, 12, 95],
    !![15, 7, 4; 7, 27, -10; 4, -10, 96],
    !![7, -1, -3; -1, 51, -25; -3, -25, 103]]

/-- Signed Brandt eigenvector for 89b1 in the same class order as `gram89`. -/
def psi89_0 : Fin 8 → ℤ := ![1, 1, -1, -1, -1, 1, 1, -1]

/-- Number of integral representations of −D by form i at level 89, counting all signs. -/
def emb89 (D : ℤ) (i : Fin 8) : ℕ := (ternSet (gram89 i) (-D)).ncard

/-- Signed sum of the level-89 representation counts, before halving. -/
def amp89 (D : ℤ) : ℤ := ∑ i, psi89_0 i * (emb89 D i : ℤ)

/-- The 10 symmetric matrices at level 113 in the order of the Brandt classes.
Each quadratic form is xᵀSx, without a factor of 1/2. -/
def gram113 : Fin 10 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![3, 1, -1; 1, 151, 75; -1, 75, 151],
    !![12, -4, -6; -4, 39, 2; -6, 2, 116],
    !![35, -17, 3; -17, 47, 5; 3, 5, 39],
    !![35, 17, 3; 17, 47, -5; 3, -5, 39],
    !![19, -2, -1; -2, 24, 12; -1, 12, 119],
    !![20, 6, 2; 6, 47, -22; 2, -22, 68],
    !![20, 6, 8; 6, 47, 25; 8, 25, 71],
    !![23, 10, 5; 10, 24, 12; 5, 12, 119],
    !![23, 4, 1; 4, 40, 10; 1, 10, 59],
    !![23, -4, -1; -4, 40, 10; -1, 10, 59]]

/-- Signed Brandt eigenvector for 113a1 in the same class order as `gram113`. -/
def psi113_0 : Fin 10 → ℤ := ![1, -1, -1, -1, 1, 1, 1, 1, -1, -1]

/-- Number of integral representations of −D by form i at level 113, counting all signs. -/
def emb113 (D : ℤ) (i : Fin 10) : ℕ := (ternSet (gram113 i) (-D)).ncard

/-- Signed sum of the level-113 representation counts, before halving. -/
def amp113 (D : ℤ) : ℤ := ∑ i, psi113_0 i * (emb113 D i : ℤ)

/-! ## Local and global data for the four arithmetic hypotheses -/

/-- Entire continuation of the Hasse–Weil L-series. Its open half-plane of absolute
convergence must be nonempty, with agreement everywhere in that half-plane. -/
def Entire (E : WeierstrassCurve ℚ) (F : ℂ → ℂ) : Prop :=
  let σ := LSeries.abscissaOfAbsConv ((↑) ∘ E.LFunction)
  AnalyticOnNhd ℂ F Set.univ ∧ (∃ s : ℂ, σ < s.re) ∧ ∀ s : ℂ, σ < s.re → F s = E.LSeries s

/-- The nonzero prime ideal (p) of ℤ as a finite place. -/
def place (p : ℕ) [hp : Fact p.Prime] : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hp.out))

/-- The local ring ℤ localized at (p), with fraction field ℚ. -/
abbrev localRing (p : ℕ) [Fact p.Prime] := Localization.AtPrime (place p).asIdeal

section Reduction
/- The local structures adapt the Tau Ceti contributors' AtPrime instances
for use over ℤ ⊂ ℚ (Apache-2.0). -/

/-- The localization of ℤ at a finite place is a discrete valuation ring. -/
local instance localDVR (v : HeightOneSpectrum ℤ) :
    IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ v.ne_bot _

section FractionField
variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [CommRing K] [Algebra R K]
  [IsFractionRing R K] (P : Ideal R) [P.IsPrime]

/-- Inclusion of a localization in the fraction field by inverting the prime complement. -/
local instance localAlgebra : Algebra (Localization.AtPrime P) K :=
  IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ _ P.primeCompl_le_nonZeroDivisors

/-- The inclusion of the localization extends the base ring map into the fraction field. -/
local instance localTower : IsScalarTower R (Localization.AtPrime P) K :=
  IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ P.primeCompl_le_nonZeroDivisors

/-- The fraction field is unchanged by localization. -/
local instance localFraction : IsFractionRing (Localization.AtPrime P) K :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl _ K

end FractionField

attribute [local instance] localAlgebra localTower localFraction

variable (E : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime]

/-- Good reduction at p on a minimal equation over the local ring. -/
def GoodAt : Prop := (E.minimal (localRing p)).HasGoodReduction (localRing p)

/-- Trace at good reduction, computed as residue field size plus one minus the
projective count on the reduced minimal equation. The count includes infinity. -/
def ap : ℤ :=
  let k := ResidueField (localRing p)
  let V := (E.minimal (localRing p)).reduction (localRing p)
  (Nat.card k : ℤ) + 1 - ↑(Nat.card {u : k × k // V.toAffine.Equation u.1 u.2} + 1)

/-- Good ordinary reduction, equivalently good reduction with trace prime to p. -/
def OrdinaryAt : Prop := GoodAt E p ∧ ¬ (p : ℤ) ∣ ap E p

/-- Multiplicative reduction, split or nonsplit, on a minimal equation at p. -/
def MultiplicativeAt : Prop :=
  (E.minimal (localRing p)).HasMultiplicativeReduction (localRing p)

/-- Additive reduction on a minimal equation at p. -/
def AdditiveAt : Prop := (E.minimal (localRing p)).HasAdditiveReduction (localRing p)

/-- Normalized additive valuation at p of the discriminant of a minimal equation. -/
def minimalDiscVal : ℕ :=
  (IsDiscreteValuationRing.addVal (localRing p)
    ((E.minimal (localRing p)).integralModel (localRing p)).Δ).toNat

/-- Semistability over ℚ means no additive reduction at any finite place. -/
def Semistable : Prop :=
  ∀ v : HeightOneSpectrum ℤ, ¬ (E.minimal (Localization.AtPrime v.asIdeal)).HasAdditiveReduction
    (Localization.AtPrime v.asIdeal)

open scoped Classical in
/-- The additive group of geometric points killed by p, over a separable closure of ℚ. -/
abbrev torsionPoints :=
  AddSubgroup.torsionBy (E.baseChange (SeparableClosure ℚ)).toAffine.Point p

open scoped Classical in
/-- Every additive automorphism of E[p] is induced by an element of the absolute
Galois group of ℚ acting on point coordinates. -/
def RhoBarSurjective : Prop :=
  ∀ A : torsionPoints E p ≃+ torsionPoints E p,
    ∃ σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ, ∀ P : torsionPoints E p,
      Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val = (A P).val

end Reduction

section Quantities

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- An entire continuation exists and every such F satisfies Re(F(1))/Ω = r,
with the full real period of the minimal equation. -/
def CentralValue (r : ℚ) : Prop :=
  (∃ F, Entire E F) ∧
    ∀ F : ℂ → ℂ, Entire E F →
      (F 1).re / FormalConjectures.period E = (r : ℝ)

/-- Order of the rational torsion subgroup. -/
def torsionOrder : ℕ := Nat.card (AddCommGroup.torsion E.toAffine.Point)

/-- Upper bound vₚ(#Ш · ∏ cᵥ) ≤ vₚ(r) + 2vₚ(#torsion). -/
def UpperAt (p : ℕ) (r : ℚ) : Prop :=
  ((Nat.card (FormalConjectures.tateShafarevich E.toAffine)).factorization p : ℤ) +
    (FormalConjectures.tamagawaProduct E.toProjective).factorization p ≤
    padicValRat p r + 2 * (torsionOrder E).factorization p

/-- Rank-zero formula vₚ(r) = vₚ(#Ш · ∏ cᵥ) with no p-primary torsion correction. -/
def FormulaAt (p : ℕ) (r : ℚ) : Prop :=
  padicValRat p r =
    ((Nat.card (FormalConjectures.tateShafarevich E.toAffine)).factorization p : ℤ) +
    (FormalConjectures.tamagawaProduct E.toProjective).factorization p

/-- Rank-zero formula vₚ(r) + 2vₚ(#torsion) = vₚ(#Ш · ∏ cᵥ). -/
def FormulaTorsionAt (p : ℕ) (r : ℚ) : Prop :=
  padicValRat p r + 2 * (torsionOrder E).factorization p =
    ((Nat.card (FormalConjectures.tateShafarevich E.toAffine)).factorization p : ℤ) +
    (FormalConjectures.tamagawaProduct E.toProjective).factorization p

/-- There is a multiplicative prime ℓ distinct from p with p ∤ v_ℓ(Δ_min). -/
def RamifiedMultiplicative (p : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ℓ ≠ p ∧ MultiplicativeAt E ℓ ∧ ¬ p ∣ minimalDiscVal E ℓ

end Quantities

/-- W is the specified model of the quadratic twist of E of field discriminant D. -/
structure TwistBy (E W : WeierstrassCurve ℚ) (D : ℤ) : Prop where
  /-- D is a fundamental discriminant. -/
  fundamental : Int.IsFundamentalDiscr D
  /-- Exclude the trivial quadratic character. -/
  ne_one : D ≠ 1
  /-- The integer parameters realize D and give exactly W. -/
  model : ∃ t n : ℤ, t ^ 2 - 4 * n = D ∧ W = twist E (t : ℚ) (n : ℚ)

/-! ## The four statements -/

/-- Kato upper bound as in Stein–Wuthrich, Theorem 8.1. A nonzero central ratio implies
finite Ш and the upper bound at odd nonadditive primes with surjective residual action. -/
def KatoBound : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℚ), CentralValue E r → r ≠ 0 →
    Finite (FormalConjectures.tateShafarevich E.toAffine) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ AdditiveAt E p → RhoBarSurjective E p → UpperAt E p r

/-- Ordinary equality as in Skinner–Urban, Theorem 2(a), at odd good ordinary primes
with full residual image and a ramified multiplicative prime away from p. -/
def OrdinaryFormula : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) [Fact p.Prime] (r : ℚ),
    p ≠ 2 → OrdinaryAt E p → RhoBarSurjective E p → RamifiedMultiplicative E p →
    CentralValue E r → r ≠ 0 → Finite (FormalConjectures.tateShafarevich E.toAffine) → FormulaAt E p r

/-- Supersingular twist equality as in Burungale–Skinner–Tian–Wan, Corollary 10.2.
The semistable base has good reduction with trace zero at odd p, and D is prime to p
and to the conductor. The central ratio and finite Ш are for W. -/
def SupersingularFormula : Prop :=
  ∀ (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] (D : ℤ)
    (p : ℕ) [Fact p.Prime] (r : ℚ),
    Semistable E → p ≠ 2 → GoodAt E p → ap E p = 0 →
    TwistBy E W D → (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : ℤ) ∣ D → GoodAt E ℓ) → ¬ (p : ℤ) ∣ D →
    CentralValue W r → r ≠ 0 → Finite (FormalConjectures.tateShafarevich W.toAffine) → FormulaAt W p r

/-- Additive twist equality as in Banwait–Huang, Proposition 2.9(1). The base is
semistable and ordinary at p ≥ 5 dividing D, good at all divisors of D. Surjectivity
is required on W[p]. The formula includes the rational torsion correction. -/
def AdditiveTwistFormula : Prop :=
  ∀ (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] (D : ℤ)
    (p : ℕ) [Fact p.Prime] (r : ℚ),
    Semistable E → 5 ≤ p → OrdinaryAt E p → RhoBarSurjective W p →
    TwistBy E W D → (∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : ℤ) ∣ D → GoodAt E ℓ) → (p : ℤ) ∣ D →
    CentralValue W r → r ≠ 0 → Finite (FormalConjectures.tateShafarevich W.toAffine) → FormulaTorsionAt W p r

/-- The four global arithmetic inputs, each quantified over arbitrary eligible curves. -/
structure Cited : Prop where
  /-- Upper bound away from the exceptional primes. -/
  kato : KatoBound
  /-- Equality at eligible ordinary primes. -/
  ordinary : OrdinaryFormula
  /-- Equality for eligible trace-zero twists. -/
  supersingular : SupersingularFormula
  /-- Equality at eligible primes dividing D. -/
  additive : AdditiveTwistFormula

/-! ## Family conclusions -/

/-- What is proved about a twist `W` with `B = |A / 2|`, with no hypotheses. -/
structure Unconditional (W : WeierstrassCurve ℚ) [W.IsElliptic] (B : ℕ) : Prop where
  /-- `W(ℚ)` has exactly two points. -/
  points : Nat.card W.toAffine.Point = 2
  /-- The rank of `W(ℚ)` is zero. -/
  rank : Module.finrank ℤ W.toAffine.Point = 0
  /-- The weak Birch and Swinnerton-Dyer conjecture for `W`. -/
  weak : FormalConjectures.WeakBSD W.toAffine
  /-- The L-series of `W` has an entire continuation, and for every entire
  continuation `F` the real part of `F 1`, divided by the real period of the minimal model, is
  `B²`. -/
  central : (∃ F, Entire W F) ∧
    ∀ F : ℂ → ℂ, Entire W F →
      (F 1).re / FormalConjectures.period W = (B : ℝ) ^ 2
  /-- `B` is odd. -/
  odd : Odd B
  /-- Ш is finite. -/
  finite : Finite (FormalConjectures.tateShafarevich W.toAffine)
  /-- The order of Ш is odd. -/
  sha_odd : Odd (Nat.card (FormalConjectures.tateShafarevich W.toAffine))
  /-- The strong Birch and Swinnerton-Dyer conjecture for `W` holds exactly when `#Ш = B²`. -/
  strong_iff : FormalConjectures.StrongBSD W.toAffine ↔
    Nat.card (FormalConjectures.tateShafarevich W.toAffine) = B ^ 2

/-- What the statements of `Cited` add, for a twist `W` of a curve of conductor `N`. -/
structure UnderCited (N : ℕ) (W : WeierstrassCurve ℚ) [W.IsElliptic] (B : ℕ) : Prop where
  /-- `#Ш` divides `B²`. -/
  dvd : Nat.card (FormalConjectures.tateShafarevich W.toAffine) ∣ B ^ 2
  /-- The quotient `B² / #Ш` is a power of `N`. -/
  level_power : ∃ δ : ℕ, B ^ 2 = Nat.card (FormalConjectures.tateShafarevich W.toAffine) * N ^ δ
  /-- The strong Birch and Swinnerton-Dyer conjecture for `W` holds exactly when
  `v_N(#Ш) = 2 v_N(B)`. -/
  strong_iff : FormalConjectures.StrongBSD W.toAffine ↔
    (Nat.card (FormalConjectures.tateShafarevich W.toAffine)).factorization N =
      2 * B.factorization N
  /-- If `N ∤ B` then `#Ш = B²` and the strong Birch and Swinnerton-Dyer conjecture holds for
  `W`. -/
  order : ¬ N ∣ B → Nat.card (FormalConjectures.tateShafarevich W.toAffine) = B ^ 2 ∧
    FormalConjectures.StrongBSD W.toAffine

/-! ## Compared statements -/

/-- Primality for the twist by −7. -/
local instance headlinePrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Primality for the twist by −23. -/
local instance headlinePrime23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- Primality for the twist by −139. -/
local instance headlinePrime139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩

variable {q : ℕ} [Fact q.Prime] {t n : ℤ}

/-- The twists of 17a1 by `−q`. -/
theorem unconditional17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Unconditional (twist E17Q (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ)) / 2).natAbs := by
  sorry

/-- The twists of 73a1 by `−q`. -/
theorem unconditional73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Unconditional (twist E73Q (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ)) / 2).natAbs := by
  sorry

/-- The twists of 89b1 by `−q`. -/
theorem unconditional89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Unconditional (twist E89Q (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ)) / 2).natAbs := by
  sorry

/-- The twists of 113a1 by `−q`. -/
theorem unconditional113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    Unconditional (twist E113Q (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ)) / 2).natAbs := by
  sorry

/-- The twists of 17a1 by `−q` with `q ≥ 5` and 17a1 ordinary at `q`. -/
theorem cited17_of_ordinary (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3)
    (hi : ¬ IsSquare (17 : ZMod q)) (ht : t ^ 2 - 4 * n = -(q : ℤ)) (ho : OrdinaryAt E17Q q) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 17 (twist E17Q (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ)) / 2).natAbs := by
  sorry

/-- The twists of 17a1 by `−q` with `q ≡ 7 (mod 8)`. -/
theorem cited17 (C : Cited) (h8 : q % 8 = 7) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 17 (twist E17Q (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ)) / 2).natAbs := by
  sorry

/-- The twists of 73a1 by `−q` with `q ≥ 5`. -/
theorem cited73 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 73 (twist E73Q (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ)) / 2).natAbs := by
  sorry

/-- The twists of 89b1 by `−q` with `q ≥ 5`. -/
theorem cited89 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 89 (twist E89Q (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ)) / 2).natAbs := by
  sorry

/-- The twists of 113a1 by `−q` with `q ≥ 5`. -/
theorem cited113 (C : Cited) (hq : 5 ≤ q) (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    UnderCited 113 (twist E113Q (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ)) / 2).natAbs := by
  sorry

/-- The twist of 17a1 by `−7`, where `B = 1`. From `KatoBound` and `AdditiveTwistFormula`,
`#Ш = 1` and the strong Birch and Swinnerton-Dyer conjecture holds. -/
theorem member17_7 :
    let W := twist E17Q 1 2
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 7) (by norm_num)
    KatoBound → AdditiveTwistFormula →
      Nat.card (FormalConjectures.tateShafarevich W.toAffine) = 1 ∧
        FormalConjectures.StrongBSD W.toAffine := by
  sorry

/-- The twist of 89b1 by `−23`, where `B = 3` and 89b1 is ordinary at 3. From `KatoBound`,
`AdditiveTwistFormula` and `OrdinaryFormula`, `#Ш = 9` and the strong Birch and Swinnerton-Dyer
conjecture holds. -/
theorem member89_23 :
    let W := twist E89Q 1 6
    let hW : W.IsElliptic := twist_elliptic E89Q (q := 23) (by norm_num)
    KatoBound → AdditiveTwistFormula → OrdinaryFormula →
      Nat.card (FormalConjectures.tateShafarevich W.toAffine) = 9 ∧
        FormalConjectures.StrongBSD W.toAffine := by
  sorry

/-- The twist of 17a1 by `−139`, where `B = 3` and 17a1 is supersingular at 3. From `KatoBound`,
`AdditiveTwistFormula` and `SupersingularFormula`, `#Ш = 9` and the strong Birch and
Swinnerton-Dyer conjecture holds. -/
theorem member17_139 :
    let W := twist E17Q 1 35
    let hW : W.IsElliptic := twist_elliptic E17Q (q := 139) (by norm_num)
    KatoBound → AdditiveTwistFormula → SupersingularFormula →
      Nat.card (FormalConjectures.tateShafarevich W.toAffine) = 9 ∧
        FormalConjectures.StrongBSD W.toAffine := by
  sorry

end BSDFamilies
