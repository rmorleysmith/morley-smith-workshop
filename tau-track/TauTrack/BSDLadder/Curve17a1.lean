module

public import TauTrack.BSDLadder.X0Seventeen
public import TauTrack.BSDLadder.GenusOneRankZero
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.LSeries.Continuation
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.BSDLadder.GenusOneHonda
import all TauTrack.BSDLadder.GenusOnePositive
import all TauTrack.BSDLadder.NewformHalfDiff
import all TauTrack.S54.Gauss32
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# The curve 17a1: its newform, modularity, and `L(17a1, 1) > 0`

`E = 17a1 : y² + xy + y = x³ − x² − x − 14` has discriminant `−17⁴` and conductor 17. The
quaternion algebra ramified at `17` and `∞` has class number 2; with `gA = I_1⁻¹I_1` and
`gB = I_0⁻¹I_1` (`Theta17.lean`) the half-difference of theta series

  `f₁₇ = (θ_A − θ_B)/2 = q − q² − q⁴ − 2q⁵ + 4q⁷ + 3q⁸ − 3q⁹ + ⋯`

is the newform of level 17, and `X₀(17)` is `E` (`X0Seventeen.rel17`).

* `data17 : HalfDiffData 17`, `cusp17`, `newform17 : Newform 17 2`,
  `qExpansion_cusp17_coeff_eq` (`a₀, …, a₄₂`), `frickeSign_newform17 = −1`.
* `curve17a1`, `Δ_curve17a1 = −17⁴`, `card17_two` (3 affine points over `𝔽₂`, `a₂ = −1`),
  `card17_17` (16 affine points over `𝔽₁₇`, `a₁₇ = 1`: split multiplicative reduction).
* `genusOne17 : GenusOneCurve data17 P17 curve17a1`.
* `traces17`: **`a_p(E) = a_p(f₁₇)` at every prime `p`** (Honda's criterion for a model with
  `a₁ = 1`: `HondaParam.frobeniusTrace_eq_of_param_gen`).
* `modularity17`: **`aₙ(E) = aₙ(f₁₇)` for every `n`.**
* `exists_isContinuationOn_univ_E17Q`, `continuation_E17Q_eq_L`.
* `positive17 : HalfDiffPositive data17`, `L_cusp17_one_pos`: **`L(f₁₇, 1) > 0`.**
* `continuation_E17Q_one_pos`: **`L(17a1, 1) > 0`**: every continuation of `L(E, s)` to an open
  set containing `1` is real and positive at `1`; `analyticOrderAt_E17Q`: order of vanishing 0;
  `analyticRank_newform17`.

No named inputs. No `SiegelMetaplecticBSDDatum` is stated: the corpus has no tower statement at
level 17.

Classical sources: M. Eichler (1954), G. Shimura (1958); G. Ligozat (1975) for `X₀(17)`
(`[memory]`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.BSDLadder.Level17

open TauTrack.S56 TauTrack.BSDLadder.GenusOne

instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨prime_17⟩

/-! ### The newform -/

/-- The two lattices of level 17 and the table of `f₁₇` to `q⁴²`. -/
def data17 : HalfDiffData 17 where
  prime := prime_17
  a := gA
  b := gB
  an := an
  K := 42
  coeff_sub := coeff_phiZ_eq
  nine_le := by norm_num
  level_le := by norm_num
  an_one := by decide
  an_level := by decide
  sturm := by norm_num
  five_le := by norm_num
  hecke2 := by decide
  hecke3 := by decide

/-- **`f₁₇ = (θ_A − θ_B)/2`**, the cusp form of weight 2 on `Γ₀(17)`. -/
abbrev cusp17 : CuspForm ((CongruenceSubgroup.Gamma0 17).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
  data17.cusp

/-- **The newform of level 17**, as a TauCeti newform. -/
abbrev newform17 : Newform 17 2 := data17.newform

theorem coe_newform17 : ⇑newform17.toCuspForm = ⇑cusp17 := by rfl

/-- **The coefficients `a₀, …, a₄₂` of `f₁₇`.** -/
theorem qExpansion_cusp17_coeff_eq (m : ℕ) (hm : m ≤ 42) :
    (qExpansion 1 cusp17).coeff m = (an.getD m 0 : ℤ) :=
  data17.qExpansion_cusp_coeff_eq m hm

/-- **The Fricke sign of `f₁₇` is `−1`** (the sign of the functional equation is `+1`). -/
theorem frickeSign_newform17 : newform17.frickeSign data17.newform_χ = -1 :=
  data17.frickeSign_newform

/-! ### The curve -/

/-- The curve 17a1, `y² + xy + y = x³ − x² − x − 14`, as an integral Weierstrass model. -/
abbrev curve17a1 : WeierstrassCurve ℤ := ⟨1, -1, 1, -1, -14⟩

/-- The discriminant of 17a1 is `−17⁴`. -/
@[simp]
theorem Δ_curve17a1 : curve17a1.Δ = -83521 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- **17a1 over `ℚ`.** -/
abbrev E17Q : WeierstrassCurve ℚ := curve17a1.baseChange ℚ

/-- 17a1 is an elliptic curve over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurve17a1 {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curve17a1.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve17a1, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-83521 : ℚ) (by norm_num)).map _

theorem curve17a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve17a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + x * y + y = x ^ 3 - x ^ 2 - x - 14 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- The affine points of `y² + xy + y = x³ − x² − x − 14` over `ℤ/p`. -/
abbrev Pts17 (p : ℕ) : Type :=
  {q : ZMod p × ZMod p // q.2 ^ 2 + q.1 * q.2 + q.2 = q.1 ^ 3 - q.1 ^ 2 - q.1 - 14}

/-- `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + xy + y = x³ − x² − x − 14}`. -/
theorem frobeniusTrace_curve17a1 (p : ℕ) [Fact p.Prime] :
    (curve17a1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) - Nat.card (Pts17 p) := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve17a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

/-- The cubic has 3 affine points over `𝔽₂`. -/
theorem card17_two : Nat.card (Pts17 2) = 3 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- The cubic has 16 affine points over `𝔽₁₇`. -/
theorem card17_17 : Nat.card (Pts17 17) = 16 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `a₂(E) = −1`. -/
theorem frobeniusTrace_curve17a1_two :
    (curve17a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace = -1 := by
  rw [frobeniusTrace_curve17a1, card17_two]
  norm_num

/-- **`a₁₇(E) = 1`**: the reduction of 17a1 at 17 is split multiplicative. -/
theorem frobeniusTrace_curve17a1_17 :
    (curve17a1.map (Int.castRingHom (ZMod 17))).frobeniusTrace = 1 := by
  rw [frobeniusTrace_curve17a1, card17_17]
  norm_num

theorem not_dvd_Δ_curve17a1 {p : ℕ} (hp : p.Prime) (h17 : p ≠ 17) :
    ¬ (p : ℤ) ∣ curve17a1.Δ := by
  rw [Δ_curve17a1]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 4) hp prime_17 h17 (by norm_num)

/-! ### `X₀(17) = 17a1` and modularity -/

/-- **17a1 is parametrized by the theta series of level 17** with the cubic of `rel17`, has good
reduction outside 17, and its traces at 2 and 17 are those of `f₁₇`. -/
theorem genusOne17 : GenusOneCurve data17 P17 curve17a1 where
  rel := rel17
  gd := by decide
  b2 := by decide
  b4 := by decide
  b6 := by decide
  good := fun _ hp h ↦ not_dvd_Δ_curve17a1 hp h
  bad := by rw [Δ_curve17a1]; decide
  bad12 := by rw [Δ_curve17a1]; decide
  trace_two := by rw [frobeniusTrace_curve17a1_two]; decide
  trace_level := frobeniusTrace_curve17a1_17

/-- **The Eichler–Shimura relation for 17a1**: `a_p(E) = a_p(f₁₇)` at every prime `p`. -/
theorem traces17 (p : ℕ) [Fact p.Prime] :
    ((curve17a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp17).coeff p :=
  genusOne17.traces p

/-- **Modularity of 17a1**: `aₙ(E) = aₙ(f₁₇)` for every `n`. -/
theorem modularity17 (n : ℕ) : (E17Q.LFunction n : ℂ) = (qExpansion 1 cusp17).coeff n :=
  genusOne17.modularity n

/-- **`L(17a1, s)` has a continuation to all of `ℂ`.** -/
theorem exists_isContinuationOn_univ_E17Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E17Q.LFunction) F Set.univ :=
  genusOne17.exists_isContinuationOn_univ

/-- **Every continuation of `L(17a1, s)` agrees with `L(f₁₇, s)` on its domain.** -/
theorem continuation_E17Q_eq_L {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E17Q.LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos cusp17) U :=
  genusOne17.eqOn_L hF

/-! ### The central value -/

set_option maxRecDepth 100000 in
/-- The finite conditions for `f₁₇(it) > 0`. -/
theorem positive17 : HalfDiffPositive data17 where
  diag_a := gA_A_lt
  diag_b := gB_A_lt
  forty_le := by decide
  level_le := by norm_num
  finBound := by decide +kernel

/-- **`L(f₁₇, 1) = 2π∫₀^∞ f₁₇(it) dt` is real.** -/
theorem L_cusp17_one_eq_re :
    ModularForm.L two_pos cusp17 1 = (((ModularForm.L two_pos cusp17 1).re : ℝ) : ℂ) :=
  HalfDiffData.L_one_eq_re positive17

/-- **`L(f₁₇, 1) > 0`.** -/
theorem L_cusp17_one_pos : 0 < (ModularForm.L two_pos cusp17 1).re :=
  HalfDiffData.L_one_re_pos positive17

/-- **`L(17a1, 1) > 0`**: every continuation of `L(E, s)` to an open set containing `1` takes a
positive real value at `1`. -/
theorem continuation_E17Q_one_pos {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E17Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ F 1 = r :=
  genusOne17.continuation_one_pos positive17 hF h₁

/-- **The analytic rank of 17a1 is `0`**: every continuation of `L(E, s)` to an open set
containing `1` has order of vanishing `0` there. -/
theorem analyticOrderAt_E17Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E17Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = 0 :=
  genusOne17.analyticOrderAt_continuation positive17 hF h₁

/-- **The analytic rank of the newform of level 17 is `0`.** -/
theorem analyticRank_newform17 : newform17.analyticRank two_pos = 0 :=
  data17.analyticRank_newform positive17

end TauTrack.BSDLadder.Level17
