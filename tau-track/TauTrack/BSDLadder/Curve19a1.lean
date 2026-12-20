module

public import TauTrack.BSDLadder.X0Nineteen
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
# The curve 19a1: its newform, modularity, and `L(19a1, 1) > 0`

`E = 19a1 : y² + y = x³ + x² − 9x − 15` has discriminant `−19³` and conductor 19. The
quaternion algebra ramified at `19` and `∞` has class number 2; with `gA = I_1⁻¹I_1` and
`gB = I_0⁻¹I_1` (`Theta19.lean`) the half-difference of theta series

  `f₁₉ = (θ_A − θ_B)/2 = q − 2q³ − 2q⁴ + 3q⁵ − q⁷ + q⁹ + 3q¹¹ + ⋯`

is the newform of level 19, and `X₀(19)` is `E` (`X0Nineteen.rel19`).

* `data19 : HalfDiffData 19`, `cusp19`, `newform19 : Newform 19 2`,
  `qExpansion_cusp19_coeff_eq` (`a₀, …, a₄₆`), `frickeSign_newform19 = −1`.
* `curve19a1`, `Δ_curve19a1 = −19³`, `card19_two` (2 affine points over `𝔽₂`, `a₂ = 0`),
  `card19_19` (18 affine points over `𝔽₁₉`, `a₁₉ = 1`: split multiplicative reduction).
* `genusOne19 : GenusOneCurve data19 P19 curve19a1`.
* `traces19`: **`a_p(E) = a_p(f₁₉)` at every prime `p`.**
* `modularity19`: **`aₙ(E) = aₙ(f₁₉)` for every `n`.**
* `exists_isContinuationOn_univ_E19Q`, `continuation_E19Q_eq_L`.
* `positive19 : HalfDiffPositive data19`, `L_cusp19_one_pos`: **`L(f₁₉, 1) > 0`.**
* `continuation_E19Q_one_pos`: **`L(19a1, 1) > 0`**: every continuation of `L(E, s)` to an open
  set containing `1` is real and positive at `1`; `analyticOrderAt_E19Q`: order of vanishing 0;
  `analyticRank_newform19`.

No named inputs. No `SiegelMetaplecticBSDDatum` is stated: the corpus has no tower statement at
level 19.

Classical sources: M. Eichler (1954), G. Shimura (1958); G. Ligozat (1975) for `X₀(19)`
(`[memory]`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.BSDLadder.Level19

open TauTrack.S56 TauTrack.BSDLadder.GenusOne

instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨prime_19⟩

/-! ### The newform -/

/-- The two lattices of level 19 and the table of `f₁₉` to `q⁴⁶`. -/
def data19 : HalfDiffData 19 where
  prime := prime_19
  a := gA
  b := gB
  an := an
  K := 46
  coeff_sub := coeff_phiZ_eq
  nine_le := by norm_num
  level_le := by norm_num
  an_one := by decide
  an_level := by decide
  sturm := by norm_num
  five_le := by norm_num
  hecke2 := by decide
  hecke3 := by decide

/-- **`f₁₉ = (θ_A − θ_B)/2`**, the cusp form of weight 2 on `Γ₀(19)`. -/
abbrev cusp19 : CuspForm ((CongruenceSubgroup.Gamma0 19).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
  data19.cusp

/-- **The newform of level 19**, as a TauCeti newform. -/
abbrev newform19 : Newform 19 2 := data19.newform

theorem coe_newform19 : ⇑newform19.toCuspForm = ⇑cusp19 := by rfl

/-- **The coefficients `a₀, …, a₄₆` of `f₁₉`.** -/
theorem qExpansion_cusp19_coeff_eq (m : ℕ) (hm : m ≤ 46) :
    (qExpansion 1 cusp19).coeff m = (an.getD m 0 : ℤ) :=
  data19.qExpansion_cusp_coeff_eq m hm

/-- **The Fricke sign of `f₁₉` is `−1`** (the sign of the functional equation is `+1`). -/
theorem frickeSign_newform19 : newform19.frickeSign data19.newform_χ = -1 :=
  data19.frickeSign_newform

/-! ### The curve -/

/-- The curve 19a1, `y² + y = x³ + x² − 9x − 15`, as an integral Weierstrass model. -/
abbrev curve19a1 : WeierstrassCurve ℤ := ⟨0, 1, 1, -9, -15⟩

/-- The discriminant of 19a1 is `−19³`. -/
@[simp]
theorem Δ_curve19a1 : curve19a1.Δ = -6859 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- **19a1 over `ℚ`.** -/
abbrev E19Q : WeierstrassCurve ℚ := curve19a1.baseChange ℚ

/-- 19a1 is an elliptic curve over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurve19a1 {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curve19a1.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve19a1, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-6859 : ℚ) (by norm_num)).map _

theorem curve19a1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve19a1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- The affine points of `y² + y = x³ + x² − 9x − 15` over `ℤ/p`. -/
abbrev Pts19 (p : ℕ) : Type :=
  {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 9 * q.1 - 15}

/-- `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + y = x³ + x² − 9x − 15}`. -/
theorem frobeniusTrace_curve19a1 (p : ℕ) [Fact p.Prime] :
    (curve19a1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) - Nat.card (Pts19 p) := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve19a1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

/-- The cubic has 2 affine points over `𝔽₂`. -/
theorem card19_two : Nat.card (Pts19 2) = 2 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- The cubic has 18 affine points over `𝔽₁₉`. -/
theorem card19_19 : Nat.card (Pts19 19) = 18 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `a₂(E) = 0`. -/
theorem frobeniusTrace_curve19a1_two :
    (curve19a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 0 := by
  rw [frobeniusTrace_curve19a1, card19_two]
  norm_num

/-- **`a₁₉(E) = 1`**: the reduction of 19a1 at 19 is split multiplicative. -/
theorem frobeniusTrace_curve19a1_19 :
    (curve19a1.map (Int.castRingHom (ZMod 19))).frobeniusTrace = 1 := by
  rw [frobeniusTrace_curve19a1, card19_19]
  norm_num

theorem not_dvd_Δ_curve19a1 {p : ℕ} (hp : p.Prime) (h19 : p ≠ 19) :
    ¬ (p : ℤ) ∣ curve19a1.Δ := by
  rw [Δ_curve19a1]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 3) hp prime_19 h19 (by norm_num)

/-! ### `X₀(19) = 19a1` and modularity -/

/-- **19a1 is parametrized by the theta series of level 19** with the cubic of `rel19`, has good
reduction outside 19, and its traces at 2 and 19 are those of `f₁₉`. -/
theorem genusOne19 : GenusOneCurve data19 P19 curve19a1 where
  rel := rel19
  gd := by decide
  b2 := by decide
  b4 := by decide
  b6 := by decide
  good := fun _ hp h ↦ not_dvd_Δ_curve19a1 hp h
  bad := by rw [Δ_curve19a1]; decide
  bad12 := by rw [Δ_curve19a1]; decide
  trace_two := by rw [frobeniusTrace_curve19a1_two]; decide
  trace_level := frobeniusTrace_curve19a1_19

/-- **The Eichler–Shimura relation for 19a1**: `a_p(E) = a_p(f₁₉)` at every prime `p`. -/
theorem traces19 (p : ℕ) [Fact p.Prime] :
    ((curve19a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp19).coeff p :=
  genusOne19.traces p

/-- **Modularity of 19a1**: `aₙ(E) = aₙ(f₁₉)` for every `n`. -/
theorem modularity19 (n : ℕ) : (E19Q.LFunction n : ℂ) = (qExpansion 1 cusp19).coeff n :=
  genusOne19.modularity n

/-- **`L(19a1, s)` has a continuation to all of `ℂ`.** -/
theorem exists_isContinuationOn_univ_E19Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E19Q.LFunction) F Set.univ :=
  genusOne19.exists_isContinuationOn_univ

/-- **Every continuation of `L(19a1, s)` agrees with `L(f₁₉, s)` on its domain.** -/
theorem continuation_E19Q_eq_L {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E19Q.LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos cusp19) U :=
  genusOne19.eqOn_L hF

/-! ### The central value -/

set_option maxRecDepth 100000 in
/-- The finite conditions for `f₁₉(it) > 0`. -/
theorem positive19 : HalfDiffPositive data19 where
  diag_a := gA_A_lt
  diag_b := gB_A_lt
  forty_le := by decide
  level_le := by norm_num
  finBound := by decide +kernel

/-- **`L(f₁₉, 1) = 2π∫₀^∞ f₁₉(it) dt` is real.** -/
theorem L_cusp19_one_eq_re :
    ModularForm.L two_pos cusp19 1 = (((ModularForm.L two_pos cusp19 1).re : ℝ) : ℂ) :=
  HalfDiffData.L_one_eq_re positive19

/-- **`L(f₁₉, 1) > 0`.** -/
theorem L_cusp19_one_pos : 0 < (ModularForm.L two_pos cusp19 1).re :=
  HalfDiffData.L_one_re_pos positive19

/-- **`L(19a1, 1) > 0`**: every continuation of `L(E, s)` to an open set containing `1` takes a
positive real value at `1`. -/
theorem continuation_E19Q_one_pos {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E19Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ F 1 = r :=
  genusOne19.continuation_one_pos positive19 hF h₁

/-- **The analytic rank of 19a1 is `0`**: every continuation of `L(E, s)` to an open set
containing `1` has order of vanishing `0` there. -/
theorem analyticOrderAt_E19Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E19Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = 0 :=
  genusOne19.analyticOrderAt_continuation positive19 hF h₁

/-- **The analytic rank of the newform of level 19 is `0`.** -/
theorem analyticRank_newform19 : newform19.analyticRank two_pos = 0 :=
  data19.analyticRank_newform positive19

end TauTrack.BSDLadder.Level19
