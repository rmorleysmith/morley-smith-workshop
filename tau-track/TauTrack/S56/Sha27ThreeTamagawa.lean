module

public import TauTrack.S56.Sha27ThreeVelu
public import TauCeti.Data.Nat.Prime.IntCast
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Tactic.ITauto
import all Mathlib.Tactic.Inclusion.Core.ToSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LocalIndex
import all TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Terminal
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.S56.BSD27Local
import all TauTrack.S56.Sha27ThreeVelu
import Aesop.Search.Queue
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Invariance
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing

/-!
# The Tamagawa number of `27a1` at 3

S56, Ш[3] batch (`docs/RALPH-SHA3.md`, stage C1). For `E' : y² + y = x³ - 7` (Cremona's 27a1, the
target of Vélu's 3-isogeny out of 27a3, `Sha27ThreeVelu.lean`), the change of variables
`(u, r, s, t) = (1, 3, 0, 4)` gives the integral equation

`y² + 9y = x³ + 9x² + 27x`,

on which TauCeti's Tate algorithm stops at **`IV*`** over the integers of `ℚ₃`: `3 ∣ a₁`, `3² ∣ a₂`,
`3² ∣ a₃`, `3³ ∣ a₄`, `3⁴ ∣ a₆ = 0`, and `b₆ = a₃² + 4a₆ = 81` is not divisible by `3⁵`. The quadratic
of Step 8, `y² + a₃y - a₆ = y(y + 9)`, has the root `y = 0`, so the local index is 3.

## Main results

* `isTateTerminal_curve27a1_integer`: Tate's algorithm stops at `IV*`.
* `tamagawaNumberAt_curve27a1_primeThree`: **`c₃(27a1) = 3`**.

Compare `tamagawaNumberAt_curve27_primeThree` (`BSD27Local.lean`): `c₃(27a3) = 1`, type `II`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.WorkedExamples
open scoped WithZero

namespace TauTrack.S56.Sha27Three

open TauTrack.S52 TauTrack.S56

/-- The algebra structure `ℚ → ℚ_v` of the completion (as in `BSD27Local.lean`). -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion27' (v : HeightOneSpectrum ℤ) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

/-- The change of variables `(1, 3, 0, 4)` carrying `y² + y = x³ - 7` to `y² + 9y = x³ + 9x² + 27x`. -/
def changeIVStar : VariableChange ℤ := ⟨1, 3, 0, 4⟩

theorem changeIVStar_smul : changeIVStar • curve27a1 = ⟨0, 9, 9, 27, 0⟩ := by
  ext <;> simp [changeIVStar, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

/-- **Tate's algorithm stops at `IV*` for 27a1 over the integers of `ℚ₃`.** -/
theorem isTateTerminal_curve27a1_integer :
    ((changeIVStar • curve27a1).map
      (Int.castRingHom 𝒪[primeThree.adicCompletion ℚ])).IsTateTerminal 3 .IVStar := by
  have hirr := irreducible_three_integer
  have hdvd := Nat.prime_three.pow_dvd_intCast_iff
    (R := 𝒪[primeThree.adicCompletion ℚ]) (.of_ne_zero (by exact_mod_cast hirr.ne_zero))
    (by exact_mod_cast hirr.not_isUnit)
  have h := (isTateTerminal_map_iff (W := changeIVStar • curve27a1) (ϖ := (3 : ℤ))
    (Int.castRingHom 𝒪[primeThree.adicCompletion ℚ]) (s := .IVStar)
    (fun n x => by simpa using hdvd n x)).2
    (by
      rw [changeIVStar_smul]
      simp only [IsTateTerminal, b₆]
      norm_num)
  simpa using h

local instance finiteQuotientInt27' (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- **The Tamagawa number of `y² + y = x³ - 7` at 3 is 3.** -/
theorem tamagawaNumberAt_curve27a1_primeThree : E27Q'.tamagawaNumberAt primeThree = 3 := by
  classical
  let Kv := primeThree.adicCompletion ℚ
  let O := 𝒪[primeThree.adicCompletion ℚ]
  let C₀ : VariableChange ℤ := changeIVStar
  let W₀ : WeierstrassCurve O := (C₀ • curve27a1).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(3 : O)} :=
    irreducible_three_integer.maximalIdeal_eq
  have hW : W₀.baseChange Kv = (C₀.map (algebraMap ℤ Kv)) • (E27Q'.baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, E27Q', WeierstrassCurve.baseChange, map_map, e1, e2, map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (primeThree.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[primeThree.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField (valuation (primeThree.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[primeThree.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW]
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal 3 .IVStar := by
    rw [hint]
    exact isTateTerminal_curve27a1_integer
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv) (valuation (primeThree.adicCompletion ℚ)) hϖ
    (s := .IVStar) hterm]
  have h3 : W₀.tateLocalIndex 3 .IVStar = 3 := by
    refine tateLocalIndex_IVStar_of_hasTateYRoot ⟨0, dvd_zero _, ?_⟩
    have ha : (changeIVStar • curve27a1).a₃ = 9 ∧ (changeIVStar • curve27a1).a₆ = 0 := by
      rw [changeIVStar_smul]; exact ⟨rfl, rfl⟩
    simp only [W₀, C₀, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₆, ha.1, ha.2]
    simp
  have h4 : (integralModel O (W₀.baseChange Kv)).tateLocalIndex 3 .IVStar = 3 := by
    rw [hint]; exact h3
  exact h4

end TauTrack.S56.Sha27Three
