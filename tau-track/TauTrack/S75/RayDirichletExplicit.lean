module

public import TauTrack.S75.RayRootRat
public import TauTrack.S75.ArchCompareDirichlet
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Tactic

/-!
# Dirichlet, ideal class and ray class: one explicit formula (S75, link B2)

Account `docs/ZETA-TATE-CONSOLIDATION.md` proves Weil's explicit formula three times in PaperLib's
shape: for primitive Dirichlet characters (§7.8, `dirichletExplicitFormula`), for ideal class
characters (§7.9, `heckeClassExplicitFormula`) and for primitive ray class characters (§7.10,
`exists_rayClassExplicitFormula`). The ray class formula is the general one. §7.10 already recovers
the ideal class formula from it (`heckeClassExplicitFormula_of_isRayCompletion`, conductor `1`).
This file recovers the Dirichlet formula from it at `K = ℚ`, so the three formulas are one.

For a primitive Dirichlet character `χ ≠ 1` of conductor `N`, let `ψ` be its primitive ray class
character (TauCeti's `toPrimitiveRayClassCharacter`). Then:
* `dirichletData_entireCompletion`: TauCeti's entire completion of the Dirichlet card is
  `N^{s/2} Λ(χ, s)`, which is every ray completion of `ψ`
  (`eq_completedLFunction_of_isRayCompletion`).
* `rayArchSide_rat`: the ray archimedean term of `ψ` is the Dirichlet one, from the parity of `χ`
  (`rayArchSide_dirichlet_even`, `rayArchSide_dirichlet_odd`).
* `rieszCoeff_toPrimitiveRayClassCharacter`: `Σ_{N𝔞 = n} ψ(𝔞)Λ(𝔞) = χ(n)Λ(n)`, from
  `L(ψ, s) = L(χ, s)` by logarithmic derivatives and the uniqueness of Dirichlet coefficients.
* `dirichletExplicitFormula_of_isRayCompletion`, `dirichletExplicitFormula_of_rayClass`: **the
  Dirichlet explicit formula is the ray class formula at `K = ℚ`.**
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter NumberField NumberField.InfinitePlace Set
open TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields TauCeti.PrimitiveDirichletCharacter
open scoped ComplexConjugate Topology LSeries.notation

namespace RayRootRat

variable (φ : PrimitiveDirichletCharacter)

/-- **TauCeti's entire completion of the Dirichlet card of `χ ≠ 1` is `N^{s/2} Λ(χ, s)`.** -/
theorem dirichletData_entireCompletion (hφ : φ ≠ 1) :
    (dirichletData φ.character φ.isPrimitive).entireCompletion =
      fun s ↦ ((φ.level : ℕ) : ℂ) ^ (s / 2) * φ.character.completedLFunction s := by
  have hχ := character_ne_one φ hφ
  have hD : Differentiable ℂ
      fun s ↦ ((φ.level : ℕ) : ℂ) ^ (s / 2) * φ.character.completedLFunction s := fun s ↦
    ((differentiableAt_id.div_const 2).const_cpow
      (.inl (Nat.cast_ne_zero.mpr φ.level.ne_zero))).mul
      (DirichletCharacter.differentiable_completedLFunction hχ s)
  have hpol : (dirichletData φ.character φ.isPrimitive).polarPolynomial = 1 := by
    rw [AnalyticLFunctionData.polarPolynomial_def, dirichletData_polarOrder_eq_zero _ _ hχ,
      Finsupp.prod_zero_index]
  rw [AnalyticLFunctionData.entireCompletion_def, hpol]
  simp only [Polynomial.eval_one, one_mul, dirichletData_completed]
  exact toMeromorphicNFOn_eq_self.mpr
    (AnalyticOnNhd.meromorphicNFOn fun z _ ↦ hD.analyticAt z)

/-- **The ray archimedean term of `ψ` is the Dirichlet archimedean term of `χ`.** -/
theorem rayArchSide_rat (u : ℝ → ℂ) :
    rayArchSide (nrRealPlaces ℚ - (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card)
        (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card (nrComplexPlaces ℚ)
        (Real.log (|(discr ℚ : ℝ)| *
          (Ideal.absNorm (toPrimitiveRayClassCharacter φ).conductor.finitePart : ℝ))) u =
      dirichletArchSide φ.character u := by
  rw [card_infinitePart_conductor, nrRealPlaces_rat, nrComplexPlaces_rat,
    absNorm_conductor_finitePart_toPrimitiveRayClassCharacter, Rat.numberField_discr]
  split_ifs with h
  · simpa using rayArchSide_dirichlet_even h u
  · simpa using rayArchSide_dirichlet_odd (φ.character.even_or_odd.resolve_left h) u

/-- On `Re s > 1`, the Riesz coefficients of `ψ` and the twisted von Mangoldt coefficients of `χ`
have the same Dirichlet series: both are `−L′/L(χ, s)`. -/
theorem LSeries_rieszCoeff_toPrimitiveRayClassCharacter (hφ : φ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (toPrimitiveRayClassCharacter φ).rieszCoeff s =
      LSeries ((fun n : ℕ ↦ φ.character n) * fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
        s := by
  have hχ := character_ne_one φ hφ
  have hψ : toPrimitiveRayClassCharacter φ ≠ 1 := fun h ↦
    hφ ((toPrimitiveRayClassCharacter_eq_one_iff φ).mp h)
  obtain ⟨F, hF⟩ := exists_isRayCompletion hψ
  have hL : heckeLFunctionC (toPrimitiveRayClassCharacter φ).character =
      φ.character.LFunction :=
    funext fun z ↦ heckeLFunctionC_toPrimitiveRayClassCharacter_apply φ (.inr hχ)
  have h := logDeriv_heckeLFunctionC_eq_neg_LSeries_rieszCoeff _ hF.eqOn_LSeries hs
  rw [hL, logDeriv_apply] at h
  have htw : LSeries ((fun n : ℕ ↦ φ.character n) *
      fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv φ.character.LFunction s / φ.character.LFunction s := by
    rw [φ.character.deriv_LFunction_eq_deriv_LSeries hs, φ.character.LFunction_eq_LSeries hs]
    exact φ.character.LSeries_twist_vonMangoldt_eq hs
  rw [htw]
  linear_combination h

/-- **Over `ℚ`, `Σ_{N𝔞 = n} ψ(𝔞)Λ(𝔞) = χ(n)Λ(n)`.** -/
theorem rieszCoeff_toPrimitiveRayClassCharacter (hφ : φ ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    (toPrimitiveRayClassCharacter φ).rieszCoeff n =
      φ.character n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  refine LSeries.eq_of_LSeries_eventually_eq (f := (toPrimitiveRayClassCharacter φ).rieszCoeff)
    (g := (fun n : ℕ ↦ φ.character n) * fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
    ?_ ?_ ?_ hn
  · exact (PrimitiveRayClassCharacter.LSeriesSummable_rieszCoeff _ h2).abscissaOfAbsConv_le
      |>.trans_lt (EReal.coe_lt_top _)
  · exact (φ.character.LSeriesSummable_twist_vonMangoldt h2).abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _)
  · filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    exact LSeries_rieszCoeff_toPrimitiveRayClassCharacter φ hφ (by simpa using hx)

/-- **The Dirichlet explicit formula is the ray class formula at `K = ℚ`**: a ray completion of
`ψ` satisfying §7.10's explicit formula gives §7.8's formula for `χ`. -/
theorem dirichletExplicitFormula_of_isRayCompletion (hφ : φ ≠ 1) {F : ℂ → ℂ}
    (hF : IsRayCompletion (toPrimitiveRayClassCharacter φ)
      (nrRealPlaces ℚ - (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card)
      (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card (nrComplexPlaces ℚ)
      (|(discr ℚ : ℝ)| *
        (Ideal.absNorm (toPrimitiveRayClassCharacter φ).conductor.finitePart : ℝ)) F)
    (hEF : ExplicitFormulaFor F (fun _ ↦ 0)
      (rayArchSide (nrRealPlaces ℚ - (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card)
        (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card (nrComplexPlaces ℚ)
        (Real.log (|(discr ℚ : ℝ)| *
          (Ideal.absNorm (toPrimitiveRayClassCharacter φ).conductor.finitePart : ℝ))))
      (toPrimitiveRayClassCharacter φ).rieszCoeff
      (fun n ↦ conj ((toPrimitiveRayClassCharacter φ).rieszCoeff n))) :
    DirichletExplicitFormula φ := by
  obtain rfl := eq_completedLFunction_of_isRayCompletion φ hφ hF
  rw [funext (rayArchSide_rat φ)] at hEF
  intro u hu hus
  rw [dirichletData_entireCompletion φ hφ, hEF u hu hus]
  congr 1
  unfold primeSide
  refine tsum_congr fun m ↦ ?_
  dsimp only
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [rieszCoeff_toPrimitiveRayClassCharacter φ hφ hm]

/-- **§7.8 from §7.10**: Weil's explicit formula for every primitive Dirichlet character `χ ≠ 1`,
as the ray class formula of `ψ` over `ℚ`. -/
theorem dirichletExplicitFormula_of_rayClass (hφ : φ ≠ 1) : DirichletExplicitFormula φ := by
  have hψ : toPrimitiveRayClassCharacter φ ≠ 1 := fun h ↦
    hφ ((toPrimitiveRayClassCharacter_eq_one_iff φ).mp h)
  obtain ⟨F, hF, hEF⟩ := exists_rayClassExplicitFormula hψ
  exact dirichletExplicitFormula_of_isRayCompletion φ hφ hF hEF

end RayRootRat

end TauTrack.S75
