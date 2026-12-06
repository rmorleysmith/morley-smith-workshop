module

public import TauTrack.S75.HeckeRayXi
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.RayClass
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
public import TauCeti.NumberTheory.DirichletCharacter.Even
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Tactic

/-!
# The root number `W(ψ)` at `K = ℚ` is Mathlib's Dirichlet root number (S75, calibration)

Account `docs/ZETA-TATE-CONSOLIDATION.md` §7.10 builds Hecke's completion of `L(s, ψ)` for every
primitive ray class character `ψ` of a number field, with root number
`W(ψ) = (−i)^{|S|} τ(χ, y₀) conj N(y₀^p)/(√N𝔣 |N(y₀^p)|) · ψ(y₀𝔣𝔡)` (`rayRootNumber`). This file
checks it at `K = ℚ` against Mathlib's independent construction for Dirichlet characters.

For a primitive Dirichlet character `χ ≠ 1` of conductor `N`, let `ψ` be its primitive ray class
character (TauCeti's `toPrimitiveRayClassCharacter`). Then:
* the ray gamma factor is `N^{s/2}` times Mathlib's `gammaFactor χ` (`rayGammaFactor_rat`): one
  real place, in the conductor exactly when `χ` is odd, and `d_ℚ = 1`;
* every ray completion of `ψ` is `N^{s/2} Λ(χ, s)`, with `Λ` Mathlib's `completedLFunction`
  (`eq_completedLFunction_of_isRayCompletion`);
* every root number of a ray completion of `ψ` is Mathlib's `rootNumber χ =
  τ(χ)/(i^a √N)` (`root_eq_rootNumber_of_isRayCompletion`), and in particular
  `rayRootNumber ψ = rootNumber χ` (`rayRootNumber_toPrimitiveRayClassCharacter`).

The proof compares functional equations. Mathlib's reads
`Λ(χ, 1 − s) = N^{s − 1/2} rootNumber χ · Λ(χ⁻¹, s)`; with `conj Λ(χ, s̄) = Λ(χ⁻¹, s)` (TauCeti's
`LFunction_inv_conj` and `Gammaℝ_conj`) it becomes `F(1 − s) = rootNumber χ · conj F(s̄)` for
`F = N^{s/2} Λ(χ, ·)`, and a ray completion has only one root number
(`IsRayCompletion.root_unique`).

So the Gauss sum of TauCeti's Größencharakter at the parameter `y₀`, the sign `(−i)^{|S|}`, the
factor `conj N(y₀^p)/|N(y₀^p)|` and the twist `ψ(y₀𝔣𝔡)` together give `τ(χ)/(i^a √N)` with
Mathlib's standard additive character: the two conventions agree.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter NumberField NumberField.InfinitePlace Set
open TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields TauCeti.PrimitiveDirichletCharacter
open scoped ComplexConjugate Topology

namespace RayRootRat

/-! ### Mathlib's completed Dirichlet `L`-function under conjugation -/

section Conj

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
theorem gammaFactor_inv (s : ℂ) : χ⁻¹.gammaFactor s = χ.gammaFactor s := by
  unfold DirichletCharacter.gammaFactor
  by_cases h : χ.Even
  · rw [ite_eq_left (χ.even_inv_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h (χ.even_inv_iff.mp h')), ite_eq_right h]

omit [NeZero N] in
theorem conj_gammaFactor_conj (s : ℂ) : conj (χ.gammaFactor (conj s)) = χ.gammaFactor s := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def, h.gammaFactor_def, Gammaℝ_conj, conj_conj]
  · rw [h.gammaFactor_def, h.gammaFactor_def, show conj s + 1 = conj (s + 1) by simp,
      Gammaℝ_conj, conj_conj]

omit [NeZero N] in
theorem gammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)

/-- On `Re s > 0`, `Λ(χ, s) = gammaFactor χ s · L(χ, s)`. -/
theorem completedLFunction_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    χ.completedLFunction s = χ.gammaFactor s * χ.LFunction s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  rw [χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0),
    mul_div_cancel₀ _ (gammaFactor_ne_zero_of_re_pos χ hs)]

/-- **`conj Λ(χ, s̄) = Λ(χ⁻¹, s)`** for `χ ≠ 1`: both sides are entire and agree on `Re s > 0`. -/
theorem conj_completedLFunction_conj (hχ : χ ≠ 1) (s : ℂ) :
    conj (χ.completedLFunction (conj s)) = χ⁻¹.completedLFunction s := by
  have hF : Differentiable ℂ fun s ↦ conj (χ.completedLFunction (conj s)) := by
    intro z
    have h := ((DirichletCharacter.differentiable_completedLFunction hχ) (conj z)).conj_conj
    rw [conj_conj] at h
    exact h
  have hG : Differentiable ℂ χ⁻¹.completedLFunction :=
    DirichletCharacter.differentiable_completedLFunction (inv_ne_one.mpr hχ)
  have heq := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hF.analyticAt z)
    (fun z _ ↦ hG.analyticAt z) (z₀ := 1) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0 : ℝ) < (1 : ℂ).re by norm_num)] with z hz
      have hz' : 0 < (conj z).re := by rwa [conj_re]
      have hL := χ.LFunction_inv_conj (s := conj z) (.inr hχ)
      rw [conj_conj] at hL
      rw [completedLFunction_eq_of_re_pos χ hz', completedLFunction_eq_of_re_pos _ hz, map_mul,
        conj_gammaFactor_conj, gammaFactor_inv, hL])
  exact congrFun heq s

end Conj

/-! ### The ray class character of a primitive Dirichlet character -/

section Rat

variable (φ : PrimitiveDirichletCharacter)

theorem nrRealPlaces_rat : nrRealPlaces ℚ = 1 :=
  nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

theorem nrComplexPlaces_rat : nrComplexPlaces ℚ = 0 :=
  nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

open scoped Classical in
/-- The conductor of `ψ` contains the real place of `ℚ` exactly when `χ` is odd. -/
theorem card_infinitePart_conductor :
    (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card =
      if φ.character.Even then 0 else 1 := by
  split_ifs with h
  · exact Finset.card_eq_zero.mpr
      ((infinitePart_conductor_toPrimitiveRayClassCharacter_eq_empty_iff φ).mpr h)
  · have hne : (toPrimitiveRayClassCharacter φ).conductor.infinitePart.Nonempty :=
      Finset.nonempty_of_ne_empty
        ((infinitePart_conductor_toPrimitiveRayClassCharacter_eq_empty_iff φ).not.mpr h)
    have hle : (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card ≤ 1 := by
      exact (Finset.card_le_univ _).trans nrRealPlaces_rat.le
    have hpos := hne.card_pos
    omega

/-- **The ray gamma factor of `ψ` is `N^{s/2}` times Mathlib's gamma factor of `χ`.** -/
theorem rayGammaFactor_rat (s : ℂ) :
    rayGammaFactor (nrRealPlaces ℚ - (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card)
        (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card (nrComplexPlaces ℚ)
        (|(discr ℚ : ℝ)| *
          (Ideal.absNorm (toPrimitiveRayClassCharacter φ).conductor.finitePart : ℝ)) s =
      ((φ.level : ℕ) : ℂ) ^ (s / 2) * φ.character.gammaFactor s := by
  rw [card_infinitePart_conductor, nrRealPlaces_rat, nrComplexPlaces_rat,
    absNorm_conductor_finitePart_toPrimitiveRayClassCharacter, Rat.numberField_discr,
    rayGammaFactor]
  split_ifs with h
  · rw [h.gammaFactor_def]
    simp
  · rw [(φ.character.even_or_odd.resolve_left h).gammaFactor_def]
    simp

theorem character_ne_one (hφ : φ ≠ 1) : φ.character ≠ 1 := fun h ↦
  hφ ((character_eq_one_iff φ).mp h)

/-- **Every ray completion of `ψ` is `N^{s/2} Λ(χ, s)`**, with `Λ` Mathlib's completed Dirichlet
`L`-function. -/
theorem eq_completedLFunction_of_isRayCompletion (hφ : φ ≠ 1) {F : ℂ → ℂ}
    (hF : IsRayCompletion (toPrimitiveRayClassCharacter φ)
      (nrRealPlaces ℚ - (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card)
      (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card (nrComplexPlaces ℚ)
      (|(discr ℚ : ℝ)| *
        (Ideal.absNorm (toPrimitiveRayClassCharacter φ).conductor.finitePart : ℝ)) F) :
    F = fun s ↦ ((φ.level : ℕ) : ℂ) ^ (s / 2) * φ.character.completedLFunction s := by
  have hχ := character_ne_one φ hφ
  have hN : ((φ.level : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr φ.level.ne_zero
  have hG : Differentiable ℂ
      fun s ↦ ((φ.level : ℕ) : ℂ) ^ (s / 2) * φ.character.completedLFunction s := fun s ↦
    ((differentiableAt_id.div_const 2).const_cpow (.inl hN)).mul
      (DirichletCharacter.differentiable_completedLFunction hχ s)
  refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hF.differentiable.analyticAt z)
    (fun z _ ↦ hG.analyticAt z) (z₀ := 1) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (0 : ℝ) < (1 : ℂ).re by norm_num)] with z hz
  rw [hF.eq_of_re_pos z hz, rayGammaFactor_rat,
    heckeLFunctionC_toPrimitiveRayClassCharacter_apply φ (.inr hχ),
    completedLFunction_eq_of_re_pos _ hz, mul_assoc]

/-- **Every root number of a ray completion of `ψ` is Mathlib's `rootNumber χ`.** -/
theorem root_eq_rootNumber_of_isRayCompletion (hφ : φ ≠ 1) {F : ℂ → ℂ}
    (hF : IsRayCompletion (toPrimitiveRayClassCharacter φ)
      (nrRealPlaces ℚ - (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card)
      (toPrimitiveRayClassCharacter φ).conductor.infinitePart.card (nrComplexPlaces ℚ)
      (|(discr ℚ : ℝ)| *
        (Ideal.absNorm (toPrimitiveRayClassCharacter φ).conductor.finitePart : ℝ)) F)
    {W : ℂ} (hW : ∀ s, F (1 - s) = W * conj (F (conj s))) :
    W = φ.character.rootNumber := by
  have hχ := character_ne_one φ hφ
  have hψ : toPrimitiveRayClassCharacter φ ≠ 1 := fun h ↦
    hφ ((toPrimitiveRayClassCharacter_eq_one_iff φ).mp h)
  have hN : ((φ.level : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr φ.level.ne_zero
  refine hF.root_unique hψ hW (fun s ↦ ?_)
  rw [eq_completedLFunction_of_isRayCompletion φ hφ hF]
  dsimp only
  have hpow : ((φ.level : ℕ) : ℂ) ^ ((1 - s) / 2) * ((φ.level : ℕ) : ℂ) ^ (s - 1 / 2) =
      ((φ.level : ℕ) : ℂ) ^ (s / 2) := by
    rw [← cpow_add _ _ hN]
    congr 1
    ring
  rw [φ.isPrimitive.completedLFunction_one_sub s, map_mul, conj_natCast_cpow_conj_div_two,
    conj_completedLFunction_conj _ hχ]
  linear_combination (φ.character.rootNumber * φ.character⁻¹.completedLFunction s) * hpow

/-- **Calibration: `W(ψ)` is Mathlib's Dirichlet root number** `τ(χ)/(i^a √N)` for every
primitive Dirichlet character `χ ≠ 1`. Over `ℚ` the conductor of `ψ` is never `1`. -/
theorem rayRootNumber_toPrimitiveRayClassCharacter (hφ : φ ≠ 1) :
    rayRootNumber (toPrimitiveRayClassCharacter φ) = φ.character.rootNumber := by
  have hψ1 : (toPrimitiveRayClassCharacter φ).conductor ≠ Modulus.one ℚ := by
    intro h
    have hl := absNorm_conductor_finitePart_toPrimitiveRayClassCharacter φ
    rw [h] at hl
    have h1 : ((φ.level : ℕ)) = 1 := by simpa using hl.symm
    exact character_ne_one φ hφ (DirichletCharacter.level_one' _ h1)
  exact root_eq_rootNumber_of_isRayCompletion φ hφ (isRayCompletion_rayXi hψ1)
    (rayXi_one_sub hψ1)

end Rat

end RayRootRat

end TauTrack.S75
