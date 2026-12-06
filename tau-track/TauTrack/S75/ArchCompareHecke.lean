module

public import TauTrack.S75.ArchCompareDedekind
public import TauTrack.S75.ArchByPartsHecke
import Mathlib.Tactic

/-!
# The archimedean term of an ideal class character in PaperLib's shape (S75)

For an ideal class character `χ ≠ 1` of a number field `K` the completion
`|d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} L(s, χ)` has the same gamma factor as `ζ_K`, so PaperLib's
archimedean term is `ζ_K`'s, `dedekindArchSide K`. Route B′'s archimedean term is the conj-even
pairing of the Riesz main term `heckeRieszMain K κ c (r₁ + r₂)`, with `κ = L'/L(1, χ)`, `c` the
finite part of `L'/L(·, χ)` at `0`, and `r₁ + r₂` the order of the zero of `L(·, χ)` at `0`.

This file shows the two agree once `c = −κ̄ + n(γ + log 2π) − log |d_K|`, `n = [K : ℚ]`
(`dedekindArchSide_eq_neg_rieszArchConj_heckeRieszMain`). That formula is the functional
equation at `s = 0`; it does two jobs, as for Dirichlet characters: it kills the term in `u'(0)`
(`c − c̄ − κ + κ̄ = 0`) and it turns `κ`, `c` into PaperLib's `2 log Q`.

The proof is `ζ_K`'s (`zetaPoleSide_add_dedekindArchSide`) without the poles:

* PaperLib's series at the real and complex places, shifted by one index, have our rates
  `2 + 2n + 1/2` and `1 + n + 1/2`;
* the shift leaves `(r₁ + r₂) ∫_0^∞ e^{−t/2} v`, which the zero of order `r₁ + r₂` at `0` absorbs;
* the constants close by `Σ(1/(n+2) − 1/(2n+2) − 1/(2n+3)) = −log 2` at each real place and the
  telescoping `Σ(1/(n+2) − 1/(n+1)) = −1` at each complex place.

Classical: Hecke (1918, 1920) for the functional equation of `L(s, χ)` for an ideal class
character; Weil (1952) for the explicit formula; Lang, *Algebraic Number Theory*, ch. XVII.
-/

@[expose] public section

namespace TauTrack.S75

open Complex MeasureTheory Set NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]

/-- PaperLib's archimedean term of `ζ_K`, split into the constant, the real places and the complex
places. -/
theorem dedekindArchSide_eq_split {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    dedekindArchSide K u =
      ((Real.log |(discr K : ℝ)| - nrRealPlaces K * Real.log Real.pi -
        2 * nrComplexPlaces K * Real.log (2 * Real.pi) : ℝ) : ℂ) * u 0 +
      (nrRealPlaces K : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel (1 / 2) 0 r) +
      (nrComplexPlaces K : ℂ) * (1 / (2 * (Real.pi : ℂ)) *
        ∫ r : ℝ, critFourier u r * gammaArchKernel 1 0 r) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg := integrable_critFourier hu hus
  have hgR := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    hu hus
  have hgC := integrable_critFourier_mul_gammaArchKernel (by norm_num : (0 : ℝ) < 1) le_rfl
    hu hus
  have hfun : (fun r ↦ critFourier u r * dedekindArchKernel K r) = fun r ↦
      ((Real.log |(discr K : ℝ)| - nrRealPlaces K * Real.log Real.pi -
        2 * nrComplexPlaces K * Real.log (2 * Real.pi) : ℝ) : ℂ) * critFourier u r +
      ((nrRealPlaces K : ℂ) * (critFourier u r * gammaArchKernel (1 / 2) 0 r) +
        (nrComplexPlaces K : ℂ) * (critFourier u r * gammaArchKernel 1 0 r)) := by
    ext r
    rw [dedekindArchKernel]
    ring
  rw [dedekindArchSide, hfun, integral_add, integral_add, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_critFourier hu hus]
  · field_simp
    ring
  all_goals first
    | exact hg.const_mul _
    | exact hgR.const_mul _
    | exact hgC.const_mul _
    | exact (hgR.const_mul _).add (hgC.const_mul _)

/-- **The finite part at `0` from the functional equation.** Let `ℓ₀`, `ℓ₁` be the logarithmic
derivatives of a completion `|d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} L(s)` at `0` and `1`, with
`ℓ₀ = −ℓ̄₁` (the functional equation and complex conjugation). If `ℓ₁` has `L`-part `κ` and `ℓ₀`
has finite part `c` (the gamma factors at `0` taken at `2` and `1`, after their poles cancel the
zero of `L`), then `c = −κ̄ + n(γ + log 2π) − log |d_K|`, `n = [K : ℚ]`. -/
theorem finitePart_eq_of_logDeriv_zero_eq_neg_conj (κ c ℓ₀ ℓ₁ : ℂ) (h01 : ℓ₀ = -conj ℓ₁)
    (h1 : ℓ₁ = (Real.log |(discr K : ℝ)| : ℂ) / 2 + nrRealPlaces K * logDeriv Gammaℝ 1 +
      nrComplexPlaces K * logDeriv Gammaℂ 1 + κ)
    (h0 : ℓ₀ = (Real.log |(discr K : ℝ)| : ℂ) / 2 + nrRealPlaces K * logDeriv Gammaℝ 2 +
      nrComplexPlaces K * logDeriv Gammaℂ 1 + c) :
    c = -conj κ + ((Module.finrank ℚ K : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) - Real.log |(discr K : ℝ)| : ℝ) := by
  rw [logDeriv_Gammaℝ_one_eq, logDeriv_Gammaℂ_one_eq] at h1
  rw [logDeriv_Gammaℝ_two_eq, logDeriv_Gammaℂ_one_eq] at h0
  rw [h1] at h01
  simp only [map_add, map_mul, map_sub, map_neg, map_div₀, Complex.conj_ofReal, map_natCast,
    map_ofNat] at h01
  have hn : (Module.finrank ℚ K : ℝ) = nrRealPlaces K + 2 * nrComplexPlaces K := by
    exact_mod_cast (card_add_two_mul_card_eq_rank K).symm
  have hlog : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  rw [hn, hlog]
  rw [hlog] at h01 h0
  push_cast at h01 h0 ⊢
  linear_combination h01 - h0

/-- **The two archimedean forms agree for an ideal class character.** If
`c = −κ̄ + n(γ + log 2π) − log |d_K|` with `n = [K : ℚ]`, then PaperLib's archimedean term of
`ζ_K` is minus route B′'s conj-even archimedean pairing of
`κ y − r₁ G(2,2)(y) − r₂ G(1,1)(y) − (c + (r₁ + r₂)(1 + log y))`. -/
theorem dedekindArchSide_eq_neg_rieszArchConj_heckeRieszMain (κ c : ℂ)
    (hc : c = -conj κ + ((Module.finrank ℚ K : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) - Real.log |(discr K : ℝ)| : ℝ))
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    dedekindArchSide K u =
      -rieszArchConj (heckeRieszMain K κ c ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ)) u := by
  have hR := hasSum_gammaArchSide_half hu hus
  have hC := hasSum_gammaArchSide_one hu hus
  have hO := hasSum_rieszArchConj_heckeRieszMain K κ c
    ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) hu hus
  -- shift PaperLib's series by one index; the rates become ours
  have hR' := (hasSum_nat_add_iff' 1).mpr hR
  have hC' := (hasSum_nat_add_iff' 1).mpr hC
  have hshR : ∀ n : ℕ, 2 * ((n + 1 : ℕ) : ℝ) + 1 / 2 = 2 + 2 * n + 1 / 2 := fun n ↦ by
    push_cast; ring
  have hshC : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) + 1 / 2 = 1 + 1 * n + 1 / 2 := fun n ↦ by
    push_cast; ring
  simp only [hshR, hshC, Finset.sum_range_one] at hR' hC'
  have hsum := ((hR'.mul_left (nrRealPlaces K : ℂ)).add
    (hC'.mul_left (nrComplexPlaces K : ℂ))).add hO
  have hT := ((Complex.hasSum_ofReal.mpr hasSum_neg_log_two).mul_left
    ((nrRealPlaces K : ℂ) * u 0)).add
    ((Complex.hasSum_ofReal.mpr hasSum_one_div_add_two_sub_one_div_add_one).mul_left
      ((nrComplexPlaces K : ℂ) * u 0))
  have huniq := hsum.unique (by
    convert hT using 1
    ext n
    push_cast
    ring)
  have hcc : conj c = -κ + ((Module.finrank ℚ K : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) - Real.log |(discr K : ℝ)| : ℝ) := by
    rw [hc, map_add, map_neg, Complex.conj_conj, Complex.conj_ofReal]
  have hn : (Module.finrank ℚ K : ℝ) = nrRealPlaces K + 2 * nrComplexPlaces K := by
    exact_mod_cast (card_add_two_mul_card_eq_rank K).symm
  have hlog : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_ne_zero
  obtain ⟨hI0, hJ0⟩ := integral_exp_neg_half_eq (fun t ↦ u t + u (-t))
  rw [hI0, hJ0] at huniq
  rw [dedekindArchSide_eq_split K hu hus]
  rw [hn, hlog] at hc hcc
  rw [hlog]
  push_cast at hc hcc huniq ⊢
  linear_combination huniq + (u 0 / 2 + deriv u 0) * hc + (u 0 / 2 - deriv u 0) * hcc

end TauTrack.S75
