module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# S75: PaperLib's explicit-formula ingredients for `ζ` are ours

The project states the Weil explicit formula for `ζ` in PaperLib's shape (`ZetaExplicitFormula`),
first as a named input citing the proof in PaperLib (DeepMind formal-papers), an external Lean
library on Mathlib and TauCeti that is not a dependency here; it is now proved on our pin
(`S75/ArchCompare.lean`). PaperLib states the formula for a record `F : SelbergLFunction`, and its
`riemannZeta` record has `funVal := riemannZeta`, `poleOrder := 1`, `conductor := π^{−1/2}`, one
gamma factor with `gammaScale = 1/2`, `gammaShift = 0`, and
`logDerivCoeff n := Λ(n) / log n`. This file copies PaperLib's definitions with the record's
fields substituted literally (so that they can be compared by eye with PaperLib's text) and proves
that each is the object our statement uses.

* `puncturedLimit`: PaperLib's `desingularizedEval`, the limit along the punctured
  neighbourhood `𝓝[≠] s`.
* `paperXiZeta_eq`: **PaperLib's `xiFunction riemannZeta` is TauCeti's `zetaEntireCompletion`**
  (`s(s − 1)Λ(s)`, twice Riemann's `ξ`) at every point, including the poles `0, 1` and the
  trivial zeros, where PaperLib's raw product takes Mathlib's junk values and the limit repairs
  them.
* `paperGenVonMangoldtZeta_eq`: PaperLib's `genVonMangoldt riemannZeta` is von Mangoldt's `Λ`.
* `paperArchKernelZeta_eq`: PaperLib's archimedean kernel for `ζ` is
  `−log π + ½(ψ(¼ + ir/2) + conj ψ(¼ + ir/2))`, that is `−log π + Re ψ(¼ + ir/2)`.

Classical: Riemann (1859) for `ξ`; Weil (1952, *Sur les « formules explicites »*) for the
explicit formula with this archimedean term. S75, the citation check of the named input.
-/

open Complex Filter Topology

@[expose] public section

namespace TauTrack.S75

/-- PaperLib's `desingularizedEval`, copied: the limit along the punctured neighbourhood. -/
noncomputable def puncturedLimit (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin s {s}ᶜ) g

/-- PaperLib's `rawXiFunction riemannZeta`, with the record's fields substituted literally. -/
noncomputable def paperRawXiZeta (s : ℂ) : ℂ :=
  s ^ 1 * (s - 1) ^ 1 * (((((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) ^ s *
    ∏ _j : Fin 1, Complex.Gamma (((1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ))) * riemannZeta s)

/-- PaperLib's `xiFunction riemannZeta`. -/
noncomputable def paperXiZeta (s : ℂ) : ℂ := puncturedLimit paperRawXiZeta s

/-- Away from `0`, `1` and the zeros of `Gammaℝ`, PaperLib's raw product is
`zetaEntireCompletion`. -/
theorem paperRawXiZeta_eq_of_ne {t : ℂ} (h0 : t ≠ 0) (h1 : t ≠ 1) (hG : Gammaℝ t ≠ 0) :
    paperRawXiZeta t = TauCeti.LFunctions.zetaEntireCompletion t := by
  have hpow : (((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) ^ t = (Real.pi : ℂ) ^ (-t / 2) := by
    rw [← cpow_mul_ofReal_nonneg Real.pi_pos.le]
    congr 1
    push_cast
    ring
  have harg : ((1 / 2 : ℝ) : ℂ) * t + ((0 : ℝ) : ℂ) = t / 2 := by push_cast; ring
  have hG' : (Real.pi : ℂ) ^ (-t / 2) * Complex.Gamma (t / 2) = Gammaℝ t := (Gammaℝ_def t).symm
  rw [paperRawXiZeta, hpow, harg, Fin.prod_univ_one, hG', riemannZeta_def_of_ne_zero h0,
    TauCeti.LFunctions.zetaEntireCompletion_eq_mul h0 h1]
  field_simp

/-- The exceptional points `0`, `1` and the zeros of `Gammaℝ` are isolated: a punctured
neighbourhood of any point avoids them. -/
theorem eventually_ne_exceptional_paperXi (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, t ≠ 0 ∧ t ≠ 1 ∧ Gammaℝ t ≠ 0 := by
  set h : ℂ → ℂ := fun t ↦ t * (t - 1) * (Gammaℝ t)⁻¹ with hh_def
  have hd : Differentiable ℂ h :=
    ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_Gammaℝ_inv)
  have h2 : h 2 ≠ 0 := by
    have hG2 : Gammaℝ 2 ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
    simp only [hh_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero (by norm_num)) (inv_ne_zero hG2)
  have hev : ∀ᶠ t in 𝓝[≠] s, h t ≠ 0 := by
    rcases (hd.analyticAt s).eventually_eq_zero_or_eventually_ne_zero with hz | hz
    · exfalso
      have hon : AnalyticOnNhd ℂ h Set.univ := fun z _ ↦ hd.analyticAt z
      exact h2 (hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ s) hz (Set.mem_univ 2))
    · exact hz
  filter_upwards [hev] with t ht
  simp only [hh_def, ne_eq, mul_eq_zero, inv_eq_zero, sub_eq_zero, not_or] at ht
  exact ⟨ht.1.1, ht.1.2, ht.2⟩

/-- **PaperLib's `ξ` for `ζ` is TauCeti's `zetaEntireCompletion`**, at every point. -/
theorem paperXiZeta_eq : paperXiZeta = TauCeti.LFunctions.zetaEntireCompletion := by
  funext s
  have heq : paperRawXiZeta =ᶠ[𝓝[≠] s] TauCeti.LFunctions.zetaEntireCompletion := by
    filter_upwards [eventually_ne_exceptional_paperXi s] with t ht
    exact paperRawXiZeta_eq_of_ne ht.1 ht.2.1 ht.2.2
  have hcont : Tendsto TauCeti.LFunctions.zetaEntireCompletion (𝓝[≠] s)
      (𝓝 (TauCeti.LFunctions.zetaEntireCompletion s)) :=
    (TauCeti.LFunctions.differentiable_zetaEntireCompletion.continuous.tendsto s).mono_left
      nhdsWithin_le_nhds
  exact (hcont.congr' heq.symm).limUnder_eq

/-- PaperLib's `genVonMangoldt riemannZeta` is von Mangoldt's `Λ`, at every `n`. -/
theorem paperGenVonMangoldtZeta_eq (n : ℕ) :
    (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ) * (Real.log n : ℂ) =
      (ArithmeticFunction.vonMangoldt n : ℂ) := by
  by_cases hl : Real.log n = 0
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      le_antisymm (hl ▸ ArithmeticFunction.vonMangoldt_le_log)
        ArithmeticFunction.vonMangoldt_nonneg
    simp [hΛ]
  · exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr hl)

/-- PaperLib's archimedean kernel for `ζ`, with the fields substituted literally. -/
noncomputable def paperArchKernelZeta (r : ℝ) : ℂ :=
  2 * (Real.log (Real.pi ^ (-(1 / 2 : ℝ))) : ℂ) +
    ∑ _j : Fin 1, (((1 / 2 : ℝ) : ℂ)) *
      (Complex.digamma (((1 / 2 : ℝ) : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + ((0 : ℝ) : ℂ)) +
        starRingEnd ℂ (Complex.digamma
          (((1 / 2 : ℝ) : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + ((0 : ℝ) : ℂ))))

/-- **The kernel is `−log π + Re ψ(1/4 + ir/2)`**, in the form the project uses. -/
theorem paperArchKernelZeta_eq (r : ℝ) :
    paperArchKernelZeta r = -(Real.log Real.pi : ℂ) + (1 / 2 : ℂ) *
      (Complex.digamma (1 / 4 + Complex.I * (r : ℂ) / 2) +
        starRingEnd ℂ (Complex.digamma (1 / 4 + Complex.I * (r : ℂ) / 2))) := by
  have harg : ((1 / 2 : ℝ) : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + ((0 : ℝ) : ℂ) =
      1 / 4 + Complex.I * (r : ℂ) / 2 := by
    push_cast
    ring
  have hlog : (2 : ℂ) * (Real.log (Real.pi ^ (-(1 / 2 : ℝ))) : ℂ) = -(Real.log Real.pi : ℂ) := by
    rw [Real.log_rpow Real.pi_pos]
    push_cast
    ring
  have hhalf : (((1 / 2 : ℝ) : ℂ)) = 1 / 2 := by push_cast; ring
  rw [paperArchKernelZeta, Fin.sum_univ_one, harg, hlog, hhalf]

end TauTrack.S75
