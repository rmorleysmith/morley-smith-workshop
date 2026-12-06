module

public import TauCeti.Analysis.Complex.Hadamard.Riesz
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.RemainderMellin
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Riesz.Gamma
public import TauCeti.NumberTheory.LFunctions.Hecke.ModulusOne
public import TauCeti.NumberTheory.LFunctions.Hecke.RieszRemainder
import Mathlib.Tactic
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.MellinTransform.PowerLog
import TauCeti.Analysis.MellinTransform.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation.Nonvanishing
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Mellin

/-!
# The first Riesz explicit formula for an ideal class character (S75)

Let `ψ ≠ 1` be a primitive ray class character of a number field `K` of conductor one, that is,
a character of the ideal class group, with `L = L(s, ψ)` its Hecke L-function. Let `r₁`, `r₂`
be the numbers of real and complex places and `m = r₁ + r₂`. For `y ≥ 1` the first Riesz
remainder `R_ψ(y) = Σ_{N𝔞 ≤ y} ψ(𝔞) Λ(𝔞) (y/N𝔞 − 1) + y L′/L(1)` satisfies
`R_ψ(y) = Σ_ρ m_ρ y^ρ / (ρ(1 − ρ)) + r₁ G(2,2)(y) + r₂ G(1,1)(y) + c + m(1 + log y)`,
where `ρ` runs over the zeros of the completion `F`, `G(a,d)` is the gamma correction of the
poles `−(a + dn)`, and `c` is the finite part of `L′/L` at `0`.

The completion enters only through the hypotheses `hd`, `ho`, `hσ`, `hF0`, `hF1`, `hlog`,
`hlog1` and `hc` of `rieszRemainder_eq_heckeRieszZeroSide_of`: `F` is entire of order at most
one, its zeros lie in `Re s ≤ 1`, `F(0) F(1) ≠ 0`, and
`F′/F = (log d)/2 + r₁ Γ_ℝ′/Γ_ℝ + r₂ Γ_ℂ′/Γ_ℂ + L′/L` on `Re s > 1` and at `1`, with
`F′/F(0) = (log d)/2 + r₁ Γ_ℝ′/Γ_ℝ(2) + r₂ Γ_ℂ′/Γ_ℂ(1) + c`. The last identity says that `c` is
the finite part of `L′/L` at `0`, since the finite parts of `Γ_ℝ′/Γ_ℝ` and `Γ_ℂ′/Γ_ℂ` at `0` are
their values at `2` and `1`, and that the poles at `0` cancel: `L` vanishes there to the total
pole order `m` of the gamma factors. The formula will be instantiated by Hecke's completion
`|d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} L(s, ψ)` of an ideal class character.

The proof is TauCeti's, transposed: Mellin uniqueness
(`eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine`) on the line `Re s = 2`, matching the
prime side, `PrimitiveRayClassCharacter.integrableOn_rieszRemainder_mul_cpow` with the Mellin
value below, against the Hadamard zero series, the gamma corrections and the origin term. The
templates are `PrimitiveDirichletCharacter.rieszRemainder_eq_rieszZeroSide` (Dirichlet) and
`PrimitiveRayClassCharacter.rieszRemainder_one_eq_dedekindZetaRieszZeroSide` (Dedekind).

## Main results

* `integrableOn_and_integral_rieszRemainder_mul_cpow_of_eqOn`: for `ψ ≠ 1`, if `L` is the
  Dirichlet series on `Re s > 1` and is analytic and nonzero at `1`, then
  `∫_1^∞ R_ψ(y) y^{−s−1} dy = rieszRemainderMellin L s` on `Re s > 1`.
* `integral_rieszRemainder_mul_cpow_hecke`: the same for conductor one, given `L(1, ψ) ≠ 0`.
* `rieszRemainder_eq_heckeRieszZeroSide_of`: the explicit formula from an abstract completion.

Classical: Hecke (1918, 1920) for the analytic continuation and functional equation of
`L(s, ψ)`; the explicit formula in this smoothing goes back to Riemann, von Mangoldt and Landau.
-/

@[expose] public section

namespace TauTrack.S75

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Set
open TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

/-! ### Part 1: the Mellin transform of the Hecke remainder -/

/-- Where the Hecke L-function of `ψ` is its Dirichlet series on `Re s > 1`, its logarithmic
derivative there is minus the Dirichlet series of the Riesz coefficients of `ψ`. -/
theorem logDeriv_heckeLFunctionC_eq_neg_LSeries_rieszCoeff (ψ : PrimitiveRayClassCharacter K)
    (hL : EqOn (heckeLFunctionC ψ.character)
      (LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction))
      {s | 1 < s.re}) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (heckeLFunctionC ψ.character) s = -LSeries ψ.rieszCoeff s := by
  set w := ψ.character.toUnitaryIdealWeight
  have heq : heckeLFunctionC ψ.character =ᶠ[𝓝 s]
      LSeries (normCoeff K w.toIdealArithmeticFunction) :=
    hL.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
  have habs : idealAbscissaOfAbsConv K w.toIdealArithmeticFunction < s.re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (f := w.toIdealArithmeticFunction) (C := 1)
      (fun I ↦ by simpa using w.norm_le_one I) hs
  have hsum := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
  have hlog := w.val.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform (s := s) (by
    rwa [← w.toIdealArithmeticFunction_eq_val])
  rw [← w.toIdealArithmeticFunction_eq_val, ← LSeries_normCoeff K hsum] at hlog
  rw [(logDeriv_congr_nhds heq).eq_of_nhds, hlog, PrimitiveRayClassCharacter.rieszCoeff_def]

/-- Where the Hecke L-function of `ψ` is its Dirichlet series, it does not vanish on
`Re s > 1`. -/
theorem heckeLFunctionC_ne_zero_of_eqOn (ψ : PrimitiveRayClassCharacter K)
    (hL : EqOn (heckeLFunctionC ψ.character)
      (LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction))
      {s | 1 < s.re}) {s : ℂ} (hs : 1 < s.re) :
    heckeLFunctionC ψ.character s ≠ 0 := by
  rw [hL hs, ← continuedLFunctionOfWeight_eq_LSeries _ hs]
  exact continuedLFunctionOfWeight_ne_zero_of_one_lt_re _ hs

/-- **The Mellin transform of the Hecke remainder.** For `ψ ≠ 1` whose L-function is its
Dirichlet series on `Re s > 1` and is analytic and nonzero at `1`, the upper Mellin integral
of the first Riesz remainder converges absolutely on `Re s > 1` and equals
`rieszRemainderMellin L s`. -/
theorem integrableOn_and_integral_rieszRemainder_mul_cpow_of_eqOn
    (ψ : PrimitiveRayClassCharacter K) (hψ : ψ ≠ 1)
    (hL : EqOn (heckeLFunctionC ψ.character)
      (LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction))
      {s | 1 < s.re})
    (ha : AnalyticAt ℂ (heckeLFunctionC ψ.character) 1)
    (h1 : heckeLFunctionC ψ.character 1 ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ ↦ ψ.rieszRemainder y * (y : ℂ) ^ (-s - 1)) (Ioi 1) ∧
      ∫ y in Ioi (1 : ℝ), ψ.rieszRemainder y * (y : ℂ) ^ (-s - 1) =
        rieszRemainderMellin (heckeLFunctionC ψ.character) s := by
  set L := heckeLFunctionC ψ.character with hLdef
  have hord : meromorphicOrderAt L 1 = 0 :=
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h1
  have hFP : logDerivFinitePart L 1 = logDeriv L 1 := ha.logDerivFinitePart_eq_logDeriv h1
  have hLS : LSeries ψ.rieszCoeff s = -logDeriv L s := by
    rw [logDeriv_heckeLFunctionC_eq_neg_LSeries_rieszCoeff ψ hL hs, neg_neg]
  have h := (meromorphic_heckeLFunctionC ψ.character)
    |>.integrableOn_and_integral_rieszSum_add_mul_cpow_eq_rieszRemainderMellin hs
      (ψ.LSeriesSummable_rieszCoeff hs) hLS (analyticOnNhd_heckeLFunctionC _ s hs)
      (heckeLFunctionC_ne_zero_of_eqOn ψ hL hs)
  have hfun : (fun y : ℝ ↦ (rieszSum ψ.rieszCoeff y +
      ((logDerivFinitePart L 1 - (meromorphicOrderAt L 1).untop₀) * y +
        (meromorphicOrderAt L 1).untop₀ * y * Real.log y)) * (y : ℂ) ^ (-s - 1)) =
      fun y ↦ ψ.rieszRemainder y * (y : ℂ) ^ (-s - 1) := by
    funext y
    rw [PrimitiveRayClassCharacter.rieszRemainder_of_ne_one ψ hψ, hord, hFP]
    simp only [WithTop.untop₀_zero, Int.cast_zero, sub_zero, zero_mul, add_zero]
    ring
  rwa [hfun] at h

/-- A character of the ideal class group: its Hecke L-function is entire and is its Dirichlet
series on `Re s > 1`. -/
theorem eqOn_LSeries_and_analyticAt_of_conductor_eq_one (ψ : PrimitiveRayClassCharacter K)
    (hψ : ψ ≠ 1) (hmod : ψ.conductor = Modulus.one K) :
    EqOn (heckeLFunctionC ψ.character)
      (LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction))
      {s | 1 < s.re} ∧ ∀ s, AnalyticAt ℂ (heckeLFunctionC ψ.character) s := by
  obtain ⟨𝔣, χ, hχ⟩ := ψ
  change 𝔣 = Modulus.one K at hmod
  subst hmod
  have hne : χ ≠ 1 := fun h ↦ hψ ((PrimitiveRayClassCharacter.character_eq_one_iff _).mp h)
  exact ⟨fun s hs ↦ heckeLFunctionC_eq_LSeries_of_modulus_one χ hs,
    analyticAt_heckeLFunctionC_of_modulus_one hne⟩

/-- **The Mellin transform of the remainder of an ideal class character.** For `ψ ≠ 1` of
conductor one with `L(1, ψ) ≠ 0`, `∫_1^∞ R_ψ(y) y^{−s−1} dy = rieszRemainderMellin L s` on
`Re s > 1`. -/
theorem integral_rieszRemainder_mul_cpow_hecke (ψ : PrimitiveRayClassCharacter K) (hψ : ψ ≠ 1)
    (hmod : ψ.conductor = Modulus.one K) (h1 : heckeLFunctionC ψ.character 1 ≠ 0)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ y in Set.Ioi (1 : ℝ), ψ.rieszRemainder y * (y : ℂ) ^ (-s - 1) =
      rieszRemainderMellin (heckeLFunctionC ψ.character) s := by
  obtain ⟨hL, ha⟩ := eqOn_LSeries_and_analyticAt_of_conductor_eq_one ψ hψ hmod
  exact (integrableOn_and_integral_rieszRemainder_mul_cpow_of_eqOn ψ hψ hL (ha 1) h1 hs).2

/-! ### Part 2: the Riesz identity from an abstract completion -/

/-- The shift `Γ_ℂ(s + 1) = Γ_ℂ(s) s/(2π)` in logarithmic derivatives. -/
theorem logDeriv_Gammaℂ_add_one_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℂ (s + 1) = logDeriv Gammaℂ s + s⁻¹ := by
  have hC := ne_neg_natCast_of_re_pos hs
  rw [logDeriv_Gammaℂ (ne_neg_natCast_of_re_pos (by simp; linarith : 0 < (s + 1).re)),
    logDeriv_Gammaℂ hC, digamma_apply_add_one _ hC]
  ring

/-- If `F′/F = A + a Γ_ℝ′/Γ_ℝ + b Γ_ℂ′/Γ_ℂ + L′/L` on `Re s > 1`, with `F` entire and nonzero at
`1` and `L` entire and not identically zero, then `L(1) ≠ 0`: `L′/L` has no pole at `1`. -/
theorem ne_zero_one_of_logDeriv_eq {L F : ℂ → ℂ} {A a b : ℂ} (hL : ∀ s, AnalyticAt ℂ L s)
    (hL2 : L 2 ≠ 0) (hd : Differentiable ℂ F) (hF1 : F 1 ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → logDeriv F s =
      A + a * logDeriv Gammaℝ s + b * logDeriv Gammaℂ s + logDeriv L s) :
    L 1 ≠ 0 := by
  have hmL : Meromorphic L := fun z ↦ (hL z).meromorphicAt
  have hmF : Meromorphic (logDeriv F) := fun z ↦ ((hd.analyticAt z).meromorphicAt).logDeriv
  have hmR : Meromorphic (fun s ↦
      A + a * logDeriv Gammaℝ s + b * logDeriv Gammaℂ s + logDeriv L s) := fun z ↦ by
    have hR := (meromorphic_Gammaℝ z).logDeriv
    have hC := (meromorphic_Gammaℂ z).logDeriv
    have hL' := (hmL z).logDeriv
    fun_prop
  have heq := eventuallyEq_of_meromorphic_of_eqOn_halfPlane (σ := 1) hmF hmR
    (fun s hs ↦ hlog s hs) 1
  let h : ℂ → ℂ := fun s ↦
    logDeriv F s - A - a * logDeriv Gammaℝ s - b * logDeriv Gammaℂ s
  have ha : AnalyticAt ℂ h 1 := by
    have hF' := (hd.analyticAt 1).logDeriv hF1
    have hR := analyticAt_logDeriv_Gammaℝ (Gammaℝ_ne_zero_of_re_pos (by norm_num : (0 : ℝ) <
      (1 : ℂ).re))
    have hC := analyticAt_logDeriv_Gammaℂ (Gammaℂ_ne_zero_of_re_pos (by norm_num : (0 : ℝ) <
      (1 : ℂ).re))
    exact ((hF'.sub analyticAt_const).sub (analyticAt_const.mul hR)).sub
      (analyticAt_const.mul hC)
  have hLh : logDeriv L =ᶠ[𝓝[≠] 1] h := by
    filter_upwards [heq] with z hz
    simp only [h, hz]
    ring
  have hres : Contour.residue (logDeriv L) 1 = 0 := by
    rw [Contour.residue_congr_nhdsNE hLh]
    exact Contour.residue_eq_zero_of_analyticAt ha
  have hfin : meromorphicOrderAt L 1 ≠ ⊤ := by
    refine (meromorphicOn_univ.mpr hmL).meromorphicOrderAt_ne_top_of_isPreconnected (x := 2)
      isPreconnected_univ (mem_univ _) (mem_univ _) ?_
    rw [(hL 2).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hL2]
    exact WithTop.zero_ne_top
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hn0 : (n : ℂ) = 0 := by
    rw [← Contour.residue_logDeriv_eq_meromorphicOrderAt (hmL 1) hn.symm, hres]
  have hord : meromorphicOrderAt L 1 = 0 := by
    rw [← hn, Int.cast_eq_zero.mp hn0]
    rfl
  exact (hL 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hord

/-- At a point of `Re s > 1` where `L` is analytic and nonzero, and with `L` analytic and
nonzero at `1`, the Riesz Mellin expression is `(s L′/L(1) − L′/L(s)) / (s (s − 1))`. -/
theorem rieszRemainderMellin_eq_of_analyticAt_one {L : ℂ → ℂ} (hm : Meromorphic L)
    (ha1 : AnalyticAt ℂ L 1) (h1 : L 1 ≠ 0) {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (has : AnalyticAt ℂ L s) (hne : L s ≠ 0) :
    rieszRemainderMellin L s = (s * logDeriv L 1 - logDeriv L s) / (s * (s - 1)) := by
  rw [(hm.rieszRemainderMellin_eq_and_analyticAt hs₀ hs₁ has hne).1,
    ha1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h1,
    ha1.logDerivFinitePart_eq_logDeriv h1]
  simp only [WithTop.untop₀_zero, Int.cast_zero, zero_mul, sub_zero, zero_div]

/-- The Mellin transform of the zero side, from an abstract completion: absolutely convergent on
`Re s > 1`, with value `(s L′/L(1) − L′/L(s)) / (s (s − 1))`. -/
theorem integrableOn_and_integral_heckeClassZeroSide_mul_cpow {L F : ℂ → ℂ}
    (hd : Differentiable ℂ F) (ho : OrderLE F 1) (hσ : ∀ z, F z = 0 → z.re ≤ 1)
    (hF0 : F 0 ≠ 0) (hF1 : F 1 ≠ 0) {A c : ℂ}
    (hlog : ∀ s : ℂ, 1 < s.re → logDeriv F s = A + nrRealPlaces K * logDeriv Gammaℝ s +
      nrComplexPlaces K * logDeriv Gammaℂ s + logDeriv L s)
    (hlog1 : logDeriv F 1 = A + nrRealPlaces K * logDeriv Gammaℝ 1 +
      nrComplexPlaces K * logDeriv Gammaℂ 1 + logDeriv L 1)
    (hc : logDeriv F 0 = A + nrRealPlaces K * logDeriv Gammaℝ 2 +
      nrComplexPlaces K * logDeriv Gammaℂ 1 + c) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ ↦ (rieszZeroSeries F y + dedekindZetaRieszGammaCorrection K y +
      (c + ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) * (1 + (Real.log y : ℂ)))) *
        (y : ℂ) ^ (-s - 1)) (Ioi 1) ∧
    ∫ y in Ioi (1 : ℝ), (rieszZeroSeries F y + dedekindZetaRieszGammaCorrection K y +
      (c + ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) * (1 + (Real.log y : ℂ)))) *
        (y : ℂ) ^ (-s - 1) = (s * logDeriv L 1 - logDeriv L s) / (s * (s - 1)) := by
  set m : ℂ := ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) with hm
  have h₀ : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  have hZ := ho.integrableOn_rieszZeroSeries_mul_cpow hd (by norm_num) hσ hs
  have hG := integrableOn_dedekindZetaRieszGammaCorrection_mul_cpow K (by linarith : -1 < s.re)
  have hp : (-s - 1).re < -1 := by simp only [sub_re, neg_re, one_re]; linarith
  have hE := integrableOn_cpow_mul_affine_log_Ioi_one (c + m) m hp
  have hsplit (y : ℝ) : (rieszZeroSeries F y + dedekindZetaRieszGammaCorrection K y +
      (c + m * (1 + (Real.log y : ℂ)))) * (y : ℂ) ^ (-s - 1) =
      rieszZeroSeries F y * (y : ℂ) ^ (-s - 1) +
        dedekindZetaRieszGammaCorrection K y * (y : ℂ) ^ (-s - 1) +
          (y : ℂ) ^ (-s - 1) * (c + m + m * (Real.log y : ℂ)) := by ring
  simp only [hsplit]
  refine ⟨(hZ.add hG).add hE, ?_⟩
  rw [integral_add (f := fun y : ℝ ↦ rieszZeroSeries F y * (y : ℂ) ^ (-s - 1) +
      dedekindZetaRieszGammaCorrection K y * (y : ℂ) ^ (-s - 1)) (hZ.add hG) hE,
    integral_add hZ hG]
  have hZval := ho.mul_integral_rieszZeroSeries_mul_cpow hd hF0 hF1 hσ hs
  rw [hlog s hs, hlog1, hc] at hZval
  have hEval := integral_cpow_mul_affine_log_Ioi_one (c + m) m hp
  rw [show -(-s - 1 + 1) = s by ring] at hEval
  -- The gamma part, with the shifts `Γ_ℝ(s + 2)` and `Γ_ℂ(s + 1)` moved back to `s`.
  have hR := integrableOn_rieszGammaCorrection_mul_cpow (s := s) zero_lt_two zero_lt_two
    (by linarith : -2 < s.re)
  have hC := integrableOn_rieszGammaCorrection_mul_cpow (s := s) zero_lt_one zero_lt_one
    (by linarith : -1 < s.re)
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hR2 := logDeriv_Gammaℝ_add_two (Gammaℝ_ne_zero_of_re_pos hs0)
  have hR3 := logDeriv_Gammaℝ_add_two (s := 1) (Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have hC1 := logDeriv_Gammaℂ_add_one_of_re_pos hs0
  have hC2 := logDeriv_Gammaℂ_add_one_of_re_pos (s := 1) (by norm_num)
  have hGval : s * (s - 1) * ∫ y in Ioi (1 : ℝ),
      dedekindZetaRieszGammaCorrection K y * (y : ℂ) ^ (-s - 1) =
      nrRealPlaces K * (logDeriv Gammaℝ (s + 2) - (1 - s) * logDeriv Gammaℝ 2 -
        s * logDeriv Gammaℝ (1 + 2)) +
      nrComplexPlaces K * (logDeriv Gammaℂ (s + 1) - (1 - s) * logDeriv Gammaℂ 1 -
        s * logDeriv Gammaℂ (1 + 1)) := by
    simp only [dedekindZetaRieszGammaCorrection_def, add_mul, mul_assoc]
    rw [integral_add (hR.const_mul _) (hC.const_mul _), integral_const_mul, integral_const_mul]
    have hReal := mul_integral_rieszGammaCorrection_eq_logDeriv_Gammaℝ zero_lt_two
      (by linarith : -2 < s.re)
    have hComplex := mul_integral_rieszGammaCorrection_eq_logDeriv_Gammaℂ zero_lt_one
      (by linarith : -1 < s.re)
    simp only [ofReal_ofNat, ofReal_one] at hReal hComplex
    linear_combination (nrRealPlaces K : ℂ) * hReal + (nrComplexPlaces K : ℂ) * hComplex
  rw [hR2, hR3, hC1, hC2] at hGval
  rw [hEval, eq_div_iff (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))]
  simp only [hm]
  push_cast
  linear_combination (norm := skip) hZval + hGval
  field_simp
  ring

/-- **The first Riesz explicit formula for an ideal class character, from an abstract
completion.** For `ψ ≠ 1` of conductor one and an entire `F` of order at most one, with zeros in
`Re s ≤ 1`, `F(0) F(1) ≠ 0`, and
`F′/F = (log d)/2 + r₁ Γ_ℝ′/Γ_ℝ + r₂ Γ_ℂ′/Γ_ℂ + L′/L` on `Re s > 1` and at `1`, where
`F′/F(0) = (log d)/2 + r₁ Γ_ℝ′/Γ_ℝ(2) + r₂ Γ_ℂ′/Γ_ℂ(1) + c`, every `y ≥ 1` has
`R_ψ(y) = Σ_ρ m_ρ y^ρ / (ρ(1 − ρ)) + r₁ G(2,2)(y) + r₂ G(1,1)(y) + c + (r₁ + r₂)(1 + log y)`.
The nonvanishing `L(1, ψ) ≠ 0` follows from `F(1) ≠ 0` and `hlog`. -/
theorem rieszRemainder_eq_heckeRieszZeroSide_of (ψ : PrimitiveRayClassCharacter K) (hψ : ψ ≠ 1)
    (hmod : ψ.conductor = Modulus.one K)
    {F : ℂ → ℂ} (hd : Differentiable ℂ F) (ho : OrderLE F 1)
    (hσ : ∀ z, F z = 0 → z.re ≤ 1) (hF0 : F 0 ≠ 0) (hF1 : F 1 ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → logDeriv F s = (Real.log |(discr K : ℝ)| : ℂ) / 2 +
      nrRealPlaces K * logDeriv Gammaℝ s + nrComplexPlaces K * logDeriv Gammaℂ s +
        logDeriv (heckeLFunctionC ψ.character) s)
    (hlog1 : logDeriv F 1 = (Real.log |(discr K : ℝ)| : ℂ) / 2 +
      nrRealPlaces K * logDeriv Gammaℝ 1 + nrComplexPlaces K * logDeriv Gammaℂ 1 +
        logDeriv (heckeLFunctionC ψ.character) 1)
    {c : ℂ} (hc : logDeriv F 0 = (Real.log |(discr K : ℝ)| : ℂ) / 2 +
      nrRealPlaces K * logDeriv Gammaℝ 2 + nrComplexPlaces K * logDeriv Gammaℂ 1 + c)
    {y : ℝ} (hy : 1 ≤ y) :
    ψ.rieszRemainder y = rieszZeroSeries F y + dedekindZetaRieszGammaCorrection K y +
      (c + ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) * (1 + (Real.log y : ℂ))) := by
  obtain ⟨hEq, hA⟩ := eqOn_LSeries_and_analyticAt_of_conductor_eq_one ψ hψ hmod
  have hL2 : heckeLFunctionC ψ.character 2 ≠ 0 :=
    heckeLFunctionC_ne_zero_of_eqOn ψ hEq (by norm_num)
  have h1 := ne_zero_one_of_logDeriv_eq hA hL2 hd hF1 hlog
  have hM {s : ℂ} (hs : 1 < s.re) :=
    integrableOn_and_integral_heckeClassZeroSide_mul_cpow (K := K) hd ho hσ hF0 hF1 hlog hlog1
      hc hs
  have hlogc : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  have hcont : ContinuousOn (fun y : ℝ ↦ rieszZeroSeries F y +
      dedekindZetaRieszGammaCorrection K y +
        (c + ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℂ) * (1 + (Real.log y : ℂ))))
      (Ici 1) :=
    ((ho.continuousOn_rieszZeroSeries hd (by norm_num) hσ).add
      (continuousOn_dedekindZetaRieszGammaCorrection K)).add
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlogc)))
  have htwo : 1 < (2 : ℂ).re := by norm_num
  refine eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine (c := 2) zero_le_one
    ψ.continuous_rieszRemainder.continuousOn hcont ?_ ?_ ?_ hy
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      ψ.integrableOn_rieszRemainder_mul_cpow htwo
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using (hM htwo).1
  · intro s hs
    have hs' : 1 < s.re := hs.symm ▸ (by norm_num : (1 : ℝ) < 2)
    have h₀ : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs')
    have h₁ : s ≠ 1 := by rintro rfl; simp at hs'
    simp_rw [smul_eq_mul, mul_comm ((_ : ℂ) ^ (-s - 1))]
    rw [integral_rieszRemainder_mul_cpow_hecke ψ hψ hmod h1 hs', (hM hs').2,
      rieszRemainderMellin_eq_of_analyticAt_one (meromorphic_heckeLFunctionC _) (hA 1) h1 h₀ h₁
        (hA s) (heckeLFunctionC_ne_zero_of_eqOn ψ hEq hs')]

end TauTrack.S75
