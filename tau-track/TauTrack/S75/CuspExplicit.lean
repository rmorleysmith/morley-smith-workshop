module

public import TauTrack.S75.ArchGamma
public import TauTrack.S75.ArchByPartsDedekind
public import TauCeti.Analysis.Complex.Hadamard.Riesz
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Riesz
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Mellin
import Mathlib.Tactic
import TauCeti.Analysis.MellinTransform.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv

/-!
# Weil's explicit formula for one complex gamma factor (S75, R2)

A cusp form of weight `k` that is a Hecke eigenform has, in the analytic normalisation
`s ↦ s + (k − 1)/2`, a completion with one complex gamma factor:
`F(s) = Q^{s/2} Γ_ℂ(s + μ) L(s)`, `μ = (k − 1)/2`, `Q` the level. This file proves Weil's explicit
formula for every entire `F` of that shape, from a short list of inputs collected in
`IsCuspCompletion μ Q a F`:

* `F` is entire of order at most one, with `F(1 − s) = W F(s)` for some `W ≠ 0`;
* `F(1) ≠ 0` and `F(s) ≠ 0` on `Re s > 1`;
* the coefficients `a` (the von Mangoldt function of `L`, `−L′/L = Σ a(n) n^{−s}`) have an
  absolutely convergent Dirichlet series on `Re s > 1`, and there
  `F′/F(s) = (log Q)/2 + Γ_ℂ′/Γ_ℂ(s + μ) − Σ a(n) n^{−s}`.

No zero-free region on `Re s = 1` is assumed: the zeros of `F` lie in the closed strip
`0 ≤ Re s ≤ 1`, and only `F(0) F(1) ≠ 0` is needed for the Riesz kernel `1/(s(1 − s))`.

## Main results

* `IsCuspCompletion.riesz`: **the first Riesz formula**. For `y ≥ 1`,
  `Σ_ρ m_ρ y^ρ/(ρ(1 − ρ)) = Σ_{n ≤ y} a(n)(y/n − 1) + κ y − G(μ, 1)(y) − c`, with `G(μ, 1)` the
  gamma correction of the poles `−(μ + n)`, `κ` and `c` the finite parts of `L′/L` at `1` and `0`.
  The proof is TauCeti's (Mellin uniqueness on `Re s = 2`), with the gamma factor `Γ_ℂ(s + μ)`.
* `IsCuspCompletion.finitePart_eq`: the functional equation gives
  `c = −κ − log Q − Γ_ℂ′/Γ_ℂ(μ) − Γ_ℂ′/Γ_ℂ(1 + μ)`.
* `cuspArchSide_eq_neg_rieszArch`: route B′'s archimedean term is PaperLib's, with kernel
  `log Q − 2 log 2π + K_{1,μ}(r)`; the constants close by Gauss's series for `ψ(μ) + ψ(μ + 1)`.
* `IsCuspCompletion.explicitFormula`: **Weil's explicit formula**,
  `Σ_ρ m_ρ û(ρ) = (1/2π) ∫ û(1/2 + ir) K(r) dr − Σ_n a(n) n^{−1/2} (u(log n) + u(−log n))`
  for every `u ∈ C²_c(ℝ, ℂ)`, with no pole term.

Classical: Hecke (1936) for the completion of a cusp form; Weil (1952) for the explicit formula;
Riemann, von Mangoldt and Landau for the Riesz smoothing; Gauss (1812) for the series of `ψ`.
-/

@[expose] public section

namespace TauTrack.S75

open Complex MeasureTheory Set Filter TauCeti
open scoped Topology

/-! ### The inputs -/

/-- **What Hecke's functional equation delivers for a cusp form in the analytic normalisation**:
an entire completion `F` of order one with one complex gamma factor `Q^{s/2} Γ_ℂ(s + μ)`,
`F(1 − s) = W F(s)`, nonzero at `1` and on `Re s > 1`, whose logarithmic derivative there is
`(log Q)/2 + Γ_ℂ′/Γ_ℂ(s + μ) − Σ a(n) n^{−s}` with an absolutely convergent Dirichlet series. -/
structure IsCuspCompletion (μ Q : ℝ) (a : ℕ → ℂ) (F : ℂ → ℂ) : Prop where
  mu_pos : 0 < μ
  conductor_pos : 0 < Q
  differentiable : Differentiable ℂ F
  orderLE : OrderLE F 1
  functional_equation : ∃ W : ℂ, W ≠ 0 ∧ ∀ s, F (1 - s) = W * F s
  ne_zero_one : F 1 ≠ 0
  ne_zero_of_one_lt_re : ∀ s : ℂ, 1 < s.re → F s ≠ 0
  summable : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s
  logDeriv_eq : ∀ s : ℂ, 1 < s.re →
    logDeriv F s = (Real.log Q : ℂ) / 2 + logDeriv Gammaℂ (s + μ) - LSeries a s

namespace IsCuspCompletion

variable {μ Q : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ}

theorem ne_zero_zero (h : IsCuspCompletion μ Q a F) : F 0 ≠ 0 := by
  obtain ⟨W, hW, hfe⟩ := h.functional_equation
  have h1 := hfe 1
  rw [sub_self] at h1
  rw [h1]
  exact mul_ne_zero hW h.ne_zero_one

theorem ne_zero_of_re_neg (h : IsCuspCompletion μ Q a F) {s : ℂ} (hs : s.re < 0) : F s ≠ 0 := by
  obtain ⟨W, hW, hfe⟩ := h.functional_equation
  have h1 := hfe (1 - s)
  rw [sub_sub_cancel] at h1
  rw [h1]
  refine mul_ne_zero hW (h.ne_zero_of_one_lt_re _ ?_)
  simp only [sub_re, one_re]
  linarith

/-- **The zeros of `F` lie in the closed strip `0 ≤ Re s ≤ 1`.** -/
theorem re_mem_Icc_of_eq_zero (h : IsCuspCompletion μ Q a F) {ρ : ℂ} (hρ : F ρ = 0) :
    ρ.re ∈ Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · by_contra h'
    exact h.ne_zero_of_re_neg (not_le.mp h') hρ
  · by_contra h'
    exact h.ne_zero_of_one_lt_re ρ (not_le.mp h') hρ

/-- **Zero symmetry**: the multiplicities of the zeros of `F` are invariant under `ρ ↦ 1 − ρ`. -/
theorem analyticOrderNatAt_one_sub (h : IsCuspCompletion μ Q a F) (ρ : ℂ) :
    analyticOrderNatAt F (1 - ρ) = analyticOrderNatAt F ρ := by
  obtain ⟨W, hW, hfe⟩ := h.functional_equation
  have hfun : F ∘ (fun z ↦ 1 - z) = W • F := by
    funext z
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    exact hfe z
  have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero (f := F) (g := fun z : ℂ ↦ 1 - z)
    (x := ρ) (by fun_prop) (by simp)
  rw [hfun, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hW] at hcomp
  rw [(h.differentiable.analyticAt _).meromorphicOrderAt_eq,
    (h.differentiable.analyticAt _).meromorphicOrderAt_eq] at hcomp
  exact congrArg ENat.toNat (ENat.map_natCast_injective hcomp).symm

/-- **The functional equation of `F′/F` at the ends of the strip**: `F′/F(0) = −F′/F(1)`. -/
theorem logDeriv_zero (h : IsCuspCompletion μ Q a F) : logDeriv F 0 = -logDeriv F 1 := by
  obtain ⟨W, hW, hfe⟩ := h.functional_equation
  have hd := h.differentiable
  have hfun : (fun z ↦ F (1 - z)) = fun z ↦ W * F z := funext hfe
  have hL : HasDerivAt (fun z ↦ F (1 - z)) (-deriv F 0) 1 := by
    have h1 := (hd (1 - 1)).hasDerivAt.comp_const_sub (1 : ℂ) (1 : ℂ)
    simpa using h1
  have hR : HasDerivAt (fun z ↦ W * F z) (W * deriv F 1) 1 :=
    (hd 1).hasDerivAt.const_mul W
  rw [hfun] at hL
  have hder : -deriv F 0 = W * deriv F 1 := hL.unique hR
  have hF0 : F 0 = W * F 1 := by simpa using hfe 1
  have hd0 : deriv F 0 = -(W * deriv F 1) := by linear_combination -hder
  rw [logDeriv_apply, logDeriv_apply, hF0, hd0, neg_div, mul_div_mul_left _ _ hW]

end IsCuspCompletion

/-! ### The first Riesz formula -/

/-- The finite part `κ` of `L′/L` at `1`: `F′/F(1) − (log Q)/2 − Γ_ℂ′/Γ_ℂ(1 + μ)`. -/
noncomputable def cuspKappa (μ Q : ℝ) (F : ℂ → ℂ) : ℂ :=
  logDeriv F 1 - (Real.log Q : ℂ) / 2 - logDeriv Gammaℂ (1 + μ)

/-- The finite part `c` of `L′/L` at `0`: `F′/F(0) − (log Q)/2 − Γ_ℂ′/Γ_ℂ(μ)`. -/
noncomputable def cuspConst (μ Q : ℝ) (F : ℂ → ℂ) : ℂ :=
  logDeriv F 0 - (Real.log Q : ℂ) / 2 - logDeriv Gammaℂ μ

/-- The non-arithmetic part of the first Riesz formula: `E(y) = κ y − G(μ, 1)(y) − c`. -/
noncomputable def cuspRieszMain (μ : ℝ) (κ c : ℂ) (y : ℝ) : ℂ :=
  κ * y - rieszGammaCorrection μ 1 y - c

theorem continuousOn_cuspRieszMain {μ : ℝ} (hμ : 0 < μ) (κ c : ℂ) :
    ContinuousOn (cuspRieszMain μ κ c) (Ici 1) :=
  ((continuousOn_const.mul continuous_ofReal.continuousOn).sub
    (continuousOn_rieszGammaCorrection hμ one_pos)).sub continuousOn_const

/-- `∫_1^∞ (κ y − c) y^{−s−1} dy = κ/(s − 1) − c/s` on `Re s > 1`. -/
theorem integrableOn_and_integral_linear_mul_cpow (κ c : ℂ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ ↦ (κ * y - c) * (y : ℂ) ^ (-s - 1)) (Ioi 1) ∧
      ∫ y in Ioi (1 : ℝ), (κ * y - c) * (y : ℂ) ^ (-s - 1) = κ / (s - 1) - c / s := by
  have h1 : (-s).re < -1 := by simp only [neg_re]; linarith
  have h2 : (-s - 1).re < -1 := by simp only [sub_re, neg_re, one_re]; linarith
  have i1 := integrableOn_Ioi_cpow_of_lt h1 zero_lt_one
  have i2 := integrableOn_Ioi_cpow_of_lt h2 zero_lt_one
  have heq : EqOn (fun y : ℝ ↦ (κ * y - c) * (y : ℂ) ^ (-s - 1))
      (fun y : ℝ ↦ κ * (y : ℂ) ^ (-s) - c * (y : ℂ) ^ (-s - 1)) (Ioi 1) := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hy).ne'
    have : (y : ℂ) ^ (-s) = (y : ℂ) * (y : ℂ) ^ (-s - 1) := by
      rw [show -s = (-s - 1) + 1 by ring, cpow_add _ _ hy0, cpow_one]
      ring_nf
    simp only [this]
    ring
  have hint : IntegrableOn (fun y : ℝ ↦ κ * (y : ℂ) ^ (-s) - c * (y : ℂ) ^ (-s - 1)) (Ioi 1) :=
    (i1.const_mul κ).sub (i2.const_mul c)
  refine ⟨hint.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub (i1.const_mul κ)
    (i2.const_mul c), integral_const_mul, integral_const_mul,
    integral_Ioi_cpow_of_lt h1 zero_lt_one, integral_Ioi_cpow_of_lt h2 zero_lt_one]
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s - 1 ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0] at hs
    norm_num at hs
  have e1 : -s + 1 = -(s - 1) := by ring
  have e2 : -s - 1 + 1 = -s := by ring
  simp only [ofReal_one, one_cpow, e1, e2]
  field_simp

/-- The Mellin transform of the arithmetic side `Σ_{n ≤ y} a(n)(y/n − 1) + E(y)`, on `Re s > 1`:
`(Σ a(n) n^{−s} + κ s − c(s − 1) − [Γ_ℂ′/Γ_ℂ(s + μ) − (1 − s) Γ_ℂ′/Γ_ℂ(μ) − s Γ_ℂ′/Γ_ℂ(1 + μ)])
/ (s(s − 1))`. -/
theorem integrableOn_and_mul_integral_rieszSum_add_cuspRieszMain {μ : ℝ} (hμ : 0 < μ)
    {a : ℕ → ℂ} (κ c : ℂ) {s : ℂ} (hs : 1 < s.re) (ha : LSeriesSummable a s) :
    IntegrableOn (fun y : ℝ ↦ (rieszSum a y + cuspRieszMain μ κ c y) * (y : ℂ) ^ (-s - 1))
        (Ioi 1) ∧
      s * (s - 1) * ∫ y in Ioi (1 : ℝ),
          (rieszSum a y + cuspRieszMain μ κ c y) * (y : ℂ) ^ (-s - 1) =
        LSeries a s + κ * s - c * (s - 1) - (logDeriv Gammaℂ (s + μ) -
          (1 - s) * logDeriv Gammaℂ μ - s * logDeriv Gammaℂ (1 + μ)) := by
  have hR := integrableOn_rieszSum_mul_cpow hs ha
  obtain ⟨hK, hKv⟩ := integrableOn_and_integral_linear_mul_cpow κ c hs
  have hG := integrableOn_rieszGammaCorrection_mul_cpow (s := s) hμ one_pos
    (by linarith : -μ < s.re)
  have hsplit : (fun y : ℝ ↦ (rieszSum a y + cuspRieszMain μ κ c y) * (y : ℂ) ^ (-s - 1)) =
      fun y : ℝ ↦ rieszSum a y * (y : ℂ) ^ (-s - 1) + (κ * y - c) * (y : ℂ) ^ (-s - 1) -
        rieszGammaCorrection μ 1 y * (y : ℂ) ^ (-s - 1) := by
    funext y
    simp only [cuspRieszMain]
    ring
  rw [hsplit]
  refine ⟨(hR.add hK).sub hG, ?_⟩
  rw [integral_sub (f := fun y : ℝ ↦ rieszSum a y * (y : ℂ) ^ (-s - 1) +
      (κ * y - c) * (y : ℂ) ^ (-s - 1)) (hR.add hK) hG, integral_add hR hK,
    integral_rieszSum_mul_cpow hs ha, hKv]
  have hGv := mul_integral_rieszGammaCorrection_eq_logDeriv_Gammaℂ (s := s) hμ
    (by linarith : -μ < s.re)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s - 1 ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0] at hs
    norm_num at hs
  rw [mul_sub, ← hGv]
  field_simp
  ring

namespace IsCuspCompletion

variable {μ Q : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ}

/-- **The first Riesz formula for a cusp completion.** For `y ≥ 1`,
`Σ_ρ m_ρ y^ρ/(ρ(1 − ρ)) = Σ_{n ≤ y} a(n)(y/n − 1) + κ y − G(μ, 1)(y) − c`. -/
theorem riesz (h : IsCuspCompletion μ Q a F) {y : ℝ} (hy : 1 ≤ y) :
    rieszZeroSeries F y =
      rieszSum a y + cuspRieszMain μ (cuspKappa μ Q F) (cuspConst μ Q F) y := by
  have hσ : ∀ ρ, F ρ = 0 → ρ.re ≤ 1 := fun ρ hρ ↦ (h.re_mem_Icc_of_eq_zero hρ).2
  have hZc := h.orderLE.continuousOn_rieszZeroSeries h.differentiable (by norm_num) hσ
  have hRc : ContinuousOn (fun y ↦ rieszSum a y +
      cuspRieszMain μ (cuspKappa μ Q F) (cuspConst μ Q F) y) (Ici 1) :=
    (continuous_rieszSum a).continuousOn.add (continuousOn_cuspRieszMain h.mu_pos _ _)
  have htwo : 1 < (2 : ℂ).re := by norm_num
  refine eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine (c := 2) zero_le_one hZc hRc
    ?_ ?_ ?_ hy
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      h.orderLE.integrableOn_rieszZeroSeries_mul_cpow h.differentiable (by norm_num) hσ htwo
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      (integrableOn_and_mul_integral_rieszSum_add_cuspRieszMain h.mu_pos (a := a)
        (cuspKappa μ Q F) (cuspConst μ Q F) htwo (h.summable 2 htwo)).1
  · intro s hs
    have hs' : 1 < s.re := hs.symm ▸ (by norm_num : (1 : ℝ) < 2)
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs'
    have hs1 : s - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      rw [h0] at hs'
      norm_num at hs'
    simp_rw [smul_eq_mul, mul_comm ((_ : ℂ) ^ (-s - 1))]
    have hZ := h.orderLE.mul_integral_rieszZeroSeries_mul_cpow h.differentiable h.ne_zero_zero
      h.ne_zero_one hσ hs'
    have hA := (integrableOn_and_mul_integral_rieszSum_add_cuspRieszMain h.mu_pos (a := a)
      (cuspKappa μ Q F) (cuspConst μ Q F) hs' (h.summable s hs')).2
    rw [h.logDeriv_eq s hs'] at hZ
    refine mul_left_cancel₀ (mul_ne_zero hs0 hs1) ?_
    rw [hZ, hA]
    simp only [cuspKappa, cuspConst]
    ring

/-! ### The archimedean term -/

/-- **The finite part at `0`, from the functional equation**:
`c = −κ − log Q − Γ_ℂ′/Γ_ℂ(μ) − Γ_ℂ′/Γ_ℂ(1 + μ)`. -/
theorem finitePart_eq (h : IsCuspCompletion μ Q a F) :
    cuspConst μ Q F = -cuspKappa μ Q F - Real.log Q - logDeriv Gammaℂ μ -
      logDeriv Gammaℂ (1 + μ) := by
  simp only [cuspConst, cuspKappa, h.logDeriv_zero]
  ring

end IsCuspCompletion

/-- PaperLib's archimedean kernel for `Q^{s/2} Γ_ℂ(s + μ)`: `log Q − 2 log 2π + K_{1,μ}(r)`. -/
noncomputable def cuspArchKernel (μ Q : ℝ) (r : ℝ) : ℂ :=
  ((Real.log Q - 2 * Real.log (2 * Real.pi) : ℝ) : ℂ) + gammaArchKernel 1 μ r

/-- The archimedean term `(1/2π) ∫ û(1/2 + ir) K(r) dr` for `Q^{s/2} Γ_ℂ(s + μ)`. -/
noncomputable def cuspArchSide (μ Q : ℝ) (u : ℝ → ℂ) : ℂ :=
  1 / (2 * (Real.pi : ℂ)) * ∫ r : ℝ, critFourier u r * cuspArchKernel μ Q r

/-- Gauss's series at `μ > 0`: `Σ_n (1/(n + 1) − 1/(μ + n)) = ψ(μ) + γ`. -/
theorem hasSum_gauss_of_pos {μ : ℝ} (hμ : 0 < μ) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) - 1 / ((μ : ℂ) + n))
      (digamma μ + Real.eulerMascheroniConstant) := by
  have h := (summable_gaussSeries (μ : ℂ)).hasSum
  rw [digamma_eq_gaussSeries (ne_neg_natCast_of_re_pos (by simpa using hμ))]
  convert h using 1
  ring

/-- **The two archimedean forms agree for `Q^{s/2} Γ_ℂ(s + μ)`.** If
`c = −κ − log Q − Γ_ℂ′/Γ_ℂ(μ) − Γ_ℂ′/Γ_ℂ(1 + μ)`, PaperLib's term is minus route B′'s pairing of
`E(y) = κ y − G(μ, 1)(y) − c` with `L u`. The tower of poles `−(μ + n)` has rates `n + μ + 1/2`
on both sides, and the constants close by Gauss's series for `ψ(μ)` and `ψ(μ + 1)`. -/
theorem cuspArchSide_eq_neg_rieszArch {μ : ℝ} (hμ : 0 < μ) (Q : ℝ) (κ c : ℂ)
    (hc : c = -κ - Real.log Q - logDeriv Gammaℂ μ - logDeriv Gammaℂ (1 + μ))
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    cuspArchSide μ Q u = -rieszArch (cuspRieszMain μ κ c) u := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have cY : ContinuousOn (fun y : ℝ ↦ (y : ℂ)) (Ici 1) := continuous_ofReal.continuousOn
  have cG := continuousOn_rieszGammaCorrection hμ one_pos
  have hE : cuspRieszMain μ κ c =
      (κ • (fun y : ℝ ↦ (y : ℂ)) - rieszGammaCorrection μ 1) - c • (1 : ℝ → ℂ) := by
    funext y
    simp only [cuspRieszMain, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  rw [hE, rieszArch_sub (E₁ := κ • (fun y : ℝ ↦ (y : ℂ)) - rieszGammaCorrection μ 1)
      (E₂ := c • (1 : ℝ → ℂ)) ((cY.const_smul κ).sub cG)
      ((continuousOn_const (c := (1 : ℂ))).const_smul c : ContinuousOn (c • (1 : ℝ → ℂ)) (Ici 1))
      hu hus,
    rieszArch_sub (E₁ := κ • (fun y : ℝ ↦ (y : ℂ))) (cY.const_smul κ) cG hu hus,
    rieszArch_smul, rieszArch_smul,
    rieszArch_ofReal hu hus, rieszArch_one hu hus]
  -- the tower of `Γ_ℂ(s + μ)` on both sides
  have hT := hasSum_neg_rieszArch_rieszGammaCorrection hμ one_pos hu hus
  have hA := hasSum_gammaArchSide (lam := 1) (mu := μ) one_pos hμ.le hu hus
  have hrate (n : ℕ) : ((n : ℝ) + μ) / 1 + 1 / 2 = μ + 1 * n + 1 / 2 := by ring
  simp only [hrate, ofReal_one, mul_one] at hA
  have hsum := hT.add hA
  have hg1 := hasSum_gauss_of_pos hμ
  have hg2 := hasSum_gauss_of_pos (by linarith : 0 < μ + 1)
  have hcon := (hg1.add hg2).mul_right (u 0)
  have huniq := hsum.unique (by
    convert hcon using 1
    ext n
    push_cast
    ring)
  -- the logarithmic derivatives of `Γ_ℂ` at `μ` and `1 + μ`
  have hψ1 := logDeriv_Gammaℂ (ne_neg_natCast_of_re_pos (by simpa using hμ : 0 < (μ : ℂ).re))
  have hψ2 := logDeriv_Gammaℂ (ne_neg_natCast_of_re_pos
    (by simp; linarith : 0 < ((1 : ℂ) + μ).re))
  have h1μ : ((1 : ℂ) + μ) = ((μ + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h1μ] at hψ2 hc
  rw [hψ1, hψ2] at hc
  -- PaperLib's side split as constant plus one gamma factor
  have hg := integrable_critFourier hu hus
  have hgK := integrable_critFourier_mul_gammaArchKernel one_pos hμ.le hu hus
  have hsplit : cuspArchSide μ Q u =
      ((Real.log Q - 2 * Real.log (2 * Real.pi) : ℝ) : ℂ) * u 0 +
        1 / (2 * (Real.pi : ℂ)) * ∫ r : ℝ, critFourier u r * gammaArchKernel 1 μ r := by
    have hfun : (fun r ↦ critFourier u r * cuspArchKernel μ Q r) = fun r ↦
        ((Real.log Q - 2 * Real.log (2 * Real.pi) : ℝ) : ℂ) * critFourier u r +
          critFourier u r * gammaArchKernel 1 μ r := by
      ext r
      rw [cuspArchKernel]
      ring
    rw [cuspArchSide, hfun, integral_add (hg.const_mul _) hgK, integral_const_mul,
      integral_critFourier hu hus]
    field_simp
  rw [hsplit]
  push_cast
  linear_combination huniq + u 0 * hc

namespace IsCuspCompletion

variable {μ Q : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ}

/-- **Weil's explicit formula for a cusp completion.** For every `u ∈ C²_c(ℝ, ℂ)`,
`Σ_ρ m_ρ û(ρ) = (1/2π) ∫ û(1/2 + ir) (log Q − 2 log 2π + K_{1,μ}(r)) dr
  − Σ_n a(n) n^{−1/2} (u(log n) + u(−log n))`,
the sum over the zeros of `F` with multiplicity. There is no pole term. -/
theorem explicitFormula (h : IsCuspCompletion μ Q a F) :
    ExplicitFormulaFor F (fun _ ↦ 0) (cuspArchSide μ Q) a a := by
  intro u hu hus
  have hW := zeroSide_eq_of_riesz_of_Icc h.orderLE h.differentiable (by norm_num : (1 : ℝ) < 2)
    (fun ρ hρ ↦ h.re_mem_Icc_of_eq_zero hρ) h.ne_zero_zero h.ne_zero_one
    h.analyticOrderNatAt_one_sub a (continuousOn_cuspRieszMain h.mu_pos _ _)
    (fun y hy ↦ h.riesz hy) hu hus
  rw [hW, cuspArchSide_eq_neg_rieszArch h.mu_pos Q _ _ h.finitePart_eq hu hus]
  ring

end IsCuspCompletion

end TauTrack.S75
