module

public import TauTrack.S75.LiEquivalence
public import TauCeti.NumberTheory.NumberField.Quadratic.ChowlaSelberg
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.OneSided
import TauCeti.Analysis.Complex.Hadamard.Paired
import TauCeti.Analysis.Complex.Hadamard.RealPart
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Rat
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses.HalfPlane
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic

/-!
# Analytic Corollaries of the S75 Hadamard, Li, and Dedekind Stack

This file derives four classical analytic corollaries by combining the `S75` Hadamard/Li/Dedekind
tower (`DedekindOrigin.lean`, `LiCriterion.lean`, `LiDerivative.lean`, `LiEquivalence.lean`) with
TauCeti's Euler–Kronecker, Chowla–Selberg, paired Hadamard, and one-sided Chebyshev modules:

1. **Ihara (2006) exact identity, unconditional lower bound on `γ_K`, and Chowla–Selberg link:**
   * `liCoeff_dedekindXi_one_eq`:
     `λ₁(ξ_K) = γ_K + ½ log |d_K| + 1 − ½ r₁ (γ + log 4π) − r₂ (γ + log 2π)`.
   * `liCoeff_dedekindXi_one_pos`, `ihara_eulerKronecker_lower_bound`: unconditional strict
     positivity `0 < λ₁(ξ_K)` and the resulting lower bound on `γ_K` for every number field.
   * `liCoeff_zeta_one_eq`, `liCoeff_zeta_one_pos`,
     `eulerMascheroniConstant_gt_log_four_pi_sub_two`:
     the classical specialization `λ₁(ζ) = 1 + γ/2 − (log 4π)/2 > 0`.
   * `eulerKroneckerConstant_quadratic_eq_add_logDeriv`,
     `eulerKroneckerConstant_eq_of_chowlaSelberg`, `liCoeff_dedekindXi_one_eq_of_chowlaSelberg`,
     `chowlaSelberg_classMean_lt_one_add_eulerMascheroni`: exact Chowla–Selberg evaluation of
     `γ_K` and `λ₁(ξ_K) = 1 + γ − (1/h_K) ∑_C log(4π Im τ_C |η(τ_C)|⁴)` for imaginary
     quadratic fields, giving the unconditional upper bound `< 1 + γ` on the period class mean.

2. **Lagarias (1999) positivity equivalence (`Re(ξ′/ξ) > 0` on `Re s > 1/2` ↔ RH/ERH/GRH):**
   * Generic theorems `forall_re_eq_half_iff_re_logDeriv_pos` and
     `forall_re_eq_half_iff_re_logDeriv_nonneg` (with nonvanishing NOT assumed in the converse:
     any off-line zero `ρ` with `Re ρ > 1/2` produces negative real parts on `ρ − ε`).
   * Instantiations for Riemann `ζ` (`riemannHypothesis_iff_re_logDeriv_xi_*`), Dedekind `ζ_K`
     (`dedekindERH_iff_re_logDeriv_dedekindXi_*`), primitive Dirichlet `L(s, χ)`
     (`dirichletGRH_iff_re_logDeriv_dirichletXi_*`), and global `TauCeti.GRH`
     (`grh_iff_re_logDeriv_*`).

3. **Yun–Zhang (2017, *Ann. of Math.* Prop. B.1) strict derivative positivity under RH / ERH:**
   * `zetaEntireCompletion_iteratedDeriv_pos_of_rh`,
     `zetaEntireCompletion_iteratedDeriv_half_pos_of_rh`,
     `dedekindXi_iteratedDeriv_pos_of_erh`, `dedekindXi_iteratedDeriv_half_pos_of_erh`,
     `dedekindXi_iteratedDeriv_half_even_pos_of_erh`, plus their pure real-variable forms.

4. **Unconditional `Ω_±(x^{1/2 − ε})` oscillation of `ψ(x) − x` and `ψ_K(x) − x`:**
   * `not_eventually_neg_rpow_le_psi_sub`, `not_eventually_psi_sub_le_rpow` (unconditional two-sided
     oscillation for `ζ` at every `θ < 1/2` and `C : ℝ`).
   * `not_eventually_neg_rpow_le_primePsi_sub` (unconditional `Ω_-` for every number field `K`),
     `not_eventually_primePsi_sub_le_rpow_of_no_real_zero`, and
     `not_eventually_primePsi_sub_le_rpow_of_erh`, plus their `Frequently` formulations.

Classical: Ihara (2006), Chowla–Selberg (1967), Lagarias (1999), Yun–Zhang (2017),
Landau (1905), Ingham (1932).
-/

@[expose] public section

namespace TauTrack.S75

open Complex Filter NumberField NumberField.InfinitePlace Set Topology UpperHalfPlane
  TauCeti TauCeti.LFunctions TauCeti.Multiquadratic
open scoped ComplexConjugate ComplexOrder nonZeroDivisors

/-! ### Section 1: Ihara (2006) Exact Identity, Lower Bound on `γ_K`, and Chowla–Selberg Link -/

section Ihara

/-- Unconditional strict positivity of `λ₁(ξ) = Σ_ρ m_ρ Re(1/ρ)` whenever `ξ` is entire of
order `≤ 1`, all zeros lie in `0 < Re ρ < 1`, and at least one zero exists. -/
theorem liCoeff_one_pos_of_re_pos {ξ : ℂ → ℂ} (hord : OrderLE ξ 1)
    (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ : ℂ, ξ ρ = 0 → ρ.re ∈ Ioo 0 1)
    (hzero : ∃ ρ₀ : ℂ, ξ ρ₀ = 0) :
    0 < liCoeff ξ 1 := by
  have hξ0 : ξ 0 ≠ 0 := fun h0 ↦ by simpa using (hstrip 0 h0).1
  have hstrip' : ∀ ρ : ℂ, ξ ρ = 0 → ρ.re ∈ Icc 0 1 := fun ρ hρ ↦
    Ioo_subset_Icc_self (hstrip ρ hρ)
  have h2 : ξ 2 ≠ 0 := ne_zero_two_of_zeros_in_Icc hstrip'
  have hsum := summable_liTerm hord hdiff (by norm_num) hstrip' hξ0 1
  have hterm_pos : ∀ ρ : {ρ : ℂ // ξ ρ = 0},
      0 < (analyticOrderNatAt ξ ρ.1 : ℝ) * liTerm ρ.1 1 := fun ρ ↦ by
    have hm : 0 < (analyticOrderNatAt ξ ρ.1 : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (analyticOrderNatAt_ne_zero_of_eq_zero hdiff h2 ρ.2)
    have hli : 0 < liTerm ρ.1 1 := by
      simp only [liTerm, pow_one, sub_sub_cancel, one_div]
      exact Complex.inv_re_pos.mpr (hstrip ρ.1 ρ.2).1
    exact mul_pos hm hli
  obtain ⟨ρ₀, hρ₀⟩ := hzero
  exact (hterm_pos ⟨ρ₀, hρ₀⟩).trans_le
    (hsum.le_tsum ⟨ρ₀, hρ₀⟩ fun ρ _ ↦ (hterm_pos ρ).le)

/-- `Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi`. -/
private theorem log_four_mul_pi :
    Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero, h4, Real.log_mul two_ne_zero two_ne_zero]
  ring

section DedekindIhara

variable (K : Type*) [Field K] [NumberField K]

/-- **Ihara (2006) exact identity for `λ₁(ξ_K)`**: for every number field `K`,
`λ₁(ξ_K) = γ_K + ½ log |d_K| + 1 − ½ r₁ (γ + log 4π) − r₂ (γ + log 2π)`. -/
theorem liCoeff_dedekindXi_one_eq :
    liCoeff (dedekindXi K) 1 =
      eulerKroneckerConstant K + Real.log |(discr K : ℝ)| / 2 + 1 -
        (nrRealPlaces K : ℝ) * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) / 2 -
        (nrComplexPlaces K : ℝ) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) := by
  have h1 := liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_of_one_sub (ξ := dedekindXi K)
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_dedekindXi_eq_zero K hρ))
    (dedekindXi_zero_ne_zero K) (dedekindXi_one_ne_zero K)
    (by
      have h := congrArg Complex.re (logDeriv_dedekindXi_zero_add_one K)
      simp only [add_re, zero_re] at h
      linarith)
    (analyticOrderNatAt_dedekindXi_one_sub K) le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_self, iteratedDeriv_zero, Nat.factorial_zero, div_one] at h1
  rw [h1, logDeriv_dedekindXi_one_eq, logDeriv_dedekindZetaData_gammaFactor_one_eq]
  simp only [add_re, sub_re, mul_re, neg_re, div_ofNat_re, ofReal_re, natCast_re,
    natCast_im, one_re, zero_mul, sub_zero]
  rw [log_four_mul_pi]
  ring

/-- **Unconditional positivity of `λ₁(ξ_K)`** for every number field `K`. -/
theorem liCoeff_dedekindXi_one_pos : 0 < liCoeff (dedekindXi K) 1 :=
  liCoeff_one_pos_of_re_pos (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K)
    (differentiable_dedekindXi K) (fun _ hρ ↦ re_mem_Ioo_of_dedekindXi_eq_zero K hρ)
    (by obtain ⟨ρ, hρ, -⟩ := unbounded_zeros_dedekindXi K 0; exact ⟨ρ, hρ⟩)

/-- **Ihara (2006) unconditional lower bound on the Euler–Kronecker constant `γ_K`**:
for every number field `K`,
`½ r₁ (γ + log 4π) + r₂ (γ + log 2π) − ½ log |d_K| − 1 < γ_K`. -/
theorem ihara_eulerKronecker_lower_bound :
    (nrRealPlaces K : ℝ) * (Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) / 2 +
      (nrComplexPlaces K : ℝ) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) -
      Real.log |(discr K : ℝ)| / 2 - 1 <
    eulerKroneckerConstant K := by
  have hpos := liCoeff_dedekindXi_one_pos K
  rw [liCoeff_dedekindXi_one_eq K] at hpos
  linarith

end DedekindIhara

/-- Exact evaluation of `logDeriv zetaEntireCompletion 1 = 1 + γ/2 − log(4π)/2`. -/
theorem logDeriv_zetaEntireCompletion_one_eq :
    logDeriv zetaEntireCompletion 1 =
      1 + (Real.eulerMascheroniConstant : ℂ) / 2 - (Real.log (4 * Real.pi) : ℂ) / 2 := by
  have hΓ : Gammaℝ ((1 : ℂ) + 2) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hne (n : ℕ) : ((1 : ℂ) + 2) ≠ -(2 * (n : ℂ)) := fun h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, one_re, re_ofNat, neg_re, mul_re, im_ofNat, zero_mul, sub_zero,
      natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [logDeriv_zetaEntireCompletion_eq_add_logDeriv_Gammaℝ (by simp) hΓ,
    DirichletCharacter.logDeriv_LFunctionTrivChar₁_one_one, logDeriv_Gammaℝ hne]
  have hhalf : ((1 : ℂ) + 2) / 2 = (1 / 2 : ℂ) + 1 := by ring
  have h2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [ofReal_log zero_le_two, ofReal_ofNat]
  have hhalf_ne (m : ℕ) : (1 / 2 : ℂ) ≠ -(m : ℂ) := fun h ↦ by
    have := congrArg Complex.re h
    simp only [div_ofNat_re, one_re, neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hhalf, digamma_apply_add_one _ hhalf_ne, digamma_one_half, h2, log_four_mul_pi]
  push_cast
  ring

/-- **Classical evaluation of the first Li constant for `ζ`**:
`λ₁(ζ) = 1 + γ/2 − (log 4π)/2 ≈ 0.0230957`. -/
theorem liCoeff_zeta_one_eq :
    liCoeff zetaEntireCompletion 1 =
      1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
  have h1 := liCoeff_eq_re_sum_choose_iteratedDeriv_logDeriv_of_one_sub
    orderLE_zetaEntireCompletion differentiable_zetaEntireCompletion
    (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ))
    (by simp [zetaEntireCompletion_zero]) (by simp [zetaEntireCompletion_one])
    (re_logDeriv_one_eq_neg_re_logDeriv_zero_of_one_sub differentiable_zetaEntireCompletion
      one_ne_zero fun s ↦ by rw [one_mul, zetaEntireCompletion_one_sub])
    (fun ρ ↦ by
      rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
        zetaZeroMult_one_sub]) le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_self, iteratedDeriv_zero, Nat.factorial_zero, div_one] at h1
  rw [h1, logDeriv_zetaEntireCompletion_one_eq]
  simp only [add_re, sub_re, div_ofNat_re, ofReal_re, one_re]

/-- **Unconditional positivity of `λ₁(ζ)`**. -/
theorem liCoeff_zeta_one_pos : 0 < liCoeff zetaEntireCompletion 1 :=
  liCoeff_one_pos_of_re_pos orderLE_zetaEntireCompletion differentiable_zetaEntireCompletion
    (fun _ hρ ↦ re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)
    (by obtain ⟨ρ, hρ, -⟩ := unbounded_zeros_zetaEntireCompletion 0; exact ⟨ρ, hρ⟩)

/-- Unconditional lower bound `log(4π) − 2 < γ` from `0 < λ₁(ζ)`. -/
theorem eulerMascheroniConstant_gt_log_four_pi_sub_two :
    Real.log (4 * Real.pi) - 2 < Real.eulerMascheroniConstant := by
  have h := liCoeff_zeta_one_pos
  rw [liCoeff_zeta_one_eq] at h
  linarith

/-! #### Imaginary Quadratic Chowla–Selberg Link -/

/-- **Quadratic Euler–Kronecker decomposition**: for any quadratic number field `K` (real or
imaginary) with primitive quadratic character `χ_K`,
`γ_K = γ + L′(1, χ_K) / L(1, χ_K)`. -/
theorem eulerKroneckerConstant_quadratic_eq_add_logDeriv {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    (eulerKroneckerConstant K : ℂ) =
      (Real.eulerMascheroniConstant : ℂ) +
        logDeriv (DirichletCharacter.LFunction
          ((fundamentalDiscriminantChar (discr K)
            (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ))) 1 := by
  set χ : DirichletCharacter ℂ (discr K).natAbs :=
    (fundamentalDiscriminantChar (discr K)
      (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)
  have hχne : χ ≠ 1 := ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK
  have hLdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχne
  have hL1 : χ.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχne
  have heqNE : dedekindZetaPoleRemoved K =ᶠ[𝓝[≠] 1]
      fun z ↦ riemannZeta₁ z * χ.LFunction z := by
    filter_upwards [dedekindZetaC_eventuallyEq_riemannZeta_mul_LFunction hK 1,
      self_mem_nhdsWithin] with z hz hne
    have hz1 : z ≠ 1 := hne
    rw [dedekindZetaPoleRemoved_apply_of_ne_one K hz1, hz, riemannZeta_eq_inv_sub_mul hz1]
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp [hsub]
    rfl
  have heq : dedekindZetaPoleRemoved K =ᶠ[𝓝 1] fun z ↦ riemannZeta₁ z * χ.LFunction z :=
    ((analyticAt_dedekindZetaPoleRemoved K 1).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((differentiable_riemannZeta₁ 1).mul (hLdiff 1)).continuousAt).mp heqNE
  have hld := (logDeriv_congr_nhds heq).eq_of_nhds
  rw [logDeriv_dedekindZetaPoleRemoved_one K,
    logDeriv_fun_mul (f := riemannZeta₁) (g := χ.LFunction) 1 (by simp) hL1
      (differentiable_riemannZeta₁ 1) (hLdiff 1)] at hld
  rw [hld]
  simp [logDeriv_apply]

/-- Helper mirroring `ChowlaSelberg.lean`: a quadratic field with an ideal lattice homothetic to
`ℤ + ℤ τ` (`τ ∈ ℍ`) is totally complex. -/
private theorem isTotallyComplex_of_ideal_image_eq {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ)
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {c : ℂ} {τ : UpperHalfPlane} (hc : c ≠ 0)
    (hI : σ '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
      (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} : Set ℂ)) :
    IsTotallyComplex K := by
  classical
  obtain ⟨y₀, -, hy₀⟩ : c * τ ∈ σ '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) :=
    hI ▸ ⟨τ, Submodule.subset_span (by simp), rfl⟩
  obtain ⟨y₁, -, hy₁⟩ : c * 1 ∈ σ '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) :=
    hI ▸ ⟨1, Submodule.subset_span (by simp), rfl⟩
  have hσ : ¬ ComplexEmbedding.IsReal σ := fun h ↦ by
    have h' := congrArg (fun f : K →+* ℂ ↦ f (y₀ / y₁)) (ComplexEmbedding.isReal_iff.mp h)
    rw [ComplexEmbedding.conjugate_coe_eq, map_div₀, hy₀, hy₁, mul_one,
      mul_div_cancel_left₀ _ hc, conj_eq_iff_im] at h'
    exact τ.im_pos.ne' h'
  have h1 : 0 < nrComplexPlaces K :=
    Fintype.card_pos_iff.mpr ⟨⟨InfinitePlace.mk σ, isComplex_mk_iff.mpr hσ⟩⟩
  exact .of_finrank_le_two_mul_nrComplexPlaces (by omega)

/-- **Chowla–Selberg formula for the Euler–Kronecker constant of an imaginary quadratic field**:
`γ_K = 2γ + log(2π) − ½ log |d_K| − (1 / h_K) ∑_C log(4π Im τ_C |η(τ_C)|⁴)`. -/
theorem eulerKroneckerConstant_eq_of_chowlaSelberg {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ) (τ : ClassGroup (𝓞 K) → UpperHalfPlane)
    (hτ : ∀ C, ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K I = C ∧
      ∃ c : ℂ, c ≠ 0 ∧ σ '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
        (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ C : ℂ)} : Set ℂ)) :
    eulerKroneckerConstant K =
      2 * Real.eulerMascheroniConstant + Real.log (2 * Real.pi) -
        Real.log |(discr K : ℝ)| / 2 - (∑ C, (τ C).logPeriod) / classNumber K := by
  have hcs := TauCeti.NumberField.chowlaSelberg_classMean_fundamentalDiscriminantChar hK σ τ hτ
  have hek := eulerKroneckerConstant_quadratic_eq_add_logDeriv hK
  rw [logDeriv_apply] at hek
  have hre_cs := congrArg Complex.re hcs
  have hre_ek := congrArg Complex.re hek
  simp only [ofReal_re, sub_re, add_re] at hre_cs hre_ek
  have hnat : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hd_pos : (0 : ℝ) < |(discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hlog_div : Real.log (2 * Real.pi / Real.sqrt ((discr K).natAbs : ℝ)) =
      Real.log (2 * Real.pi) - Real.log |(discr K : ℝ)| / 2 := by
    rw [hnat, Real.log_div (by positivity) (Real.sqrt_pos.mpr hd_pos).ne',
      Real.log_sqrt hd_pos.le]
  rw [hlog_div] at hre_cs
  linarith

/-- **Chowla–Selberg identity for the first Li coefficient of an imaginary quadratic field**:
all discriminant and `log(2π)` terms cancel identically, leaving
`λ₁(ξ_K) = 1 + γ − (1 / h_K) ∑_C log(4π Im τ_C |η(τ_C)|⁴)`. -/
theorem liCoeff_dedekindXi_one_eq_of_chowlaSelberg {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ) (τ : ClassGroup (𝓞 K) → UpperHalfPlane)
    (hτ : ∀ C, ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K I = C ∧
      ∃ c : ℂ, c ≠ 0 ∧ σ '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
        (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ C : ℂ)} : Set ℂ)) :
    liCoeff (dedekindXi K) 1 =
      1 + Real.eulerMascheroniConstant - (∑ C, (τ C).logPeriod) / classNumber K := by
  obtain ⟨I, -, c, hc, hI⟩ := hτ 1
  have : IsTotallyComplex K := isTotallyComplex_of_ideal_image_eq hK σ hc hI
  rw [liCoeff_dedekindXi_one_eq K, eulerKroneckerConstant_eq_of_chowlaSelberg hK σ τ hτ,
    IsTotallyComplex.nrRealPlaces_eq_zero,
    InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK]
  simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero, Nat.cast_one, one_mul]
  ring

/-- **Unconditional universal upper bound on the Chowla–Selberg logarithmic period mean**:
for every imaginary quadratic field `K`,
`(1 / h_K) ∑_C log(4π Im τ_C |η(τ_C)|⁴) < 1 + γ`. -/
theorem chowlaSelberg_classMean_lt_one_add_eulerMascheroni {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ) (τ : ClassGroup (𝓞 K) → UpperHalfPlane)
    (hτ : ∀ C, ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K I = C ∧
      ∃ c : ℂ, c ≠ 0 ∧ σ '' ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
        (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ C : ℂ)} : Set ℂ)) :
    (∑ C, (τ C).logPeriod) / classNumber K < 1 + Real.eulerMascheroniConstant := by
  have hpos := liCoeff_dedekindXi_one_pos K
  rw [liCoeff_dedekindXi_one_eq_of_chowlaSelberg hK σ τ hτ] at hpos
  linarith

end Ihara

/-! ### Section 2: Lagarias (1999) Positivity Equivalence (`Re(ξ′/ξ) > 0` on `Re s > 1/2`) -/

section Lagarias

/-- **Generic converse of Lagarias's criterion (no nonvanishing hypothesis needed)**:
for an entire function `ξ` with `ξ 0 ≠ 0` and reflection symmetry sending any zero with
`Re ρ < 1/2` to a zero with `Re ρ' > 1/2`, if `0 ≤ Re (logDeriv ξ s)` at every non-zero point
`s` with `1/2 < Re s`, then every zero of `ξ` lies on `Re ρ = 1/2`. -/
theorem forall_re_eq_half_of_re_logDeriv_nonneg {ξ : ℂ → ℂ} (hdiff : Differentiable ℂ ξ)
    (hξ0 : ξ 0 ≠ 0)
    (hpair : ∀ ρ : ℂ, ξ ρ = 0 → ρ.re < 1 / 2 →
      ∃ ρ' : ℂ, ξ ρ' = 0 ∧ 1 / 2 < ρ'.re)
    (hnonneg : ∀ s : ℂ, 1 / 2 < s.re → ξ s ≠ 0 → 0 ≤ (logDeriv ξ s).re)
    {ρ : ℂ} (hρ : ξ ρ = 0) : ρ.re = 1 / 2 := by
  by_contra hne
  obtain ⟨ρ₁, hρ₁, hρ₁_gt⟩ : ∃ ρ₁ : ℂ, ξ ρ₁ = 0 ∧ 1 / 2 < ρ₁.re := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpair ρ hρ hlt
    · exact ⟨ρ, hρ, hgt⟩
  -- Since `ξ` is entire and `ξ 0 ≠ 0`, `ρ₁` is an isolated zero of finite order `m ≥ 1`.
  have hm : MeromorphicOn ξ univ := fun z _ ↦ (hdiff.analyticAt z).meromorphicAt
  have htop0 : meromorphicOrderAt ξ 0 ≠ ⊤ := by
    rw [(hdiff.analyticAt 0).meromorphicOrderAt_eq,
      (hdiff.analyticAt 0).analyticOrderAt_eq_zero.mpr hξ0]
    simp
  have htop : meromorphicOrderAt ξ ρ₁ ≠ ⊤ :=
    hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 0)
      (mem_univ ρ₁) htop0
  have han_ne_top : analyticOrderAt ξ ρ₁ ≠ ⊤ := by
    intro h
    rw [(hdiff.analyticAt ρ₁).meromorphicOrderAt_eq, h] at htop
    exact htop rfl
  obtain ⟨m, hm_eq⟩ := ENat.ne_top_iff_exists.mp han_ne_top
  have hm_pos : 0 < m := by
    have hne0 : analyticOrderAt ξ ρ₁ ≠ 0 :=
      (hdiff.analyticAt ρ₁).analyticOrderAt_ne_zero.mpr hρ₁
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_eq
    exact hne0 hm_eq.symm
  have hord : meromorphicOrderAt ξ ρ₁ = (m : ℤ) := by
    rw [(hdiff.analyticAt ρ₁).meromorphicOrderAt_eq, ← hm_eq]
    simp
  -- Local Laurent expansion `logDeriv ξ z = m / (z - ρ₁) + f z` with `f` analytic at `ρ₁`.
  obtain ⟨f, hf, hfEq⟩ :=
    (hdiff.analyticAt ρ₁).meromorphicAt.exists_analyticAt_logDeriv_sub_order_div
  have hne_ev : ∀ᶠ z : ℂ in 𝓝[≠] ρ₁, ξ z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (hdiff.analyticAt ρ₁).meromorphicAt).mp htop
  -- Approach `ρ₁` from the left along `z_ε = ρ₁ - ε` (`ε > 0`).
  have htend : Tendsto (fun ε : ℝ ↦ ρ₁ - (ε : ℂ)) (𝓝[>] 0) (𝓝[≠] ρ₁) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ ↦ ρ₁ - (ε : ℂ)) :=
        continuous_const.sub Complex.continuous_ofReal
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [sub_eq_self, hε.ne']
  have hf_lt : ∀ᶠ ε : ℝ in 𝓝[>] 0, (f (ρ₁ - (ε : ℂ))).re < (f ρ₁).re + 1 := by
    have h1 : ContinuousAt (fun z : ℂ ↦ (f z).re) ρ₁ :=
      Complex.continuous_re.continuousAt.comp hf.continuousAt
    have h2 : ContinuousAt (fun ε : ℝ ↦ ρ₁ - (ε : ℂ)) 0 :=
      (continuous_const.sub Complex.continuous_ofReal).continuousAt
    have hc : ContinuousAt (fun ε : ℝ ↦ (f (ρ₁ - (ε : ℂ))).re) 0 :=
      ContinuousAt.comp (g := fun z : ℂ ↦ (f z).re) (f := fun ε : ℝ ↦ ρ₁ - (ε : ℂ))
        (by simpa using h1) h2
    have hmem : Iio ((f ρ₁).re + 1) ∈ 𝓝 ((f (ρ₁ - ((0 : ℝ) : ℂ))).re) := by
      simp only [ofReal_zero, sub_zero]
      exact Iio_mem_nhds (by linarith)
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
  set B : ℝ := max ((f ρ₁).re + 1) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hε_small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min (ρ₁.re - 1 / 2) ((m : ℝ) / B) := by
    have hmin_pos : 0 < min (ρ₁.re - 1 / 2) ((m : ℝ) / B) :=
      lt_min (by linarith) (div_pos (Nat.cast_pos.mpr hm_pos) hB_pos)
    exact nhdsWithin_le_nhds (Iio_mem_nhds hmin_pos)
  have hε_pos_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < min (ρ₁.re - 1 / 2) ((m : ℝ) / B) ∧
        (f (ρ₁ - (ε : ℂ))).re < (f ρ₁).re + 1 ∧
        ξ (ρ₁ - (ε : ℂ)) ≠ 0 ∧
        logDeriv ξ (ρ₁ - (ε : ℂ)) -
            (meromorphicOrderAt ξ ρ₁).untop₀ / (ρ₁ - (ε : ℂ) - ρ₁) =
          f (ρ₁ - (ε : ℂ)) :=
    hε_pos_ev.and <| hε_small.and <| hf_lt.and <|
      (htend.eventually hne_ev).and (htend.eventually hfEq)
  obtain ⟨ε, hε_pos, hε_min, hf_bd, hξ_ne, hld_eq⟩ := hall.exists
  have hs_re : 1 / 2 < (ρ₁ - (ε : ℂ)).re := by
    have := lt_of_lt_of_le hε_min (min_le_left _ _)
    simp only [sub_re, ofReal_re]
    linarith
  have hld_re :
      (logDeriv ξ (ρ₁ - (ε : ℂ))).re = (f (ρ₁ - (ε : ℂ))).re - (m : ℝ) / ε := by
    rw [hord, WithTop.untop₀_coe, sub_sub_cancel_left] at hld_eq
    have hdiv : ((m : ℤ) : ℂ) / (-(ε : ℂ)) = (((-(m : ℝ) / ε : ℝ)) : ℂ) := by
      push_cast; ring
    have hsol : logDeriv ξ (ρ₁ - (ε : ℂ)) =
        f (ρ₁ - (ε : ℂ)) + (((-(m : ℝ) / ε : ℝ)) : ℂ) := by
      rw [hdiv] at hld_eq
      linear_combination hld_eq
    rw [hsol, add_re, ofReal_re]
    ring
  have hneg : (logDeriv ξ (ρ₁ - (ε : ℂ))).re < 0 := by
    have hε_B : ε < (m : ℝ) / B := lt_of_lt_of_le hε_min (min_le_right _ _)
    have hB_lt : B < (m : ℝ) / ε := by
      rw [lt_div_iff₀ hB_pos] at hε_B
      rw [lt_div_iff₀ hε_pos]
      linarith
    have hf_le_B : (f ρ₁).re + 1 ≤ B := le_max_left _ _
    linarith
  exact hneg.not_ge (hnonneg (ρ₁ - (ε : ℂ)) hs_re hξ_ne)

/-- **Generic Lagarias (1999) equivalence (nonnegativity form, no zero-existence needed)**:
for an entire order-`≤ 1` function `ξ` with zeros in `0 < Re ρ < 1` and functional symmetry
`ξ (1 − z) = c · conj (ξ (conj z))`, all zeros lie on `Re ρ = 1/2` if and only if
`0 ≤ Re (logDeriv ξ s)` at every non-zero point `s` with `1/2 < Re s`. -/
theorem forall_re_eq_half_iff_re_logDeriv_nonneg {ξ : ℂ → ℂ} {c : ℂ}
    (hord : OrderLE ξ 1) (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ : ℂ, ξ ρ = 0 → ρ.re ∈ Ioo 0 1)
    (hfe : ∀ z : ℂ, ξ (1 - z) = c * conj (ξ (conj z))) :
    (∀ ρ : ℂ, ξ ρ = 0 → ρ.re = 1 / 2) ↔
      ∀ s : ℂ, 1 / 2 < s.re → ξ s ≠ 0 → 0 ≤ (logDeriv ξ s).re := by
  have hξ0 : ξ 0 ≠ 0 := fun h0 ↦ by simpa using (hstrip 0 h0).1
  refine ⟨fun hcrit s hs hne ↦ ?_, fun hnonneg ρ hρ ↦ ?_⟩
  · exact hord.re_logDeriv_nonneg hdiff hξ0 hfe hne fun ρ hρ ↦ by
      rw [hcrit ρ hρ]; exact hs.le
  · refine forall_re_eq_half_of_re_logDeriv_nonneg hdiff hξ0 (fun ρ' hρ' hlt ↦ ?_) hnonneg hρ
    refine ⟨1 - conj ρ', ?_, by simp only [sub_re, one_re, conj_re]; linarith⟩
    rw [hfe (conj ρ'), Complex.conj_conj, hρ', map_zero, mul_zero]

/-- **Generic Lagarias (1999) equivalence (strong strict-positivity form)**:
for an entire order-`≤ 1` function `ξ` with zeros in `0 < Re ρ < 1`, functional symmetry
`ξ (1 − z) = c · conj (ξ (conj z))`, and at least one zero, all zeros lie on `Re ρ = 1/2`
if and only if `ξ s ≠ 0 ∧ 0 < Re (logDeriv ξ s)` for every `s` with `1/2 < Re s`. -/
theorem forall_re_eq_half_iff_re_logDeriv_pos {ξ : ℂ → ℂ} {c : ℂ}
    (hord : OrderLE ξ 1) (hdiff : Differentiable ℂ ξ)
    (hstrip : ∀ ρ : ℂ, ξ ρ = 0 → ρ.re ∈ Ioo 0 1)
    (hfe : ∀ z : ℂ, ξ (1 - z) = c * conj (ξ (conj z)))
    (hzero : ∃ ρ₀ : ℂ, ξ ρ₀ = 0) :
    (∀ ρ : ℂ, ξ ρ = 0 → ρ.re = 1 / 2) ↔
      ∀ s : ℂ, 1 / 2 < s.re → ξ s ≠ 0 ∧ 0 < (logDeriv ξ s).re := by
  have hξ0 : ξ 0 ≠ 0 := fun h0 ↦ by simpa using (hstrip 0 h0).1
  refine ⟨fun hcrit s hs ↦ ?_, fun hpos ↦
    (forall_re_eq_half_iff_re_logDeriv_nonneg hord hdiff hstrip hfe).mpr
      fun s hs _ ↦ (hpos s hs).2.le⟩
  have hs_ne : ξ s ≠ 0 := fun h0 ↦ by linarith [hcrit s h0]
  refine ⟨hs_ne, ?_⟩
  have hB : ∀ ρ : ℂ, ξ ρ = 0 → ρ.re ≤ 1 := fun ρ hρ ↦ (hstrip ρ hρ).2.le
  have hinv := hord.summable_divisor_toNat_mul_re_one_div_of_re_le hdiff (by norm_num) hB hfe
  have hsub := hord.summable_divisor_toNat_mul_re_one_div_sub_of_re_le hdiff (by norm_num) hB hfe s
  rw [hord.re_logDeriv_eq_tsum hdiff hξ0 hinv hfe hs_ne]
  have hdiv_pos :
      ∀ ρ : ℂ, ξ ρ = 0 → 0 < MeromorphicOn.divisor ξ univ ρ := fun ρ hρ ↦ by
    have h2 : ξ 2 ≠ 0 :=
      ne_zero_two_of_zeros_in_Icc fun z hz ↦ Ioo_subset_Icc_self (hstrip z hz)
    have hnat : 0 < analyticOrderNatAt ξ ρ :=
      Nat.pos_of_ne_zero (analyticOrderNatAt_ne_zero_of_eq_zero hdiff h2 hρ)
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt (fun z _ ↦ (hdiff.analyticAt z).meromorphicAt)
      (hdiff.analyticAt ρ) (mem_univ ρ)]
    exact_mod_cast hnat
  obtain ⟨ρ₀, hρ₀⟩ := hzero
  have hρ₀_mem : ρ₀ ∈ (MeromorphicOn.divisor ξ univ).support :=
    Function.mem_support.mpr (hdiv_pos ρ₀ hρ₀).ne'
  have hterm_pos : 0 < ((MeromorphicOn.divisor ξ univ ρ₀).toNat : ℝ) * (1 / (s - ρ₀)).re :=
    divisor_mul_re_one_div_sub_pos (hdiv_pos ρ₀ hρ₀) (by rw [hcrit ρ₀ hρ₀]; exact hs)
  refine hterm_pos.trans_le (hsub.le_tsum ⟨ρ₀, hρ₀_mem⟩ fun ρ _ ↦ ?_)
  exact divisor_mul_re_one_div_sub_nonneg fun hpos_d ↦ by
    have hρz : ξ ρ.1 = 0 := (hdiff.analyticAt ρ.1).apply_eq_zero_of_divisor_ne_zero hpos_d.ne'
    rw [hcrit ρ.1 hρz]
    exact hs.le

/-- **Lagarias (1999) criterion for `ζ` (strong strict-positivity form)**:
`RiemannHypothesis` holds iff `ξ(s) ≠ 0` and `Re (ξ′/ξ)(s) > 0` for all `Re s > 1/2`. -/
theorem riemannHypothesis_iff_re_logDeriv_xi_pos :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re →
        zetaEntireCompletion s ≠ 0 ∧ 0 < (logDeriv zetaEntireCompletion s).re := by
  rw [riemannHypothesis_iff_forall_re_eq_half_zetaEntireCompletion]
  exact forall_re_eq_half_iff_re_logDeriv_pos (c := 1) orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion
    (fun _ hρ ↦ re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)
    (fun z ↦ by rw [one_mul, zetaEntireCompletion_conj, conj_conj, zetaEntireCompletion_one_sub])
    (by obtain ⟨ρ, hρ, -⟩ := unbounded_zeros_zetaEntireCompletion 0; exact ⟨ρ, hρ⟩)

/-- **Lagarias (1999) criterion for `ζ` (nonnegativity form, nonvanishing not assumed)**. -/
theorem riemannHypothesis_iff_re_logDeriv_xi_nonneg :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → zetaEntireCompletion s ≠ 0 →
        0 ≤ (logDeriv zetaEntireCompletion s).re := by
  rw [riemannHypothesis_iff_forall_re_eq_half_zetaEntireCompletion]
  exact forall_re_eq_half_iff_re_logDeriv_nonneg (c := 1) orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion
    (fun _ hρ ↦ re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)
    (fun z ↦ by rw [one_mul, zetaEntireCompletion_conj, conj_conj, zetaEntireCompletion_one_sub])

/-- **Lagarias (1999) criterion for Dedekind `ζ_K` (strong strict-positivity form)**. -/
theorem dedekindERH_iff_re_logDeriv_dedekindXi_pos (K : Type*) [Field K] [NumberField K] :
    DedekindERH K ↔
      ∀ s : ℂ, 1 / 2 < s.re →
        dedekindXi K s ≠ 0 ∧ 0 < (logDeriv (dedekindXi K) s).re := by
  rw [dedekindERH_iff_forall_re_eq_half_dedekindXi]
  have hfe := (dedekindZetaData_hasFunctionalEquation K).entireCompletion_one_sub_eq_mul_conj_conj
    (dedekindZetaData_hasMeromorphicContinuation K)
  simp only [dedekindZetaData_entireCompletion] at hfe
  exact forall_re_eq_half_iff_re_logDeriv_pos
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (fun _ hρ ↦ re_mem_Ioo_of_dedekindXi_eq_zero K hρ) hfe
    (by obtain ⟨ρ, hρ, -⟩ := unbounded_zeros_dedekindXi K 0; exact ⟨ρ, hρ⟩)

/-- **Lagarias (1999) criterion for Dedekind `ζ_K` (nonnegativity form, nonvanishing not
assumed)**. -/
theorem dedekindERH_iff_re_logDeriv_dedekindXi_nonneg (K : Type*) [Field K] [NumberField K] :
    DedekindERH K ↔
      ∀ s : ℂ, 1 / 2 < s.re → dedekindXi K s ≠ 0 →
        0 ≤ (logDeriv (dedekindXi K) s).re := by
  rw [dedekindERH_iff_forall_re_eq_half_dedekindXi]
  have hfe := (dedekindZetaData_hasFunctionalEquation K).entireCompletion_one_sub_eq_mul_conj_conj
    (dedekindZetaData_hasMeromorphicContinuation K)
  simp only [dedekindZetaData_entireCompletion] at hfe
  exact forall_re_eq_half_iff_re_logDeriv_nonneg
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (fun _ hρ ↦ re_mem_Ioo_of_dedekindXi_eq_zero K hρ) hfe

/-- **Lagarias (1999) criterion for primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, strong form)**. -/
theorem dirichletGRH_iff_re_logDeriv_dirichletXi_pos (χ : PrimitiveDirichletCharacter)
    (hχ : χ ≠ 1) :
    DirichletGRH χ.character ↔
      ∀ s : ℂ, 1 / 2 < s.re →
        (dirichletData χ.character χ.isPrimitive).entireCompletion s ≠ 0 ∧
          0 < (logDeriv (dirichletData χ.character χ.isPrimitive).entireCompletion s).re := by
  rw [dirichletGRH_iff_forall_re_eq_half_dirichletXi]
  exact forall_re_eq_half_iff_re_logDeriv_pos
    (dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive)
    ((dirichletData_hasMeromorphicContinuation χ.character
      χ.isPrimitive).differentiable_entireCompletion)
    (fun _ hρ ↦
      re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hρ)
    ((dirichletData_hasFunctionalEquation χ.character
      χ.isPrimitive).entireCompletion_one_sub_eq_mul_conj_conj
      (dirichletData_hasMeromorphicContinuation χ.character χ.isPrimitive))
    (by obtain ⟨ρ, hρ, -⟩ := unbounded_zeros_dirichletXi χ hχ 0; exact ⟨ρ, hρ⟩)

/-- **Lagarias (1999) criterion for primitive Dirichlet `L(s, χ)` (nonnegativity form)**. -/
theorem dirichletGRH_iff_re_logDeriv_dirichletXi_nonneg (χ : PrimitiveDirichletCharacter) :
    DirichletGRH χ.character ↔
      ∀ s : ℂ, 1 / 2 < s.re →
        (dirichletData χ.character χ.isPrimitive).entireCompletion s ≠ 0 →
          0 ≤ (logDeriv (dirichletData χ.character χ.isPrimitive).entireCompletion s).re := by
  rw [dirichletGRH_iff_forall_re_eq_half_dirichletXi]
  exact forall_re_eq_half_iff_re_logDeriv_nonneg
    (dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive)
    ((dirichletData_hasMeromorphicContinuation χ.character
      χ.isPrimitive).differentiable_entireCompletion)
    (fun _ hρ ↦
      re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hρ)
    ((dirichletData_hasFunctionalEquation χ.character
      χ.isPrimitive).entireCompletion_one_sub_eq_mul_conj_conj
      (dirichletData_hasMeromorphicContinuation χ.character χ.isPrimitive))

/-- **Global Lagarias (1999) criterion for `TauCeti.GRH` (strong strict-positivity form)**. -/
theorem grh_iff_re_logDeriv_pos :
    TauCeti.GRH ↔
      (∀ s : ℂ, 1 / 2 < s.re →
        zetaEntireCompletion s ≠ 0 ∧ 0 < (logDeriv zetaEntireCompletion s).re) ∧
      (∀ χ : PrimitiveDirichletCharacter, χ ≠ 1 →
        ∀ s : ℂ, 1 / 2 < s.re →
          (dirichletData χ.character χ.isPrimitive).entireCompletion s ≠ 0 ∧
            0 < (logDeriv (dirichletData χ.character χ.isPrimitive).entireCompletion s).re) := by
  rw [← riemannHypothesis_iff_re_logDeriv_xi_pos]
  refine ⟨fun hGRH ↦ ⟨hGRH.riemannHypothesis, fun χ hχ ↦
    (dirichletGRH_iff_re_logDeriv_dirichletXi_pos χ hχ).mp
      (hGRH.dirichletGRH χ.character)⟩, ?_⟩
  rintro ⟨hRH, hprim⟩
  rw [TauCeti.grh_iff_isPrimitive]
  intro N _ χ hχ
  by_cases h1 : χ = 1
  · subst h1
    exact (TauCeti.dirichletGRH_one_iff).mpr hRH
  · let ψ : PrimitiveDirichletCharacter := ⟨⟨N, NeZero.pos N⟩, χ, hχ⟩
    have hψ : ψ ≠ 1 := fun h ↦ h1 (ψ.character_eq_one_iff.mpr h)
    exact (dirichletGRH_iff_re_logDeriv_dirichletXi_pos ψ hψ).mpr (hprim ψ hψ)

/-- **Global Lagarias (1999) criterion for `TauCeti.GRH` (nonnegativity form)**. -/
theorem grh_iff_re_logDeriv_nonneg :
    TauCeti.GRH ↔
      (∀ s : ℂ, 1 / 2 < s.re → zetaEntireCompletion s ≠ 0 →
        0 ≤ (logDeriv zetaEntireCompletion s).re) ∧
      (∀ χ : PrimitiveDirichletCharacter,
        ∀ s : ℂ, 1 / 2 < s.re →
          (dirichletData χ.character χ.isPrimitive).entireCompletion s ≠ 0 →
            0 ≤ (logDeriv
              (dirichletData χ.character χ.isPrimitive).entireCompletion s).re) := by
  rw [← riemannHypothesis_iff_re_logDeriv_xi_nonneg]
  refine ⟨fun hGRH ↦ ⟨hGRH.riemannHypothesis, fun χ ↦
    (dirichletGRH_iff_re_logDeriv_dirichletXi_nonneg χ).mp
      (hGRH.dirichletGRH χ.character)⟩, ?_⟩
  rintro ⟨hRH, hprim⟩
  rw [TauCeti.grh_iff_isPrimitive]
  intro N _ χ hχ
  let ψ : PrimitiveDirichletCharacter := ⟨⟨N, NeZero.pos N⟩, χ, hχ⟩
  exact (dirichletGRH_iff_re_logDeriv_dirichletXi_nonneg ψ).mpr (hprim ψ)

end Lagarias

/-! ### Section 3: Yun–Zhang (2017) Strict Derivative Positivity under RH / ERH -/

section YunZhang

/-- Any function with a nonzero point and zeros of arbitrarily large norm is not a polynomial. -/
private theorem not_exists_polynomial_of_unbounded_zeros {f : ℂ → ℂ}
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    (hunb : ∀ R : ℝ, ∃ ρ : ℂ, f ρ = 0 ∧ R < ‖ρ‖) :
    ¬ ∃ P : Polynomial ℂ, ∀ z : ℂ, f z = P.eval z := by
  classical
  rintro ⟨P, hP⟩
  have hP0 : P ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := hf_ne
    intro h0
    exact hz₀ (by rw [hP z₀, h0, Polynomial.eval_zero])
  set R : ℝ := ∑ z ∈ P.roots.toFinset, ‖z‖
  obtain ⟨ρ, hρ, hlt⟩ := hunb R
  have hmem : ρ ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hP0).mpr (by rw [Polynomial.IsRoot, ← hP, hρ]))
  have hle : ‖ρ‖ ≤ R :=
    Finset.single_le_sum (f := fun z : ℂ ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) hmem
  linarith

/-- Translation invariance of complex iterated derivatives:
`iteratedDeriv k (z ↦ F (c + z)) z₀ = iteratedDeriv k F (c + z₀)`. -/
private theorem iteratedDeriv_comp_const_add_complex (F : ℂ → ℂ) (c : ℂ) (k : ℕ) :
    ∀ z₀ : ℂ,
      iteratedDeriv k (fun z : ℂ ↦ F (c + z)) z₀ = iteratedDeriv k F (c + z₀) := by
  induction k with
  | zero => intro z₀; simp
  | succ k ih =>
    intro z₀
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun z : ℂ ↦ F (c + z)) =
        fun z : ℂ ↦ iteratedDeriv k F (c + z) := funext ih
    rw [hfun]
    exact deriv_comp_const_add (iteratedDeriv k F) c z₀

/-- Translation invariance of `analyticOrderAt` under `z ↦ c + z`. -/
private theorem analyticOrderAt_comp_const_add (F : ℂ → ℂ) (c : ℂ) :
    analyticOrderAt (fun z : ℂ ↦ F (c + z)) 0 = analyticOrderAt F c := by
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := F) (g := fun z : ℂ ↦ c + z) (z₀ := 0)
    (by fun_prop) (by simp)
  simpa [Function.comp_def] using h

/-- For an entire function `F : ℂ → ℂ`, the `k`-th real derivative of `t ↦ (F t).re` at
`x : ℝ` equals `(iteratedDeriv k F (x : ℂ)).re`. -/
theorem iteratedDeriv_re_ofReal_eq_re_iteratedDeriv {F : ℂ → ℂ} (hdiff : Differentiable ℂ F)
    (k : ℕ) :
    ∀ x : ℝ,
      iteratedDeriv k (fun t : ℝ ↦ (F (t : ℂ)).re) x = (iteratedDeriv k F (x : ℂ)).re := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t : ℝ ↦ (F (t : ℂ)).re) =
        fun t : ℝ ↦ (iteratedDeriv k F (t : ℂ)).re := funext ih
    rw [hfun]
    have hdiff_k : Differentiable ℂ (iteratedDeriv k F) := by
      have h := differentiableOn_iteratedDeriv isOpen_univ hdiff.differentiableOn k
      exact fun z ↦ (h z (mem_univ z)).differentiableAt (isOpen_univ.mem_nhds (mem_univ z))
    have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv k F (t : ℂ))
        (deriv (iteratedDeriv k F) (x : ℂ)) x :=
      (hdiff_k (x : ℂ)).hasDerivAt.comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp).deriv

/-- For real `y > 1`, `0 < (zetaEntireCompletion y).re`. -/
private theorem re_zetaEntireCompletion_pos_of_one_lt {y : ℝ} (hy : 1 < y) :
    0 < (zetaEntireCompletion (y : ℂ)).re := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hy1 : (y : ℂ) ≠ 1 := fun h ↦ hy.ne' (ofReal_injective h)
  have hΓ : (y : ℂ).Gammaℝ = ((Real.pi ^ (-y / 2) * Real.Gamma (y / 2) : ℝ) : ℂ) := by
    rw [Complex.Gammaℝ_def, show -(y : ℂ) / 2 = (((-y / 2 : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow Real.pi_pos.le,
      show (y : ℂ) / 2 = (((y / 2 : ℝ)) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.ofReal_mul]
  have hΓ_ne : (y : ℂ).Gammaℝ ≠ 0 :=
    Gammaℝ_ne_zero_of_re_pos (by simpa using (by linarith : 0 < y))
  have hζ_re : 0 < (riemannZeta (y : ℂ)).re := zero_lt_one.trans (one_lt_riemannZeta_re hy)
  have hval : zetaEntireCompletion (y : ℂ) =
      ((y * (y - 1) * (Real.pi ^ (-y / 2) * Real.Gamma (y / 2)) *
        (riemannZeta (y : ℂ)).re : ℝ) : ℂ) := by
    rw [zetaEntireCompletion_eq_mul hy0 hy1,
      show completedRiemannZeta (y : ℂ) = (y : ℂ).Gammaℝ * riemannZeta (y : ℂ) by
        rw [riemannZeta_def_of_ne_zero hy0, mul_div_cancel₀ _ hΓ_ne],
      hΓ]
    conv_lhs => rw [← ofReal_riemannZeta_ofReal_re y]
    push_cast
    ring
  rw [hval, ofReal_re]
  have h1 : 0 < Real.pi ^ (-y / 2) * Real.Gamma (y / 2) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) h1) hζ_re

/-- `zetaEntireCompletion (1 / 2) ≠ 0`, since `ζ(1/2) < 0`. -/
theorem zetaEntireCompletion_half_ne_zero : zetaEntireCompletion (1 / 2 : ℂ) ≠ 0 := by
  have h0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h1 : (1 / 2 : ℂ) ≠ 1 := by norm_num
  have hΓ : (1 / 2 : ℂ).Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hζ : riemannZeta (1 / 2 : ℂ) ≠ 0 := by
    have hlt := riemannZeta_lt_zero (σ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using hlt.ne
  rw [zetaEntireCompletion_eq_mul h0 h1,
    show completedRiemannZeta (1 / 2 : ℂ) = (1 / 2 : ℂ).Gammaℝ * riemannZeta (1 / 2 : ℂ) by
      rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hΓ]]
  exact mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (mul_ne_zero hΓ hζ)

/-- Centered order-one and paired Hadamard package for `z ↦ zetaEntireCompletion (1/2 + z)`. -/
private theorem zeta_centered_paired_hyps (hRH : RiemannHypothesis) :
    IsCenteredOrderOne (fun z : ℂ ↦ zetaEntireCompletion (1 / 2 + z)) ∧
    (∀ z : ℂ, zetaEntireCompletion (1 / 2 + -z) = 1 * zetaEntireCompletion (1 / 2 + z)) ∧
    (∀ z : ℂ, zetaEntireCompletion (1 / 2 + z) = 0 → z.re = 0) ∧
    (∃ R : ℝ, ∀ x : ℝ, R ≤ x →
      (zetaEntireCompletion (1 / 2 + (x : ℂ))).im = 0 ∧
        0 < (zetaEntireCompletion (1 / 2 + (x : ℂ))).re) ∧
    (¬ ∃ P : Polynomial ℂ, ∀ z : ℂ, zetaEntireCompletion (1 / 2 + z) = P.eval z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (orderLE_zetaEntireCompletion.isCenteredOrderOne
      differentiable_zetaEntireCompletion).comp_mul_add 1 (1 / 2)
    simpa only [one_mul, add_comm] using h
  · intro z
    rw [one_mul, show (1 / 2 : ℂ) + -z = 1 - (1 / 2 + z) by ring, zetaEntireCompletion_one_sub]
  · intro z hz
    have hre := re_eq_half_of_zetaEntireCompletion_eq_zero hRH hz
    simp only [add_re, div_ofNat_re, one_re] at hre
    linarith
  · refine ⟨1, fun x hx ↦ ?_⟩
    have hcast : (1 / 2 : ℂ) + (x : ℂ) = (((1 / 2 + x : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast]
    exact ⟨im_zetaEntireCompletion_ofReal _,
      re_zetaEntireCompletion_pos_of_one_lt (by linarith)⟩
  · refine not_exists_polynomial_of_unbounded_zeros
      ⟨1 / 2, by norm_num [zetaEntireCompletion_one]⟩ fun R ↦ ?_
    obtain ⟨ρ, hρ, hlt⟩ := unbounded_zeros_zetaEntireCompletion (R + 1)
    refine ⟨ρ - 1 / 2, by simpa only [add_sub_cancel] using hρ, ?_⟩
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have htri : ‖ρ‖ ≤ ‖ρ - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ρ - 1 / 2) (1 / 2 : ℂ)
    linarith

/-- **Yun–Zhang (2017, Prop. B.1) for `ζ` on `(1/2, ∞)`**: under `RiemannHypothesis`, every
iterated derivative `ξ^{(k)}(x)` is strictly positive for all `k : ℕ` and all real `x > 1/2`. -/
theorem zetaEntireCompletion_iteratedDeriv_pos_of_rh (hRH : RiemannHypothesis) (k : ℕ)
    {x : ℝ} (hx : 1 / 2 < x) :
    0 < (iteratedDeriv k zetaEntireCompletion (x : ℂ)).re := by
  obtain ⟨hf, hpar, hzeros, hpos, hnonpoly⟩ := zeta_centered_paired_hyps hRH
  have h := pairedHadamard_derivatives_positive hf hpar hzeros hpos hnonpoly k (x - 1 / 2)
    (by linarith)
  rw [iteratedDeriv_comp_const_add_complex] at h
  have hcast : (1 / 2 : ℂ) + ((x - 1 / 2 : ℝ) : ℂ) = (x : ℂ) := by push_cast; ring
  rwa [hcast] at h

/-- Pure real-variable form of `zetaEntireCompletion_iteratedDeriv_pos_of_rh`. -/
theorem zetaEntireCompletion_real_iteratedDeriv_pos_of_rh (hRH : RiemannHypothesis) (k : ℕ)
    {x : ℝ} (hx : 1 / 2 < x) :
    0 < iteratedDeriv k (fun t : ℝ ↦ (zetaEntireCompletion (t : ℂ)).re) x := by
  rw [iteratedDeriv_re_ofReal_eq_re_iteratedDeriv differentiable_zetaEntireCompletion]
  exact zetaEntireCompletion_iteratedDeriv_pos_of_rh hRH k hx

/-- **Yun–Zhang (2017, Prop. B.1) for `ζ` at `s = 1/2`**: under `RiemannHypothesis`, every even
derivative `ξ^{(2j)}(1/2)` is strictly positive for all `j : ℕ`. -/
theorem zetaEntireCompletion_iteratedDeriv_half_pos_of_rh (hRH : RiemannHypothesis) (j : ℕ) :
    0 < (iteratedDeriv (2 * j) zetaEntireCompletion (1 / 2 : ℂ)).re := by
  obtain ⟨hf, hpar, hzeros, hpos, hnonpoly⟩ := zeta_centered_paired_hyps hRH
  have h := pairedHadamard_iteratedDeriv_zero_pos hf hpar hzeros hpos hnonpoly j
  have hord : analyticOrderAt (fun z : ℂ ↦ zetaEntireCompletion (1 / 2 + z)) 0 = 0 := by
    rw [analyticOrderAt_comp_const_add]
    exact (differentiable_zetaEntireCompletion.analyticAt _).analyticOrderAt_eq_zero.mpr
      zetaEntireCompletion_half_ne_zero
  rw [hord, ENat.toNat_zero, zero_add, iteratedDeriv_comp_const_add_complex, add_zero] at h
  exact h

section DedekindYunZhang

variable (K : Type*) [Field K] [NumberField K]

/-- For real `y > 1`, `0 < (dedekindXi K y).re`. -/
private theorem re_dedekindXi_pos_of_one_lt {y : ℝ} (hy : 1 < y) :
    0 < (dedekindXi K (y : ℂ)).re := by
  set D : ℝ := |(discr K : ℝ)|
  have hD_pos : 0 < D := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hD_cast : ((|discr K| : ℤ) : ℂ) = (D : ℂ) := by
    simp only [D, ← Int.cast_abs (R := ℝ), ofReal_intCast]
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hy1 : (y : ℂ) ≠ 1 := fun h ↦ hy.ne' (ofReal_injective h)
  have hy_re : 1 < (y : ℂ).re := by simpa using hy
  have hDpow :
      ((|discr K| : ℤ) : ℂ) ^ (-(y : ℂ) / 2) = (((D ^ (y / 2) : ℝ) : ℂ))⁻¹ := by
    rw [hD_cast, show -(y : ℂ) / 2 = -((y : ℂ) / 2) by ring, cpow_neg,
      show (y : ℂ) / 2 = (((y / 2 : ℝ)) : ℂ) by push_cast; rfl, ofReal_cpow hD_pos.le]
  have hDpow_ne : ((D ^ (y / 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hD_pos _).ne'
  have hΓR_ne : (y : ℂ).Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hΓC_ne : (y : ℂ).Gammaℂ ≠ 0 := Gammaℂ_ne_zero_of_re_pos (by linarith)
  have hΓR : (y : ℂ).Gammaℝ = ((Real.pi ^ (-y / 2) * Real.Gamma (y / 2) : ℝ) : ℂ) := by
    rw [Complex.Gammaℝ_def, show -(y : ℂ) / 2 = (((-y / 2 : ℝ)) : ℂ) by push_cast; ring,
      ← ofReal_cpow Real.pi_pos.le,
      show (y : ℂ) / 2 = (((y / 2 : ℝ)) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, ofReal_mul]
  have hΓC : (y : ℂ).Gammaℂ = ((2 * (2 * Real.pi) ^ (-y) * Real.Gamma y : ℝ) : ℂ) := by
    rw [Complex.Gammaℂ_def, show -(y : ℂ) = (((-y : ℝ)) : ℂ) by push_cast; rfl,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Complex.Gamma_ofReal]
    push_cast; rfl
  have hrel := dedekindZetaC_eq_mul_completedDedekindZeta K hy0 hy1
  rw [dedekindZetaC_eq_dedekindZeta K hy_re, hDpow] at hrel
  have hcomp : completedDedekindZeta K (y : ℂ) =
      ((D ^ (y / 2) : ℝ) : ℂ) * (y : ℂ).Gammaℝ ^ nrRealPlaces K *
        (y : ℂ).Gammaℂ ^ nrComplexPlaces K * NumberField.dedekindZeta K (y : ℂ) := by
    rw [hrel]
    have hR : (y : ℂ).Gammaℝ ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ hΓR_ne
    have hC : (y : ℂ).Gammaℂ ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ hΓC_ne
    rw [inv_pow, inv_pow]
    field_simp [hDpow_ne, hR, hC]
  have hζ_eq :
      NumberField.dedekindZeta K (y : ℂ) =
        (((NumberField.dedekindZeta K (y : ℂ)).re : ℝ) : ℂ) := by
    rw [dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub hy, ofReal_re]
  have hval : dedekindXi K (y : ℂ) =
      ((y * (y - 1) * D ^ (y / 2) *
        (Real.pi ^ (-y / 2) * Real.Gamma (y / 2)) ^ nrRealPlaces K *
        (2 * (2 * Real.pi) ^ (-y) * Real.Gamma y) ^ nrComplexPlaces K *
        (NumberField.dedekindZeta K (y : ℂ)).re : ℝ) : ℂ) := by
    rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K hy0 hy1, hcomp, hΓR, hΓC]
    conv_lhs => rw [hζ_eq]
    push_cast
    ring
  rw [hval, ofReal_re]
  have h1 : 0 < Real.pi ^ (-y / 2) * Real.Gamma (y / 2) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have h2 : 0 < 2 * (2 * Real.pi) ^ (-y) * Real.Gamma y :=
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) _))
      (Real.Gamma_pos_of_pos (by linarith))
  exact mul_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (Real.rpow_pos_of_pos hD_pos _)) (pow_pos h1 _)) (pow_pos h2 _))
    (dedekindZeta_re_pos hy)

/-- Centered order-one and paired Hadamard package for `z ↦ dedekindXi K (1/2 + z)`. -/
private theorem dedekind_centered_paired_hyps (hERH : DedekindERH K) :
    IsCenteredOrderOne (fun z : ℂ ↦ dedekindXi K (1 / 2 + z)) ∧
    (∀ z : ℂ, dedekindXi K (1 / 2 + -z) = 1 * dedekindXi K (1 / 2 + z)) ∧
    (∀ z : ℂ, dedekindXi K (1 / 2 + z) = 0 → z.re = 0) ∧
    (∃ R : ℝ, ∀ x : ℝ, R ≤ x →
      (dedekindXi K (1 / 2 + (x : ℂ))).im = 0 ∧
        0 < (dedekindXi K (1 / 2 + (x : ℂ))).re) ∧
    (¬ ∃ P : Polynomial ℂ, ∀ z : ℂ, dedekindXi K (1 / 2 + z) = P.eval z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hord : OrderLE (dedekindXi K) 1 :=
      orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K
    have h := (hord.isCenteredOrderOne (differentiable_dedekindXi K)).comp_mul_add 1 (1 / 2)
    simpa only [one_mul, add_comm] using h
  · intro z
    rw [one_mul, show (1 / 2 : ℂ) + -z = 1 - (1 / 2 + z) by ring, dedekindXi_one_sub]
  · intro z hz
    have hre := re_eq_half_of_dedekindXi_eq_zero K hERH hz
    simp only [add_re, div_ofNat_re, one_re] at hre
    linarith
  · refine ⟨1, fun x hx ↦ ?_⟩
    have hcast : (1 / 2 : ℂ) + (x : ℂ) = (((1 / 2 + x : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast]
    exact ⟨im_dedekindXi_ofReal K _, re_dedekindXi_pos_of_one_lt K (by linarith)⟩
  · refine not_exists_polynomial_of_unbounded_zeros
      ⟨1 / 2, by norm_num; exact dedekindXi_one_ne_zero K⟩ fun R ↦ ?_
    obtain ⟨ρ, hρ, hlt⟩ := unbounded_zeros_dedekindXi K (R + 1)
    refine ⟨ρ - 1 / 2, by simpa only [add_sub_cancel] using hρ, ?_⟩
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have htri : ‖ρ‖ ≤ ‖ρ - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ρ - 1 / 2) (1 / 2 : ℂ)
    linarith

/-- **Yun–Zhang (2017, Prop. B.1) for Dedekind `ζ_K` on `(1/2, ∞)`**: under `DedekindERH K`,
every iterated derivative `ξ_K^{(k)}(x)` is strictly positive for all `k : ℕ` and all real
`x > 1/2`. -/
theorem dedekindXi_iteratedDeriv_pos_of_erh (hERH : DedekindERH K) (k : ℕ)
    {x : ℝ} (hx : 1 / 2 < x) :
    0 < (iteratedDeriv k (dedekindXi K) (x : ℂ)).re := by
  obtain ⟨hf, hpar, hzeros, hpos, hnonpoly⟩ := dedekind_centered_paired_hyps K hERH
  have h := pairedHadamard_derivatives_positive hf hpar hzeros hpos hnonpoly k (x - 1 / 2)
    (by linarith)
  rw [iteratedDeriv_comp_const_add_complex] at h
  have hcast : (1 / 2 : ℂ) + ((x - 1 / 2 : ℝ) : ℂ) = (x : ℂ) := by push_cast; ring
  rwa [hcast] at h

/-- Pure real-variable form of `dedekindXi_iteratedDeriv_pos_of_erh`. -/
theorem dedekindXi_real_iteratedDeriv_pos_of_erh (hERH : DedekindERH K) (k : ℕ)
    {x : ℝ} (hx : 1 / 2 < x) :
    0 < iteratedDeriv k (fun t : ℝ ↦ (dedekindXi K (t : ℂ)).re) x := by
  rw [iteratedDeriv_re_ofReal_eq_re_iteratedDeriv (differentiable_dedekindXi K)]
  exact dedekindXi_iteratedDeriv_pos_of_erh K hERH k hx

/-- **Yun–Zhang (2017, Prop. B.1) for Dedekind `ζ_K` at `s = 1/2`**: under `DedekindERH K`,
every derivative of order `m + 2j` at `1/2` (where `m = analyticOrderNatAt (dedekindXi K) (1/2)`,
which is automatically even) is strictly positive. -/
theorem dedekindXi_iteratedDeriv_half_pos_of_erh (hERH : DedekindERH K) (j : ℕ) :
    0 < (iteratedDeriv (analyticOrderNatAt (dedekindXi K) (1 / 2) + 2 * j)
      (dedekindXi K) (1 / 2 : ℂ)).re := by
  obtain ⟨hf, hpar, hzeros, hpos, hnonpoly⟩ := dedekind_centered_paired_hyps K hERH
  have h := pairedHadamard_iteratedDeriv_zero_pos hf hpar hzeros hpos hnonpoly j
  rw [analyticOrderAt_comp_const_add,
    iteratedDeriv_comp_const_add_complex, add_zero] at h
  exact h

/-- When `ξ_K(1/2) ≠ 0`, `DedekindERH K` implies strict positivity of every even derivative
`ξ_K^{(2j)}(1/2)` for all `j : ℕ`. -/
theorem dedekindXi_iteratedDeriv_half_even_pos_of_erh (hERH : DedekindERH K)
    (hne : dedekindXi K (1 / 2 : ℂ) ≠ 0) (j : ℕ) :
    0 < (iteratedDeriv (2 * j) (dedekindXi K) (1 / 2 : ℂ)).re := by
  have h := dedekindXi_iteratedDeriv_half_pos_of_erh K hERH j
  have hm : analyticOrderNatAt (dedekindXi K) (1 / 2 : ℂ) = 0 := by
    rw [analyticOrderNatAt,
      ((differentiable_dedekindXi K).analyticAt _).analyticOrderAt_eq_zero.mpr hne,
      ENat.toNat_zero]
  simpa only [hm, zero_add] using h

end DedekindYunZhang

end YunZhang

/-! ### Section 4: Unconditional `Ω_±(x^{1/2 − ε})` Oscillation of `ψ(x) − x` and `ψ_K` -/

section Oscillation

/-- Unconditionally, for every number field `K`, `dedekindZetaC K` is not zero-free to the right
of any `θ < 1/2` (since `dedekindXi K` has a zero, and reflection `ρ ↦ 1 − ρ` puts a zero in
`1/2 ≤ Re ρ < 1`). -/
theorem not_zeroFreeRightOf_dedekindZetaC (K : Type*) [Field K] [NumberField K]
    {θ : ℝ} (hθ : θ < 1 / 2) : ¬ ZeroFreeRightOf θ (dedekindZetaC K) := by
  obtain ⟨ρ, hρ, -⟩ := unbounded_zeros_dedekindXi K 0
  obtain ⟨ρ₀, hρ₀, hre⟩ :
      ∃ ρ₀ : ℂ, dedekindXi K ρ₀ = 0 ∧ 1 / 2 ≤ ρ₀.re := by
    rcases le_or_gt (1 / 2 : ℝ) ρ.re with hle | hlt
    · exact ⟨ρ, hρ, hle⟩
    · refine ⟨1 - ρ, by rw [dedekindXi_one_sub]; exact hρ, ?_⟩
      simp only [sub_re, one_re]
      linarith
  have hord := (dedekindZetaData_hasMeromorphicContinuation K)
    |>.meromorphicOrderAt_continuedL_pos_of_entireCompletion_eq_zero
      (s := ρ₀) (by rw [dedekindZetaData_entireCompletion]; exact hρ₀)
  rw [dedekindZetaData_continuedL] at hord
  intro hzf
  exact hord.not_ge ((zeroFreeRightOf_iff.mp hzf) ρ₀ (lt_of_lt_of_le hθ hre))

/-- Unconditionally, `riemannZeta` is not zero-free to the right of any `θ < 1/2`. -/
theorem not_zeroFreeRightOf_riemannZeta {θ : ℝ} (hθ : θ < 1 / 2) :
    ¬ ZeroFreeRightOf θ riemannZeta := by
  rw [← zeroFreeRightOf_dedekindZetaC_rat_iff]
  exact not_zeroFreeRightOf_dedekindZetaC ℚ hθ

/-- **Unconditional `Ω_-(x^θ)` oscillation of `ψ_K(x) − x`**: for every number field `K`,
every `θ < 1/2`, and every `C : ℝ`, `ψ_K(x) − x` cannot stay `≥ −C x^θ` eventually. -/
theorem not_eventually_neg_rpow_le_primePsi_sub (K : Type*) [Field K] [NumberField K]
    {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ) :
    ¬ (∀ᶠ x in atTop, -C * x ^ θ ≤ primePsi K univ x - x) := by
  intro h
  set θ' : ℝ := max θ 0
  set C' : ℝ := max C 0
  have hθ'_nn : 0 ≤ θ' := le_max_right θ 0
  have hθ'_lt : θ' < 1 / 2 := max_lt hθ (by norm_num)
  have h' : ∀ᶠ x in atTop, -(C' * x ^ θ') ≤ primePsi K univ x - x := by
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hpow : x ^ θ ≤ x ^ θ' := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left θ 0)
    have hpow_nn : 0 ≤ x ^ θ := Real.rpow_nonneg (zero_le_one.trans hx1) θ
    have hC_le : C * x ^ θ ≤ C' * x ^ θ' :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow_nn).trans
        (mul_le_mul_of_nonneg_left hpow (le_max_right C 0))
    linarith
  exact not_zeroFreeRightOf_dedekindZetaC K hθ'_lt
    (zeroFreeRightOf_dedekindZetaC_of_eventually_neg_rpow_le_primePsi_sub K hθ'_nn h')

/-- `Frequently` (`Ω_-`) form of `not_eventually_neg_rpow_le_primePsi_sub`. -/
theorem frequently_primePsi_sub_lt_neg_rpow (K : Type*) [Field K] [NumberField K]
    {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ) :
    ∃ᶠ x in atTop, primePsi K univ x - x < -C * x ^ θ := by
  simpa only [Filter.not_eventually, not_le] using
    not_eventually_neg_rpow_le_primePsi_sub K hθ C

/-- **`Ω_+(x^θ)` oscillation of `ψ_K(x) − x` without real zeros**: for any number field `K`,
`θ < 1/2`, and `C : ℝ`, if `ζ_K` has no real zeros in `(max θ 0, 1)`, then `ψ_K(x) − x`
cannot stay `≤ C x^θ` eventually. -/
theorem not_eventually_primePsi_sub_le_rpow_of_no_real_zero (K : Type*) [Field K] [NumberField K]
    {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ)
    (hreal : ∀ β ∈ Ioo (max θ 0) 1, dedekindZetaC K (β : ℂ) ≠ 0) :
    ¬ (∀ᶠ x in atTop, primePsi K univ x - x ≤ C * x ^ θ) := by
  intro h
  set θ' : ℝ := max θ 0
  set C' : ℝ := max C 0
  have hθ'_nn : 0 ≤ θ' := le_max_right θ 0
  have hθ'_lt : θ' < 1 / 2 := max_lt hθ (by norm_num)
  have h' : ∀ᶠ x in atTop, primePsi K univ x - x ≤ C' * x ^ θ' := by
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hpow : x ^ θ ≤ x ^ θ' := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left θ 0)
    have hpow_nn : 0 ≤ x ^ θ := Real.rpow_nonneg (zero_le_one.trans hx1) θ
    have hC_le : C * x ^ θ ≤ C' * x ^ θ' :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow_nn).trans
        (mul_le_mul_of_nonneg_left hpow (le_max_right C 0))
    linarith
  have hord : ∀ β ∈ Ioo θ' 1,
      meromorphicOrderAt (dedekindZetaC K) (β : ℂ) ≤ 0 := fun β hβ ↦ by
    have hβ1 : (β : ℂ) ≠ 1 := fun heq ↦ hβ.2.ne (ofReal_injective heq)
    exact (analyticAt_dedekindZetaC K hβ1).meromorphicOrderAt_nonpos_iff.mpr (hreal β hβ)
  exact not_zeroFreeRightOf_dedekindZetaC K hθ'_lt
    (zeroFreeRightOf_dedekindZetaC_of_eventually_primePsi_sub_le_rpow K hθ'_nn h' hord)

/-- `Frequently` (`Ω_+`) form of `not_eventually_primePsi_sub_le_rpow_of_no_real_zero`. -/
theorem frequently_rpow_lt_primePsi_sub_of_no_real_zero (K : Type*) [Field K] [NumberField K]
    {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ)
    (hreal : ∀ β ∈ Ioo (max θ 0) 1, dedekindZetaC K (β : ℂ) ≠ 0) :
    ∃ᶠ x in atTop, C * x ^ θ < primePsi K univ x - x := by
  simpa only [Filter.not_eventually, not_le] using
    not_eventually_primePsi_sub_le_rpow_of_no_real_zero K hθ C hreal

/-- **`Ω_+(x^θ)` oscillation of `ψ_K(x) − x` under `DedekindERH K`**
(provided `ζ_K(1/2) ≠ 0`). -/
theorem not_eventually_primePsi_sub_le_rpow_of_erh (K : Type*) [Field K] [NumberField K]
    (hERH : DedekindERH K) (hhalf : dedekindZetaC K (1 / 2 : ℂ) ≠ 0)
    {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ) :
    ¬ (∀ᶠ x in atTop, primePsi K univ x - x ≤ C * x ^ θ) := by
  refine not_eventually_primePsi_sub_le_rpow_of_no_real_zero K hθ C fun β hβ h0 ↦ ?_
  have hβ0 : 0 < β := lt_of_le_of_lt (le_max_right θ 0) hβ.1
  have hβ1 : (β : ℂ) ≠ 1 := fun heq ↦ hβ.2.ne (ofReal_injective heq)
  have hstrip : (β : ℂ) ∈ Ioo (0 : ℝ) 1 ×ℂ univ :=
    ⟨⟨by simpa using hβ0, by simpa using hβ.2⟩, trivial⟩
  have hdiv : 0 < MeromorphicOn.divisor (dedekindZetaC K) univ (β : ℂ) := by
    have han := analyticAt_dedekindZetaC K hβ1
    have hpos : 0 < meromorphicOrderAt (dedekindZetaC K) (β : ℂ) := by
      have hnonneg := han.meromorphicOrderAt_nonneg
      have hne0 : meromorphicOrderAt (dedekindZetaC K) (β : ℂ) ≠ 0 :=
        fun hz ↦ (han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hz) h0
      exact lt_of_le_of_ne hnonneg hne0.symm
    rw [MeromorphicOn.divisor_apply (meromorphic_dedekindZetaC K).meromorphicOn (mem_univ _)]
    obtain ⟨m, hm⟩ :=
      WithTop.ne_top_iff_exists.mp (meromorphicOrderAt_dedekindZetaC_ne_top K β)
    rw [← hm] at hpos ⊢
    simpa using hpos
  have hre : ((β : ℂ)).re = 1 / 2 := (dedekindERH_def K).mp hERH (β : ℂ) hstrip hdiv
  have hβ_eq : (β : ℂ) = 1 / 2 := by
    apply Complex.ext
    · simpa using hre
    · simp
  exact hhalf (hβ_eq ▸ h0)

/-- `Frequently` (`Ω_+`) form of `not_eventually_primePsi_sub_le_rpow_of_erh`. -/
theorem frequently_rpow_lt_primePsi_sub_of_erh (K : Type*) [Field K] [NumberField K]
    (hERH : DedekindERH K) (hhalf : dedekindZetaC K (1 / 2 : ℂ) ≠ 0)
    {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ) :
    ∃ᶠ x in atTop, C * x ^ θ < primePsi K univ x - x := by
  simpa only [Filter.not_eventually, not_le] using
    not_eventually_primePsi_sub_le_rpow_of_erh K hERH hhalf hθ C

/-- **Unconditional `Ω_-(x^θ)` oscillation of `ψ(x) − x` for `ζ`**:
for every `θ < 1/2` and `C : ℝ`, `ψ(x) − x` cannot stay `≥ −C x^θ` eventually. -/
theorem not_eventually_neg_rpow_le_psi_sub {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ) :
    ¬ (∀ᶠ x in atTop, -C * x ^ θ ≤ Chebyshev.psi x - x) := by
  simpa only [← primePsi_rat_univ] using not_eventually_neg_rpow_le_primePsi_sub ℚ hθ C

/-- **Unconditional `Ω_+(x^θ)` oscillation of `ψ(x) − x` for `ζ`**:
for every `θ < 1/2` and `C : ℝ`, `ψ(x) − x` cannot stay `≤ C x^θ` eventually. -/
theorem not_eventually_psi_sub_le_rpow {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ) :
    ¬ (∀ᶠ x in atTop, Chebyshev.psi x - x ≤ C * x ^ θ) := by
  have hreal : ∀ β ∈ Ioo (max θ 0) 1, dedekindZetaC ℚ (β : ℂ) ≠ 0 := fun β hβ ↦ by
    have hβ0 : 0 < β := lt_of_le_of_lt (le_max_right θ 0) hβ.1
    have hβ1 : (β : ℂ) ≠ 1 := fun heq ↦ hβ.2.ne (ofReal_injective heq)
    rw [dedekindZetaC_rat_eq_riemannZeta hβ1]
    exact (riemannZeta_lt_zero hβ0 hβ.2).ne
  simpa only [← primePsi_rat_univ] using
    not_eventually_primePsi_sub_le_rpow_of_no_real_zero ℚ hθ C hreal

/-- `Frequently` (`Ω_-`) form of `not_eventually_neg_rpow_le_psi_sub`. -/
theorem frequently_psi_sub_lt_neg_rpow {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ) :
    ∃ᶠ x in atTop, Chebyshev.psi x - x < -C * x ^ θ := by
  simpa only [Filter.not_eventually, not_le] using not_eventually_neg_rpow_le_psi_sub hθ C

/-- `Frequently` (`Ω_+`) form of `not_eventually_psi_sub_le_rpow`. -/
theorem frequently_rpow_lt_psi_sub {θ : ℝ} (hθ : θ < 1 / 2) (C : ℝ) :
    ∃ᶠ x in atTop, C * x ^ θ < Chebyshev.psi x - x := by
  simpa only [Filter.not_eventually, not_le] using not_eventually_psi_sub_le_rpow hθ C

end Oscillation

end TauTrack.S75
