module

public import TauTrack.S75.LiDerivative
public import TauTrack.S75.WeilEquivalence
public import TauTrack.S75.DedekindOrigin
public import TauTrack.S75.DirichletOrigin
import TauTrack.S75.HeckeClassRiesz
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import Mathlib.Tactic

/-!
# Li's criterion across the S75 explicit-formula tower (S80, Stages L1–L4)

Combining the weighted/multiplicity-weighted/distinct-zero Li engine (`LiCriterion.lean`),
Xian-Jin Li's 1997 derivative identity (`LiDerivative.lean`), and the unconditional Hadamard
completions of the `S75` tower (`WeilEquivalence.lean`), this file proves:

* **Stage L1 (Zero unboundedness / infinitude)** uniformly across all five families via Hadamard's
  partial-fraction expansion (`unbounded_zeros_of_unbounded_logDeriv`) and Gauss's digamma lower
  bound (`re_digamma_nat_add_ge`):
  `unbounded_zeros_zetaEntireCompletion`, `unbounded_zeros_dedekindXi`,
  `unbounded_zeros_dirichletXi`, `IsRayCompletion.unbounded_zeros`, and
  `IsCuspCompletion.unbounded_zeros`.
* **Stages L2–L3 (Riemann `ζ`)**: unconditional `↔` equivalences between `RiemannHypothesis` and
  * multiplicity-weighted Li nonnegativity (`riemannHypothesis_iff_li_nonneg`) and strict positivity
    (`riemannHypothesis_iff_li_pos`),
  * distinct-zero Bombieri–Lagarias strict positivity (`riemannHypothesis_iff_li_distinct_pos`),
  * Xian-Jin Li's 1997 derivative criterion in both complex
    (`riemannHypothesis_iff_li_derivative_pos`) and pure real-variable
    (`riemannHypothesis_iff_li_derivative_real_pos`) forms.
* **Stage L4 (GRH Li criterion across the `S75` tower)**:
  * **Dedekind `ζ_K`** for every number field `K` (`dedekindERH_iff_li_nonneg`,
    `dedekindERH_iff_li_pos`, `dedekindERH_iff_li_distinct_pos`,
    `dedekindERH_iff_li_derivative_pos`, `dedekindERH_iff_li_derivative_real_pos`), including the
    pure real-variable Li 1997 formula via the Dirichlet class number formula.
  * **Primitive Dirichlet `L(s, χ)`** (`χ ≠ 1`, real or complex) and **global `TauCeti.GRH`**
    (`dirichletGRH_iff_li_nonneg`, `dirichletGRH_iff_li_pos`, `dirichletGRH_iff_li_distinct_pos`,
    `dirichletGRH_iff_li_derivative_pos`, `grh_iff_li_pos`, `grh_iff_li_derivative_pos`).
  * **Ideal class & ramified primitive ray class `L(s, ψ)`** (`IsRayCompletion.heckeGRH_iff_li_*`,
    `heckeClassGRH_iff_li_pos`, `heckeClassGRH_iff_li_derivative_pos`,
    `rayClassGRH_iff_li_pos`, `rayClassGRH_iff_li_derivative_pos`).
  * **Automorphic cusp completions** (`IsCuspCompletion.grh_iff_li_nonneg`,
    `IsCuspCompletion.grh_iff_li_pos`, `IsCuspCompletion.grh_iff_li_distinct_pos`,
    `IsCuspCompletion.grh_iff_li_derivative_pos`).

Classical: Xian-Jin Li (1997), Bombieri–Lagarias (1999), Lagarias (2007).
-/

@[expose] public section

namespace TauTrack.S75

open Complex MeasureTheory Set Filter Topology NumberField NumberField.InfinitePlace
  TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields
open scoped ComplexConjugate

/-! ### Shared Stage L1 helpers: `LSeries` uniform bound & Gamma digamma lower bounds -/

/-- If `LSeries a 2` converges absolutely, then `‖LSeries a σ‖` is uniformly bounded for all real
`σ ≥ 2`. -/
theorem norm_LSeries_le_of_two_le {a : ℕ → ℂ} (hsum : LSeriesSummable a 2) {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖LSeries a σ‖ ≤ ∑' n : ℕ, ‖LSeries.term a 2 n‖ := by
  have hnorm2 : Summable fun n : ℕ ↦ ‖LSeries.term a 2 n‖ := hsum.norm
  have hle_term : ∀ n : ℕ, ‖LSeries.term a σ n‖ ≤ ‖LSeries.term a 2 n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, norm_div]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hnorm_σ : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
      have hnorm_2 : ‖(n : ℂ) ^ (2 : ℂ)‖ = (n : ℝ) ^ (2 : ℝ) := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp
      rw [hnorm_σ, hnorm_2]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hn_pos 2)
        (Real.rpow_le_rpow_of_exponent_le hn1 hσ)
  have hnorm_σ : Summable fun n : ℕ ↦ ‖LSeries.term a σ n‖ :=
    hnorm2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term
  calc ‖LSeries a σ‖ = ‖∑' n : ℕ, LSeries.term a σ n‖ := rfl
    _ ≤ ∑' n : ℕ, ‖LSeries.term a σ n‖ := norm_tsum_le_tsum_norm hnorm_σ
    _ ≤ ∑' n : ℕ, ‖LSeries.term a 2 n‖ := hnorm_σ.tsum_le_tsum hle_term hnorm2

/-- Lower bound for `Re (logDeriv Gammaℝ (2N + 2))` for `1 ≤ N`. -/
private theorem re_logDeriv_Gammaℝ_two_mul_add_two_ge {N : ℕ} (hN : 1 ≤ N) :
    (Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log Real.pi) / 2 ≤
      (logDeriv Complex.Gammaℝ ((2 * N + 2 : ℕ) : ℂ)).re := by
  have hne : ∀ m : ℕ, ((2 * N + 2 : ℕ) : ℂ) ≠ -(2 * (m : ℂ)) := fun m h ↦ by
    have := congrArg Complex.re h
    simp only [natCast_re, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at this
    push_cast at this
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.logDeriv_Gammaℝ hne]
  have hdiv : (((2 * N + 2 : ℕ) : ℂ) / 2) = (N : ℂ) + (1 : ℝ) := by
    push_cast; ring
  rw [hdiv]
  have hdig := re_digamma_nat_add_ge (a := 1) one_pos hN
  simp only [sub_re, div_ofNat_re, ofReal_re]
  linarith

/-- Lower bound for `Re (logDeriv Gammaℝ (2N + 3))` for `1 ≤ N`. -/
private theorem re_logDeriv_Gammaℝ_two_mul_add_three_ge {N : ℕ} (hN : 1 ≤ N) :
    (Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log Real.pi) / 2 ≤
      (logDeriv Complex.Gammaℝ (((2 * N + 2 : ℕ) : ℂ) + 1)).re := by
  have hne : ∀ m : ℕ, (((2 * N + 2 : ℕ) : ℂ) + 1) ≠ -(2 * (m : ℂ)) := fun m h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, one_re, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul,
      sub_zero] at this
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.logDeriv_Gammaℝ hne]
  have hdiv : ((((2 * N + 2 : ℕ) : ℂ) + 1) / 2) = (N : ℂ) + ((3 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hdiv]
  have hdig := re_digamma_nat_add_ge (a := 3 / 2) (by norm_num) hN
  simp only [sub_re, div_ofNat_re, ofReal_re]
  linarith

/-- Lower bound for `Re (logDeriv Gammaℝ (2N + 4))` for `1 ≤ N`. -/
private theorem re_logDeriv_Gammaℝ_two_mul_add_four_ge {N : ℕ} (hN : 1 ≤ N) :
    (Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log Real.pi) / 2 ≤
      (logDeriv Complex.Gammaℝ (((2 * N + 2 : ℕ) : ℂ) + 2)).re := by
  have hne : ∀ m : ℕ, (((2 * N + 2 : ℕ) : ℂ) + 2) ≠ -(2 * (m : ℂ)) := fun m h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, re_ofNat, neg_re, mul_re, im_ofNat, zero_mul,
      sub_zero] at this
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.logDeriv_Gammaℝ hne]
  have hdiv : ((((2 * N + 2 : ℕ) : ℂ) + 2) / 2) = (N : ℂ) + ((2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hdiv]
  have hdig := re_digamma_nat_add_ge (a := 2) two_pos hN
  simp only [sub_re, div_ofNat_re, ofReal_re]
  linarith

/-- Lower bound for `Re (logDeriv Gammaℂ (2N + 2 + μ))` for `0 ≤ μ` and `1 ≤ N`. -/
private theorem re_logDeriv_Gammaℂ_two_mul_add_two_add_ge {μ : ℝ} (hμ : 0 ≤ μ) {N : ℕ}
    (hN : 1 ≤ N) :
    Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi) ≤
      (logDeriv Complex.Gammaℂ (((2 * N + 2 : ℕ) : ℂ) + μ)).re := by
  have hne : ∀ m : ℕ, (((2 * N + 2 : ℕ) : ℂ) + μ) ≠ -(m : ℂ) := fun m h ↦ by
    have := congrArg Complex.re h
    simp only [add_re, natCast_re, ofReal_re, neg_re] at this
    push_cast at this
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.logDeriv_Gammaℂ hne]
  have hsplit : (((2 * N + 2 : ℕ) : ℂ) + μ) = (((2 * N + 1 : ℕ) : ℂ)) + ((1 + μ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit]
  have hdig := re_digamma_nat_add_ge (a := 1 + μ) (by linarith) (N := 2 * N + 1) (by omega)
  have hlog_le : Real.log ((N : ℝ) + 1) ≤ Real.log (((2 * N + 1 : ℕ) : ℝ) + 1) := by
    refine Real.log_le_log (by positivity) ?_
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) N]
  simp only [sub_re, ofReal_re]
  linarith

/-- Logarithmic growth of `Re (logDeriv F (2N + 2))` supplies the unboundedness hypothesis of
`unbounded_zeros_of_unbounded_logDeriv`. -/
private theorem exists_unbounded_logDeriv_of_log_lower {F : ℂ → ℂ} {c C : ℝ} (hc : 0 < c)
    (hFne : ∀ N : ℕ, 1 ≤ N → F ((2 * N + 2 : ℕ) : ℂ) ≠ 0)
    (hge : ∀ N : ℕ, 1 ≤ N →
      c * Real.log ((N : ℝ) + 1) - C ≤ (logDeriv F ((2 * N + 2 : ℕ) : ℂ)).re) :
    ∀ R₀ M : ℝ, ∃ σ : ℝ, R₀ < σ ∧ F σ ≠ 0 ∧ M < ‖logDeriv F σ‖ := by
  intro R₀ M
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt R₀
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.exp ((M + C) / c))
  set N : ℕ := max 1 (max N₁ N₂)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨((2 * N + 2 : ℕ) : ℝ), ?_, ?_, ?_⟩
  · have hN₁' : R₀ < (N : ℝ) := hN₁.trans_le (by exact_mod_cast hNN₁)
    push_cast
    linarith
  · simpa only [Complex.ofReal_natCast] using hFne N hN1
  · have hexp_lt : Real.exp ((M + C) / c) < (N : ℝ) + 1 := by
      have : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN₂
      linarith
    have hlog_gt : (M + C) / c < Real.log ((N : ℝ) + 1) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt
    have hmul_gt : M + C < c * Real.log ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ hc).mp hlog_gt
      linarith
    have hre := hge N hN1
    have hcast : (((2 * N + 2 : ℕ) : ℝ) : ℂ) = ((2 * N + 2 : ℕ) : ℂ) := Complex.ofReal_natCast _
    rw [hcast]
    exact lt_of_lt_of_le (by linarith) (hre.trans (Complex.re_le_norm _))

/-! ### Family 1: Riemann `ζ` (Stages L1, L2, L3) -/

/-- **Stage L1 for `ζ`**: `zetaEntireCompletion` has zeros of arbitrarily large norm. -/
theorem unbounded_zeros_zetaEntireCompletion :
    ∀ R : ℝ, ∃ ρ : ℂ, zetaEntireCompletion ρ = 0 ∧ R < ‖ρ‖ := by
  set B : ℝ := -(logDeriv riemannZeta (2 : ℝ)).re
  refine unbounded_zeros_of_unbounded_logDeriv orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion (by simp [zetaEntireCompletion_zero]) ?_
  refine exists_unbounded_logDeriv_of_log_lower (c := 1 / 2)
    (C := (1 + Real.eulerMascheroniConstant + Real.log Real.pi) / 2 + B) (by norm_num)
    (fun N _ ↦ zetaEntireCompletion_ne_zero_of_one_le_re (by norm_cast; omega))
    fun N hN ↦ ?_
  set s : ℂ := ((2 * N + 2 : ℕ) : ℂ)
  have hs_re : 1 < s.re := by simp only [s, natCast_re]; norm_cast; omega
  have hs_re2 : 2 ≤ s.re := by simp only [s, natCast_re]; norm_cast; omega
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs_re; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at hs_re; linarith
  have hΓ : s.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
  have heq : zetaEntireCompletion =ᶠ[𝓝 s]
      fun z : ℂ ↦ z * (z - 1) * (z.Gammaℝ * riemannZeta z) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs_re] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; linarith
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz; linarith
    have hzΓ : z.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    rw [zetaEntireCompletion_eq_mul hz0 hz1, riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hzΓ]
  have hdΓ : DifferentiableAt ℂ Complex.Gammaℝ s := by
    have hfun : Complex.Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) :=
      funext Complex.Gammaℝ_def
    rw [hfun]
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) s :=
      (differentiableAt_id.neg.div_const 2).const_cpow
        (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) s := by
      refine (Complex.differentiableAt_Gamma _ ?_).comp s (differentiableAt_id.div_const 2)
      intro m hm
      have := congrArg Complex.re hm
      simp only [div_ofNat_re, neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact h1.mul h2
  have hdζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hlog : logDeriv zetaEntireCompletion s =
      s⁻¹ + (s - 1)⁻¹ + logDeriv Complex.Gammaℝ s + logDeriv riemannZeta s := by
    have hsub : logDeriv (fun z : ℂ ↦ z - 1) s = (s - 1)⁻¹ := by simp [logDeriv_apply]
    rw [(logDeriv_congr_nhds heq).eq_of_nhds,
      logDeriv_fun_mul (f := fun z ↦ z * (z - 1)) (g := fun z ↦ z.Gammaℝ * riemannZeta z) s
        (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hΓ hζ) (by fun_prop) (hdΓ.mul hdζ),
      logDeriv_fun_mul (f := fun z ↦ z) (g := fun z ↦ z - 1) s hs0 (sub_ne_zero.mpr hs1)
        (by fun_prop) (by fun_prop),
      logDeriv_fun_mul (f := Complex.Gammaℝ) (g := riemannZeta) s hΓ hζ hdΓ hdζ,
      logDeriv_id', one_div, hsub]
    ring
  rw [hlog]
  have hB : ‖logDeriv riemannZeta s‖ ≤ B := by
    have h1 := DirichletCharacter.norm_logDeriv_LFunction_le_of_le_re (1 : DirichletCharacter ℂ 1)
      (s := s) (σ := 2) (by norm_num) hs_re2
    rwa [DirichletCharacter.LFunction_modOne_eq] at h1
  have hre_ζ : -B ≤ (logDeriv riemannZeta s).re := by
    have habs : |(logDeriv riemannZeta s).re| ≤ B := (Complex.abs_re_le_norm _).trans hB
    linarith [(abs_le.mp habs).1]
  have hre_inv1 : 0 ≤ (s⁻¹).re := by
    rw [Complex.inv_re]; exact div_nonneg (by simp [s]; positivity) (Complex.normSq_nonneg _)
  have hre_inv2 : 0 ≤ ((s - 1)⁻¹).re := by
    rw [Complex.inv_re]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    simp only [sub_re, one_re]; linarith
  have hdig := re_logDeriv_Gammaℝ_two_mul_add_two_ge hN
  simp only [add_re]
  linarith

/-- **Stage L3 for `ζ` (complex form)**: Xian-Jin Li's 1997 derivative formula for
`zetaEntireCompletion`. -/
theorem liCoeff_zetaEntireCompletion_eq_re_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) :
    liCoeff zetaEntireCompletion n =
      (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (zetaEntireCompletion s)) 1 /
        ((n - 1).factorial : ℂ)).re := by
  refine liCoeff_eq_re_iteratedDeriv_pow_mul_log_of_one_sub orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion
    (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ))
    (by simp [zetaEntireCompletion_zero])
    (by rw [zetaEntireCompletion_one]; exact one_mem_slitPlane)
    (re_logDeriv_one_eq_neg_re_logDeriv_zero_of_one_sub differentiable_zetaEntireCompletion
      one_ne_zero fun s ↦ by rw [one_mul, zetaEntireCompletion_one_sub])
    (fun ρ ↦ by
      rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
        zetaZeroMult_one_sub]) hn

/-- **Stage L3 for `ζ` (pure real-variable 1997 Li formula)**:
`λ_n(ζ) = (1 / (n − 1)!) · (d^n / dx^n)|_{x=1} [ x^(n − 1) · Real.log (Re (ξ(x))) ]`. -/
theorem liCoeff_zetaEntireCompletion_eq_iteratedDeriv_real {n : ℕ} (hn : 1 ≤ n) :
    liCoeff zetaEntireCompletion n =
      iteratedDeriv n (fun x : ℝ ↦ x ^ (n - 1) * Real.log (zetaEntireCompletion x).re) 1 /
        ((n - 1).factorial : ℝ) := by
  refine liCoeff_eq_iteratedDeriv_real_log_of_one_sub orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion
    (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ))
    (by simp [zetaEntireCompletion_zero]) im_zetaEntireCompletion_ofReal
    (by rw [zetaEntireCompletion_one]; norm_num)
    (re_logDeriv_one_eq_neg_re_logDeriv_zero_of_one_sub differentiable_zetaEntireCompletion
      one_ne_zero fun s ↦ by rw [one_mul, zetaEntireCompletion_one_sub])
    (fun ρ ↦ by
      rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
        zetaZeroMult_one_sub]) hn

/-- **Li's criterion for `ζ` (multiplicity-weighted nonnegativity form)**. -/
theorem riemannHypothesis_iff_li_nonneg :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff zetaEntireCompletion n := by
  rw [riemannHypothesis_iff_forall_re_eq_half_zetaEntireCompletion]
  have hstrip : ∀ ρ, zetaEntireCompletion ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)
  exact forall_re_eq_half_iff_liCoeff_nonneg orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion (by norm_num) hstrip (by simp [zetaEntireCompletion_zero])
    (pair_of_analyticOrderNatAt_one_sub differentiable_zetaEntireCompletion hstrip fun ρ ↦ by
      rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
        zetaZeroMult_one_sub])

/-- **Li's criterion for `ζ` (multiplicity-weighted strict positivity form)**. -/
theorem riemannHypothesis_iff_li_pos :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff zetaEntireCompletion n := by
  rw [riemannHypothesis_iff_forall_re_eq_half_zetaEntireCompletion]
  have hstrip : ∀ ρ, zetaEntireCompletion ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)
  exact forall_re_eq_half_iff_liCoeff_pos orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion (by norm_num) hstrip (by simp [zetaEntireCompletion_zero])
    (pair_of_analyticOrderNatAt_one_sub differentiable_zetaEntireCompletion hstrip fun ρ ↦ by
      rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
        zetaZeroMult_one_sub])
    unbounded_zeros_zetaEntireCompletion

/-- **Bombieri–Lagarias distinct-zero Li criterion for `ζ`** (strict positivity over distinct
zeros). -/
theorem riemannHypothesis_iff_li_distinct_pos :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeffDistinct zetaEntireCompletion n := by
  rw [riemannHypothesis_iff_forall_re_eq_half_zetaEntireCompletion]
  have hstrip : ∀ ρ, zetaEntireCompletion ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ)
  exact forall_re_eq_half_iff_liCoeffDistinct_pos orderLE_zetaEntireCompletion
    differentiable_zetaEntireCompletion (by norm_num) hstrip (by simp [zetaEntireCompletion_zero])
    (pair_of_analyticOrderNatAt_one_sub differentiable_zetaEntireCompletion hstrip fun ρ ↦ by
      rw [← zetaZeroMult_eq_analyticOrderNatAt, ← zetaZeroMult_eq_analyticOrderNatAt,
        zetaZeroMult_one_sub])
    unbounded_zeros_zetaEntireCompletion

/-- **Xian-Jin Li's 1997 Theorem 1 for `ζ` (complex derivative form)**: `RiemannHypothesis` holds
iff `Re ((1 / (n − 1)!) · (d^n / ds^n)|_{s=1} [s^(n − 1) · log ξ(s)]) > 0` for all `n ≥ 1`. -/
theorem riemannHypothesis_iff_li_derivative_pos :
    RiemannHypothesis ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (zetaEntireCompletion s)) 1 /
          ((n - 1).factorial : ℂ)).re := by
  rw [riemannHypothesis_iff_li_pos]
  exact forall₂_congr fun n hn ↦ by rw [liCoeff_zetaEntireCompletion_eq_re_iteratedDeriv hn]

/-- **Xian-Jin Li's 1997 Theorem 1 for `ζ` (pure real-variable form)**: `RiemannHypothesis` holds
iff `(1 / (n − 1)!) · (d^n / dx^n)|_{x=1} [x^(n − 1) · Real.log (Re (ξ(x)))] > 0` for all
`n ≥ 1`. -/
theorem riemannHypothesis_iff_li_derivative_real_pos :
    RiemannHypothesis ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < iteratedDeriv n (fun x : ℝ ↦ x ^ (n - 1) * Real.log (zetaEntireCompletion x).re) 1 /
          ((n - 1).factorial : ℝ) := by
  rw [riemannHypothesis_iff_li_pos]
  exact forall₂_congr fun n hn ↦ by rw [liCoeff_zetaEntireCompletion_eq_iteratedDeriv_real hn]

/-! ### Family 2: Dedekind `ζ_K` (`DedekindERH K`) -/

section DedekindLi

variable (K : Type*) [Field K] [NumberField K]

/-- Every number field has at least one archimedean place (`0 < r₁ + r₂`). -/
theorem nrRealPlaces_add_nrComplexPlaces_pos :
    0 < nrRealPlaces K + nrComplexPlaces K := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  omega

/-- `dedekindXi K` is real on the real axis. -/
theorem im_dedekindXi_ofReal (x : ℝ) : (dedekindXi K x).im = 0 := by
  have hne01 : ∀ y : ℝ, y ≠ 0 → y ≠ 1 → (dedekindXi K y).im = 0 := fun y hy0 hy1 ↦ by
    have h0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
    have h1 : (y : ℂ) ≠ 1 := fun h ↦ hy1 (Complex.ofReal_injective h)
    have hconj : conj (dedekindXi K y) = dedekindXi K y := by
      rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K h0 h1]
      simp only [map_mul, map_sub, map_one, Complex.conj_ofReal]
      rw [← completedDedekindZeta_conj K (y : ℂ), Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.mp hconj
  by_cases hx : x ≠ 0 ∧ x ≠ 1
  · exact hne01 x hx.1 hx.2
  · have hcont : Continuous fun y : ℝ ↦ (dedekindXi K y).im :=
      Complex.continuous_im.comp ((differentiable_dedekindXi K).continuous.comp
        Complex.continuous_ofReal)
    have ht1 : Tendsto (fun y : ℝ ↦ (dedekindXi K y).im) (𝓝[>] x) (𝓝 (dedekindXi K x).im) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun y : ℝ ↦ (dedekindXi K y).im) (𝓝[>] x) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ y : ℝ in 𝓝[>] x, y ≠ 0 ∧ y ≠ 1 := by
        have h1 : ∀ᶠ y : ℝ in 𝓝[>] x, x < y := self_mem_nhdsWithin
        have h2 : ∀ᶠ y : ℝ in 𝓝[>] x, y < x + 1 :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
        filter_upwards [h1, h2] with y hy1 hy2
        rcases not_and_or.mp hx with h0 | h1'
        · rw [not_not] at h0; subst h0; exact ⟨by linarith, by linarith⟩
        · rw [not_not] at h1'; subst h1'; exact ⟨by linarith, by linarith⟩
      filter_upwards [hev] with y ⟨hy0, hy1⟩
      exact (hne01 y hy0 hy1).symm
    exact tendsto_nhds_unique ht1 ht2

/-- `0 < (dedekindXi K 1).re`, proved directly from the Dirichlet class number formula. -/
theorem re_dedekindXi_one_pos : 0 < (dedekindXi K 1).re := by
  set D : ℝ := |(discr K : ℝ)|
  have hD_pos : 0 < D := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hD_cast : ((|discr K| : ℤ) : ℂ) = (D : ℂ) := by
    simp only [D, ← Int.cast_abs (R := ℝ), Complex.ofReal_intCast]
  have hGammaℝ_ofReal : ∀ y : ℝ, 0 < y →
      Complex.Gammaℝ (y : ℂ) = ((Real.pi ^ (-y / 2) * Real.Gamma (y / 2) : ℝ) : ℂ) := by
    intro y _
    rw [Complex.Gammaℝ_def, show -(y : ℂ) / 2 = (((-y / 2 : ℝ)) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow Real.pi_pos.le,
      show (y : ℂ) / 2 = (((y / 2 : ℝ)) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.ofReal_mul]
  have hGammaℂ_ofReal : ∀ y : ℝ, 0 < y →
      Complex.Gammaℂ (y : ℂ) = ((2 * (2 * Real.pi) ^ (-y) * Real.Gamma y : ℝ) : ℂ) := by
    intro y _
    rw [Complex.Gammaℂ_def, show -(y : ℂ) = (((-y : ℝ)) : ℂ) by push_cast; rfl,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Complex.Gamma_ofReal]
    push_cast; rfl
  have hgt : ∀ y : ℝ, 1 < y →
      dedekindXi K y =
        ((y * D ^ (y / 2) * (Real.pi ^ (-y / 2) * Real.Gamma (y / 2)) ^ nrRealPlaces K *
            (2 * (2 * Real.pi) ^ (-y) * Real.Gamma y) ^ nrComplexPlaces K : ℝ) : ℂ) *
          (((y : ℂ) - 1) * NumberField.dedekindZeta K y) := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hy1 : (y : ℂ) ≠ 1 := fun h ↦ (ne_of_gt hy) (Complex.ofReal_injective h)
    have hy_re : 1 < (y : ℂ).re := by simpa using hy
    have hDpow : ((|discr K| : ℤ) : ℂ) ^ (-(y : ℂ) / 2) =
        (((D ^ (y / 2) : ℝ) : ℂ))⁻¹ := by
      rw [hD_cast, show -(y : ℂ) / 2 = -((y : ℂ) / 2) by ring, cpow_neg,
        show (y : ℂ) / 2 = (((y / 2 : ℝ)) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow hD_pos.le]
    have hDpow_ne : ((D ^ (y / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hD_pos _).ne'
    have hΓR_ne : (y : ℂ).Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hΓC_ne : (y : ℂ).Gammaℂ ≠ 0 := Gammaℂ_ne_zero_of_re_pos (by linarith)
    have hrel := dedekindZetaC_eq_mul_completedDedekindZeta K hy0 hy1
    rw [dedekindZetaC_eq_dedekindZeta K hy_re, hDpow] at hrel
    have hcomp : completedDedekindZeta K y =
        ((D ^ (y / 2) : ℝ) : ℂ) * (y : ℂ).Gammaℝ ^ nrRealPlaces K *
          (y : ℂ).Gammaℂ ^ nrComplexPlaces K * NumberField.dedekindZeta K y := by
      rw [hrel]
      have hR : (y : ℂ).Gammaℝ ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ hΓR_ne
      have hC : (y : ℂ).Gammaℂ ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ hΓC_ne
      rw [inv_pow, inv_pow]
      field_simp [hDpow_ne, hR, hC]
    rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K hy0 hy1, hcomp,
      hGammaℝ_ofReal y (by linarith), hGammaℂ_ofReal y (by linarith)]
    push_cast
    ring
  set A : ℝ := 1 * D ^ (1 / 2 : ℝ) *
      (Real.pi ^ (-(1 : ℝ) / 2) * Real.Gamma (1 / 2)) ^ nrRealPlaces K *
      (2 * (2 * Real.pi) ^ (-(1 : ℝ)) * Real.Gamma 1) ^ nrComplexPlaces K
  have hA_pos : 0 < A := by
    have h1 : 0 < Real.pi ^ (-(1 : ℝ) / 2) * Real.Gamma (1 / 2) :=
      mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by norm_num))
    have h2 : 0 < 2 * (2 * Real.pi) ^ (-(1 : ℝ)) * Real.Gamma 1 :=
      mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) _))
        (Real.Gamma_pos_of_pos one_pos)
    exact mul_pos (mul_pos (mul_pos one_pos (Real.rpow_pos_of_pos hD_pos _)) (pow_pos h1 _))
      (pow_pos h2 _)
  have hcont_pre : ContinuousAt
      (fun y : ℝ ↦ ((y * D ^ (y / 2) * (Real.pi ^ (-y / 2) * Real.Gamma (y / 2)) ^ nrRealPlaces K *
        (2 * (2 * Real.pi) ^ (-y) * Real.Gamma y) ^ nrComplexPlaces K : ℝ) : ℂ)) 1 := by
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    have h1 : ContinuousAt (fun y : ℝ ↦ Real.Gamma (y / 2)) 1 := by
      have hG : ContinuousAt Real.Gamma ((1 : ℝ) / 2) :=
        Real.differentiableAt_Gamma (fun m ↦ by norm_num; linarith [Nat.cast_nonneg (α := ℝ) m])
          |>.continuousAt
      exact ContinuousAt.comp (g := Real.Gamma) (f := fun y : ℝ ↦ y / 2) hG
        (continuous_id.div_const (2 : ℝ)).continuousAt
    have h2 : ContinuousAt (fun y : ℝ ↦ Real.Gamma y) 1 :=
      (Real.differentiableAt_Gamma (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt
    have h3 : ContinuousAt (fun y : ℝ ↦ D ^ (y / 2)) 1 :=
      (Continuous.rpow continuous_const (continuous_id.div_const 2)
        fun _ ↦ Or.inl hD_pos.ne').continuousAt
    have h4 : ContinuousAt (fun y : ℝ ↦ Real.pi ^ (-y / 2)) 1 :=
      (Continuous.rpow continuous_const (continuous_neg.div_const 2)
        fun _ ↦ Or.inl Real.pi_pos.ne').continuousAt
    have h5 : ContinuousAt (fun y : ℝ ↦ (2 * Real.pi) ^ (-y)) 1 :=
      (Continuous.rpow continuous_const continuous_neg
        fun _ ↦ Or.inl (by positivity : (2 * Real.pi : ℝ) ≠ 0)).continuousAt
    exact (((continuousAt_id.mul h3).mul ((h4.mul h1).pow _)).mul
      (((continuousAt_const.mul h5).mul h2).pow _))
  have ht_rhs : Tendsto (fun y : ℝ ↦ dedekindXi K y) (𝓝[>] 1)
      (𝓝 (((A * NumberField.dedekindZeta_residue K : ℝ) : ℂ))) := by
    have hmul := (hcont_pre.tendsto.mono_left nhdsWithin_le_nhds).mul
      (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    rw [← Complex.ofReal_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hgt y hy).symm
  have ht_lhs : Tendsto (fun y : ℝ ↦ dedekindXi K y) (𝓝[>] 1) (𝓝 (dedekindXi K 1)) := by
    have hc : ContinuousAt (fun y : ℝ ↦ dedekindXi K y) 1 :=
      ((differentiable_dedekindXi K).continuous.comp Complex.continuous_ofReal).continuousAt
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    rwa [Complex.ofReal_one] at ht
  have hval : dedekindXi K 1 = ((A * NumberField.dedekindZeta_residue K : ℝ) : ℂ) :=
    tendsto_nhds_unique ht_lhs ht_rhs
  rw [hval, Complex.ofReal_re]
  exact mul_pos hA_pos (NumberField.dedekindZeta_residue_pos K)

/-- **Stage L1 for Dedekind `ζ_K`**: `dedekindXi K` has zeros of arbitrarily large norm for every
number field `K`. -/
theorem unbounded_zeros_dedekindXi :
    ∀ R : ℝ, ∃ ρ : ℂ, dedekindXi K ρ = 0 ∧ R < ‖ρ‖ := by
  have hsumΛ : LSeriesSummable (normCoeff K IdealArithmeticFunction.vonMangoldt) 2 :=
    (regroupByNorm K (hasSum_idealTerm_vonMangoldt (K := K) (s := 2) (by norm_num))).LSeriesSummable
  set B : ℝ := ∑' n : ℕ,
    ‖LSeries.term (normCoeff K IdealArithmeticFunction.vonMangoldt) 2 n‖
  set r₁ : ℕ := nrRealPlaces K
  set r₂ : ℕ := nrComplexPlaces K
  have hrpos : 0 < r₁ + r₂ := nrRealPlaces_add_nrComplexPlaces_pos K
  set c : ℝ := (r₁ : ℝ) / 2 + (r₂ : ℝ)
  have hc_pos : 0 < c := by
    have : (1 : ℝ) ≤ (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast hrpos
    simp only [c]
    linarith [Nat.cast_nonneg (α := ℝ) r₁, Nat.cast_nonneg (α := ℝ) r₂]
  set C : ℝ := -(Real.log |(discr K : ℝ)| / 2) + ((r₁ : ℝ) + (r₂ : ℝ)) +
    (r₁ : ℝ) * ((1 + Real.eulerMascheroniConstant + Real.log Real.pi) / 2) +
    (r₂ : ℝ) * (1 + Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) + B
  refine unbounded_zeros_of_unbounded_logDeriv
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (dedekindXi_zero_ne_zero K) ?_
  refine exists_unbounded_logDeriv_of_log_lower (C := C) hc_pos
    (fun N _ ↦ toMeromorphicNFOn_mul_completedDedekindZeta_ne_zero_of_one_le_re K
      (by norm_cast; omega))
    fun N hN ↦ ?_
  set s : ℂ := ((2 * N + 2 : ℕ) : ℂ)
  have hs_re : 1 < s.re := by simp only [s, natCast_re]; norm_cast; omega
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs_re; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at hs_re; linarith
  have hγ : (dedekindZetaData K).gammaFactor s ≠ 0 := by
    rw [dedekindZetaData_gammaFactor]
    exact mul_ne_zero (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (by linarith)))
      (pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos (by linarith)))
  have hζ : dedekindZetaC K s ≠ 0 := dedekindZetaC_ne_zero_of_one_le_re K hs_re.le hs1
  have hlog := logDeriv_dedekindXi_eq K hs0 hs1 hγ hζ
  have hgam := logDeriv_dedekindZetaData_gammaFactor_add_div K (s := s) (by linarith) hs0
  have hgam' : logDeriv (dedekindZetaData K).gammaFactor s =
      (r₁ : ℂ) * logDeriv Complex.Gammaℝ (s + 2) + (r₂ : ℂ) * logDeriv Complex.Gammaℂ (s + 1) -
        ((r₁ : ℂ) + (r₂ : ℂ)) / s := by
    linear_combination hgam
  have hζ_log : logDeriv (dedekindZetaC K) s =
      -LSeries (normCoeff K IdealArithmeticFunction.vonMangoldt) s := by
    have hev : dedekindZetaC K =ᶠ[𝓝 s] NumberField.dedekindZeta K := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_re] with z hz
      exact dedekindZetaC_eq_dedekindZeta K hz
    rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_apply,
      (regroupByNorm K (hasSum_idealTerm_vonMangoldt (K := K) hs_re)).LSeries_eq, neg_div, neg_neg]
  rw [hlog, hgam', hζ_log]
  have hB : ‖LSeries (normCoeff K IdealArithmeticFunction.vonMangoldt) s‖ ≤ B := by
    have hσ : (2 : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by norm_cast; omega
    simpa only [s, Complex.ofReal_natCast] using norm_LSeries_le_of_two_le hsumΛ hσ
  have hre_L : -B ≤ (-LSeries (normCoeff K IdealArithmeticFunction.vonMangoldt) s).re := by
    have habs : |(LSeries (normCoeff K IdealArithmeticFunction.vonMangoldt) s).re| ≤ B :=
      (Complex.abs_re_le_norm _).trans hB
    rw [neg_re]; linarith [(abs_le.mp habs).2]
  have hre_inv1 : 0 ≤ (s⁻¹).re := by
    rw [Complex.inv_re]; exact div_nonneg (by simp [s]; positivity) (Complex.normSq_nonneg _)
  have hre_inv2 : 0 ≤ ((s - 1)⁻¹).re := by
    rw [Complex.inv_re]; exact div_nonneg (by simp only [sub_re, one_re]; linarith)
      (Complex.normSq_nonneg _)
  have hre_div : (((r₁ : ℂ) + (r₂ : ℂ)) / s).re ≤ (r₁ : ℝ) + (r₂ : ℝ) := by
    have hcast : (((r₁ : ℂ) + (r₂ : ℂ)) / s) =
        ((((r₁ : ℝ) + (r₂ : ℝ)) / ((2 * N + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
      simp only [s]; push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    exact div_le_self (by positivity) (by norm_cast; omega)
  have hdigR := re_logDeriv_Gammaℝ_two_mul_add_four_ge hN
  have hdigC : Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi) ≤
      (logDeriv Complex.Gammaℂ (s + 1)).re := by
    simpa only [s, Complex.ofReal_one] using
      re_logDeriv_Gammaℂ_two_mul_add_two_add_ge (μ := 1) zero_le_one hN
  have hmulR : (r₁ : ℝ) * ((Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant -
      Real.log Real.pi) / 2) ≤ ((r₁ : ℂ) * logDeriv Complex.Gammaℝ (s + 2)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hdigR (Nat.cast_nonneg _)
  have hmulC : (r₂ : ℝ) * (Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant -
      Real.log (2 * Real.pi)) ≤ ((r₂ : ℂ) * logDeriv Complex.Gammaℂ (s + 1)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hdigC (Nat.cast_nonneg _)
  simp only [add_re, sub_re, div_ofNat_re, ofReal_re]
  simp only [c, C]
  linarith

/-- **Stage L3 for Dedekind `ζ_K` (complex derivative formula)**. -/
theorem liCoeff_dedekindXi_eq_re_iteratedDeriv {n : ℕ} (hn : 1 ≤ n) :
    liCoeff (dedekindXi K) n =
      (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (dedekindXi K s)) 1 /
        ((n - 1).factorial : ℂ)).re := by
  refine liCoeff_eq_re_iteratedDeriv_pow_mul_log_of_one_sub
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_dedekindXi_eq_zero K hρ))
    (dedekindXi_zero_ne_zero K) (Or.inl (re_dedekindXi_one_pos K))
    (by
      change (logDeriv (dedekindXi K) 1).re = -(logDeriv (dedekindXi K) 0).re
      have h := congrArg Complex.re (logDeriv_dedekindXi_zero_add_one K)
      simp only [add_re, zero_re] at h
      linarith)
    (analyticOrderNatAt_dedekindXi_one_sub K) hn

/-- **Stage L3 for Dedekind `ζ_K` (pure real-variable 1997 Li formula)**. -/
theorem liCoeff_dedekindXi_eq_iteratedDeriv_real {n : ℕ} (hn : 1 ≤ n) :
    liCoeff (dedekindXi K) n =
      iteratedDeriv n (fun x : ℝ ↦ x ^ (n - 1) * Real.log (dedekindXi K x).re) 1 /
        ((n - 1).factorial : ℝ) := by
  refine liCoeff_eq_iteratedDeriv_real_log_of_one_sub
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (fun _ hρ ↦ Ioo_subset_Icc_self (re_mem_Ioo_of_dedekindXi_eq_zero K hρ))
    (dedekindXi_zero_ne_zero K) (im_dedekindXi_ofReal K) (re_dedekindXi_one_pos K)
    (by
      change (logDeriv (dedekindXi K) 1).re = -(logDeriv (dedekindXi K) 0).re
      have h := congrArg Complex.re (logDeriv_dedekindXi_zero_add_one K)
      simp only [add_re, zero_re] at h
      linarith)
    (analyticOrderNatAt_dedekindXi_one_sub K) hn

/-- **Li's criterion for Dedekind `ζ_K` (multiplicity-weighted nonnegativity form)**. -/
theorem dedekindERH_iff_li_nonneg :
    DedekindERH K ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff (dedekindXi K) n := by
  rw [dedekindERH_iff_forall_re_eq_half_dedekindXi]
  have hstrip : ∀ ρ, dedekindXi K ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (re_mem_Ioo_of_dedekindXi_eq_zero K hρ)
  exact forall_re_eq_half_iff_liCoeff_nonneg
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (by norm_num) hstrip (dedekindXi_zero_ne_zero K)
    (pair_of_analyticOrderNatAt_one_sub (differentiable_dedekindXi K) hstrip
      (analyticOrderNatAt_dedekindXi_one_sub K))

/-- **Li's criterion for Dedekind `ζ_K` (multiplicity-weighted strict positivity form)**. -/
theorem dedekindERH_iff_li_pos :
    DedekindERH K ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff (dedekindXi K) n := by
  rw [dedekindERH_iff_forall_re_eq_half_dedekindXi]
  have hstrip : ∀ ρ, dedekindXi K ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (re_mem_Ioo_of_dedekindXi_eq_zero K hρ)
  exact forall_re_eq_half_iff_liCoeff_pos
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (by norm_num) hstrip (dedekindXi_zero_ne_zero K)
    (pair_of_analyticOrderNatAt_one_sub (differentiable_dedekindXi K) hstrip
      (analyticOrderNatAt_dedekindXi_one_sub K))
    (unbounded_zeros_dedekindXi K)

/-- **Distinct-zero Bombieri–Lagarias Li criterion for Dedekind `ζ_K`**. -/
theorem dedekindERH_iff_li_distinct_pos :
    DedekindERH K ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeffDistinct (dedekindXi K) n := by
  rw [dedekindERH_iff_forall_re_eq_half_dedekindXi]
  have hstrip : ∀ ρ, dedekindXi K ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (re_mem_Ioo_of_dedekindXi_eq_zero K hρ)
  exact forall_re_eq_half_iff_liCoeffDistinct_pos
    (orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K) (differentiable_dedekindXi K)
    (by norm_num) hstrip (dedekindXi_zero_ne_zero K)
    (pair_of_analyticOrderNatAt_one_sub (differentiable_dedekindXi K) hstrip
      (analyticOrderNatAt_dedekindXi_one_sub K))
    (unbounded_zeros_dedekindXi K)

/-- **Li's 1997 derivative criterion for Dedekind `ζ_K` (complex form)**. -/
theorem dedekindERH_iff_li_derivative_pos :
    DedekindERH K ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (dedekindXi K s)) 1 /
          ((n - 1).factorial : ℂ)).re := by
  rw [dedekindERH_iff_li_pos]
  exact forall₂_congr fun n hn ↦ by rw [liCoeff_dedekindXi_eq_re_iteratedDeriv K hn]

/-- **Li's 1997 derivative criterion for Dedekind `ζ_K` (pure real-variable form)**. -/
theorem dedekindERH_iff_li_derivative_real_pos :
    DedekindERH K ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < iteratedDeriv n (fun x : ℝ ↦ x ^ (n - 1) * Real.log (dedekindXi K x).re) 1 /
          ((n - 1).factorial : ℝ) := by
  rw [dedekindERH_iff_li_pos]
  exact forall₂_congr fun n hn ↦ by rw [liCoeff_dedekindXi_eq_iteratedDeriv_real K hn]

end DedekindLi

/-! ### Family 3: Primitive Dirichlet `L(s, χ)` (`DirichletGRH`) and Global `TauCeti.GRH` -/

/-- **Stage L1 for primitive Dirichlet `L(s, χ)`**: the entire completion `ξ_χ` has zeros of
arbitrarily large norm for every primitive `χ ≠ 1`. -/
theorem unbounded_zeros_dirichletXi (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1) :
    ∀ R : ℝ, ∃ ρ : ℂ, (dirichletData χ.character χ.isPrimitive).entireCompletion ρ = 0 ∧
      R < ‖ρ‖ := by
  have hχ1 : χ.character ≠ 1 := fun h ↦ hχ (χ.character_eq_one_iff.mp h)
  have hdiff := (dirichletData_hasMeromorphicContinuation χ.character
    χ.isPrimitive).differentiable_entireCompletion
  have hord := dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive
  set B : ℝ := -(logDeriv riemannZeta (2 : ℝ)).re
  set C : ℝ := -(Real.log (χ.level : ℝ) / 2) +
    (1 + Real.eulerMascheroniConstant + Real.log Real.pi) / 2 + B
  refine unbounded_zeros_of_unbounded_logDeriv hord hdiff
    (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ.character χ.isPrimitive (by simp)) ?_
  refine exists_unbounded_logDeriv_of_log_lower (c := 1 / 2) (C := C) (by norm_num)
    (fun N _ ↦ dirichletData_entireCompletion_ne_zero_of_one_le_re χ.character χ.isPrimitive
      (by norm_cast; omega))
    fun N hN ↦ ?_
  set s : ℂ := ((2 * N + 2 : ℕ) : ℂ)
  have hs_re : 2 ≤ s.re := by simp only [s, natCast_re]; norm_cast; omega
  have hLne : χ.character.LFunction s ≠ 0 :=
    χ.character.LFunction_ne_zero_of_one_le_re (.inl hχ1) (by linarith)
  rw [logDeriv_dirichletData_entireCompletion χ.character χ.isPrimitive hχ1 hLne]
  have hB : ‖logDeriv χ.character.LFunction s‖ ≤ B :=
    DirichletCharacter.norm_logDeriv_LFunction_le_of_le_re χ.character (σ := 2) (by norm_num) hs_re
  have hre_L : -B ≤ (logDeriv χ.character.LFunction s).re := by
    have habs : |(logDeriv χ.character.LFunction s).re| ≤ B :=
      (Complex.abs_re_le_norm _).trans hB
    linarith [(abs_le.mp habs).1]
  have hgam : (Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log Real.pi) / 2 ≤
      (logDeriv χ.character.gammaFactor s).re := by
    rcases χ.character.even_or_odd with he | ho
    · rw [he.logDeriv_gammaFactor]; exact re_logDeriv_Gammaℝ_two_mul_add_two_ge hN
    · rw [ho.logDeriv_gammaFactor]; exact re_logDeriv_Gammaℝ_two_mul_add_three_ge hN
  simp only [add_re, div_ofNat_re, ofReal_re, C]
  linarith

/-- **Stage L3 for primitive Dirichlet `L(s, χ)`**: Xian-Jin Li's 1997 derivative identity
(normalized `/ ξ_χ(1)`, valid for both real and complex primitive `χ ≠ 1`). -/
theorem liCoeff_dirichletXi_eq_re_iteratedDeriv (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    liCoeff (dirichletData χ.character χ.isPrimitive).entireCompletion n =
      (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) *
          Complex.log ((dirichletData χ.character χ.isPrimitive).entireCompletion s /
            (dirichletData χ.character χ.isPrimitive).entireCompletion 1)) 1 /
        ((n - 1).factorial : ℂ)).re := by
  have _ := hχ
  have hdiff := (dirichletData_hasMeromorphicContinuation χ.character
    χ.isPrimitive).differentiable_entireCompletion
  refine liCoeff_eq_re_iteratedDeriv_pow_mul_log_div_of_one_sub_conj
    (dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive) hdiff
    (fun _ hρ ↦ Ioo_subset_Icc_self
      (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hρ))
    (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ.character χ.isPrimitive (by simp))
    (dirichletData_entireCompletion_ne_zero_of_one_le_re χ.character χ.isPrimitive (by simp))
    (by
      have h := congrArg Complex.re (logDeriv_dirichletXi_zero χ.character χ.isPrimitive)
      simp only [neg_re, conj_re] at h
      linarith)
    (analyticOrderNatAt_dirichletXi_one_sub_conj χ) hn

/-- **Li's criterion for primitive Dirichlet `L(s, χ)` (multiplicity-weighted nonnegativity)**. -/
theorem dirichletGRH_iff_li_nonneg (χ : PrimitiveDirichletCharacter) :
    DirichletGRH χ.character ↔
      ∀ n : ℕ, 1 ≤ n →
        0 ≤ liCoeff (dirichletData χ.character χ.isPrimitive).entireCompletion n := by
  rw [dirichletGRH_iff_forall_re_eq_half_dirichletXi]
  have hdiff := (dirichletData_hasMeromorphicContinuation χ.character
    χ.isPrimitive).differentiable_entireCompletion
  have hstrip : ∀ ρ, (dirichletData χ.character χ.isPrimitive).entireCompletion ρ = 0 →
      ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self
      (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hρ)
  exact forall_re_eq_half_iff_liCoeff_nonneg
    (dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive) hdiff (by norm_num)
    hstrip (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ.character χ.isPrimitive (by simp))
    (pair_of_analyticOrderNatAt_one_sub_conj hdiff hstrip
      (analyticOrderNatAt_dirichletXi_one_sub_conj χ))

/-- **Li's criterion for primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, strict positivity)**. -/
theorem dirichletGRH_iff_li_pos (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1) :
    DirichletGRH χ.character ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < liCoeff (dirichletData χ.character χ.isPrimitive).entireCompletion n := by
  rw [dirichletGRH_iff_forall_re_eq_half_dirichletXi]
  have hdiff := (dirichletData_hasMeromorphicContinuation χ.character
    χ.isPrimitive).differentiable_entireCompletion
  have hstrip : ∀ ρ, (dirichletData χ.character χ.isPrimitive).entireCompletion ρ = 0 →
      ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self
      (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hρ)
  exact forall_re_eq_half_iff_liCoeff_pos
    (dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive) hdiff (by norm_num)
    hstrip (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ.character χ.isPrimitive (by simp))
    (pair_of_analyticOrderNatAt_one_sub_conj hdiff hstrip
      (analyticOrderNatAt_dirichletXi_one_sub_conj χ))
    (unbounded_zeros_dirichletXi χ hχ)

/-- **Distinct-zero Bombieri–Lagarias Li criterion for primitive Dirichlet `L(s, χ)` (`χ ≠ 1`)**.
-/
theorem dirichletGRH_iff_li_distinct_pos (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1) :
    DirichletGRH χ.character ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < liCoeffDistinct (dirichletData χ.character χ.isPrimitive).entireCompletion n := by
  rw [dirichletGRH_iff_forall_re_eq_half_dirichletXi]
  have hdiff := (dirichletData_hasMeromorphicContinuation χ.character
    χ.isPrimitive).differentiable_entireCompletion
  have hstrip : ∀ ρ, (dirichletData χ.character χ.isPrimitive).entireCompletion ρ = 0 →
      ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self
      (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ.character χ.isPrimitive hρ)
  exact forall_re_eq_half_iff_liCoeffDistinct_pos
    (dirichletData_entireCompletion_orderLE_one χ.character χ.isPrimitive) hdiff (by norm_num)
    hstrip (dirichletData_entireCompletion_ne_zero_of_re_nonpos χ.character χ.isPrimitive (by simp))
    (pair_of_analyticOrderNatAt_one_sub_conj hdiff hstrip
      (analyticOrderNatAt_dirichletXi_one_sub_conj χ))
    (unbounded_zeros_dirichletXi χ hχ)

/-- **Li's 1997 derivative criterion for primitive Dirichlet `L(s, χ)` (`χ ≠ 1`, real or complex)**.
-/
theorem dirichletGRH_iff_li_derivative_pos (χ : PrimitiveDirichletCharacter) (hχ : χ ≠ 1) :
    DirichletGRH χ.character ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) *
            Complex.log ((dirichletData χ.character χ.isPrimitive).entireCompletion s /
              (dirichletData χ.character χ.isPrimitive).entireCompletion 1)) 1 /
          ((n - 1).factorial : ℂ)).re := by
  rw [dirichletGRH_iff_li_pos χ hχ]
  exact forall₂_congr fun n hn ↦ by rw [liCoeff_dirichletXi_eq_re_iteratedDeriv χ hχ hn]

/-- **Global Li criterion for `TauCeti.GRH` (spectral strict positivity form)**: `GRH` across all
moduli and all Dirichlet characters holds iff Li positivity holds for `ζ` and for every primitive
`χ ≠ 1`. -/
theorem grh_iff_li_pos :
    TauCeti.GRH ↔
      (∀ n : ℕ, 1 ≤ n → 0 < liCoeff zetaEntireCompletion n) ∧
      (∀ χ : PrimitiveDirichletCharacter, χ ≠ 1 →
        ∀ n : ℕ, 1 ≤ n →
          0 < liCoeff (dirichletData χ.character χ.isPrimitive).entireCompletion n) := by
  rw [← riemannHypothesis_iff_li_pos]
  refine ⟨fun hGRH ↦ ⟨hGRH.riemannHypothesis, fun χ hχ ↦
    (dirichletGRH_iff_li_pos χ hχ).mp (hGRH.dirichletGRH χ.character)⟩, ?_⟩
  rintro ⟨hRH, hprim⟩
  rw [TauCeti.grh_iff_isPrimitive]
  intro N _ χ hχ
  by_cases h1 : χ = 1
  · subst h1
    exact (TauCeti.dirichletGRH_one_iff).mpr hRH
  · let ψ : PrimitiveDirichletCharacter := ⟨⟨N, NeZero.pos N⟩, χ, hχ⟩
    have hψ : ψ ≠ 1 := fun h ↦ h1 (ψ.character_eq_one_iff.mpr h)
    exact (dirichletGRH_iff_li_pos ψ hψ).mpr (hprim ψ hψ)

/-- **Global Li 1997 derivative criterion for `TauCeti.GRH`**. -/
theorem grh_iff_li_derivative_pos :
    TauCeti.GRH ↔
      (∀ n : ℕ, 1 ≤ n →
        0 < iteratedDeriv n (fun x : ℝ ↦ x ^ (n - 1) * Real.log (zetaEntireCompletion x).re) 1 /
          ((n - 1).factorial : ℝ)) ∧
      (∀ χ : PrimitiveDirichletCharacter, χ ≠ 1 →
        ∀ n : ℕ, 1 ≤ n →
          0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) *
              Complex.log ((dirichletData χ.character χ.isPrimitive).entireCompletion s /
                (dirichletData χ.character χ.isPrimitive).entireCompletion 1)) 1 /
            ((n - 1).factorial : ℂ)).re) := by
  rw [grh_iff_li_pos]
  refine and_congr
    (forall₂_congr fun n hn ↦ by rw [liCoeff_zetaEntireCompletion_eq_iteratedDeriv_real hn])
    (forall₂_congr fun χ hχ ↦
      forall₂_congr fun n hn ↦ by rw [liCoeff_dirichletXi_eq_re_iteratedDeriv χ hχ hn])

/-! ### Family 4: Ideal class & ramified primitive ray class `L(s, ψ)` (`HeckeGRH`) -/

section RayClassLi

variable {K : Type*} [Field K] [NumberField K]

/-- **Stage L1 for any ray completion `IsRayCompletion`**: whenever `0 < e + o + c₂`, `F` has
zeros of arbitrarily large norm. -/
theorem IsRayCompletion.unbounded_zeros {ψ : PrimitiveRayClassCharacter K} {e o c₂ : ℕ} {Q : ℝ}
    {F : ℂ → ℂ} (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) (hdeg : 0 < e + o + c₂) :
    ∀ R : ℝ, ∃ ρ : ℂ, F ρ = 0 ∧ R < ‖ρ‖ := by
  set w := ψ.character.toUnitaryIdealWeight
  have habs2 : idealAbscissaOfAbsConv K w.toIdealArithmeticFunction < (2 : ℂ).re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (f := w.toIdealArithmeticFunction) (C := 1)
      (fun I ↦ by simpa using w.norm_le_one I) (by norm_num)
  have hsum_id := IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs2
  have hsum2 : LSeriesSummable ψ.rieszCoeff 2 := by
    rw [PrimitiveRayClassCharacter.rieszCoeff_def]
    exact (regroupByNorm K hsum_id.hasSum).LSeriesSummable
  set B : ℝ := ∑' n : ℕ, ‖LSeries.term ψ.rieszCoeff 2 n‖
  set c : ℝ := (e : ℝ) / 2 + (o : ℝ) / 2 + (c₂ : ℝ)
  have hc_pos : 0 < c := by
    have : (1 : ℝ) ≤ (e : ℝ) + (o : ℝ) + (c₂ : ℝ) := by exact_mod_cast hdeg
    simp only [c]
    linarith [Nat.cast_nonneg (α := ℝ) e, Nat.cast_nonneg (α := ℝ) o, Nat.cast_nonneg (α := ℝ) c₂]
  set C : ℝ := -(Real.log Q / 2) +
    ((e : ℝ) + (o : ℝ)) * ((1 + Real.eulerMascheroniConstant + Real.log Real.pi) / 2) +
    (c₂ : ℝ) * (1 + Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) + B
  refine unbounded_zeros_of_unbounded_logDeriv h.orderLE h.differentiable
    (h.ne_zero_of_re_nonpos hψ (by simp)) ?_
  refine exists_unbounded_logDeriv_of_log_lower (C := C) hc_pos
    (fun N _ ↦ h.ne_zero_of_one_le_re hψ (by norm_cast; omega))
    fun N hN ↦ ?_
  set s : ℂ := ((2 * N + 2 : ℕ) : ℂ)
  have hs_re : 1 < s.re := by simp only [s, natCast_re]; norm_cast; omega
  have hLne : heckeLFunctionC ψ.character s ≠ 0 :=
    heckeLFunctionC_ne_zero_of_eqOn ψ h.eqOn_LSeries hs_re
  rw [h.logDeriv_eq (by linarith) hLne,
    logDeriv_heckeLFunctionC_eq_neg_LSeries_rieszCoeff ψ h.eqOn_LSeries hs_re]
  have hB : ‖LSeries ψ.rieszCoeff s‖ ≤ B := by
    have hσ : (2 : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by norm_cast; omega
    simpa only [s, Complex.ofReal_natCast] using norm_LSeries_le_of_two_le hsum2 hσ
  have hre_L : -B ≤ (-LSeries ψ.rieszCoeff s).re := by
    have habs : |(LSeries ψ.rieszCoeff s).re| ≤ B := (Complex.abs_re_le_norm _).trans hB
    rw [neg_re]; linarith [(abs_le.mp habs).2]
  have hdigE := re_logDeriv_Gammaℝ_two_mul_add_two_ge hN
  have hdigO := re_logDeriv_Gammaℝ_two_mul_add_three_ge hN
  have hdigC : Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi) ≤
      (logDeriv Complex.Gammaℂ s).re := by
    simpa only [s, Complex.ofReal_zero, add_zero] using
      re_logDeriv_Gammaℂ_two_mul_add_two_add_ge (μ := 0) le_rfl hN
  have hmulE : (e : ℝ) * ((Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant -
      Real.log Real.pi) / 2) ≤ ((e : ℂ) * logDeriv Complex.Gammaℝ s).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hdigE (Nat.cast_nonneg _)
  have hmulO : (o : ℝ) * ((Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant -
      Real.log Real.pi) / 2) ≤ ((o : ℂ) * logDeriv Complex.Gammaℝ (s + 1)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hdigO (Nat.cast_nonneg _)
  have hmulC : (c₂ : ℝ) * (Real.log ((N : ℝ) + 1) - 1 - Real.eulerMascheroniConstant -
      Real.log (2 * Real.pi)) ≤ ((c₂ : ℂ) * logDeriv Complex.Gammaℂ s).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hdigC (Nat.cast_nonneg _)
  simp only [add_re, div_ofNat_re, ofReal_re, c, C]
  linarith

/-- **Stage L3 for any ray completion `IsRayCompletion`**: Xian-Jin Li's 1997 derivative identity.
-/
theorem IsRayCompletion.liCoeff_eq_re_iteratedDeriv {ψ : PrimitiveRayClassCharacter K}
    {e o c₂ : ℕ} {Q : ℝ} {F : ℂ → ℂ} (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    liCoeff F n =
      (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (F s / F 1)) 1 /
        ((n - 1).factorial : ℂ)).re := by
  refine liCoeff_eq_re_iteratedDeriv_pow_mul_log_div_of_one_sub_conj h.orderLE h.differentiable
    (fun _ hρ ↦ Ioo_subset_Icc_self (h.re_mem_Ioo_of_eq_zero hψ hρ))
    (h.ne_zero_of_re_nonpos hψ (by simp)) (h.ne_zero_of_one_le_re hψ (by simp))
    (by
      have h01 := congrArg Complex.re (h.logDeriv_one_sub_conj 0)
      simp only [map_zero, sub_zero, neg_re, conj_re] at h01
      exact h01)
    h.analyticOrderNatAt_one_sub_conj hn

/-- **Li's criterion for `IsRayCompletion` (multiplicity-weighted nonnegativity)**. -/
theorem IsRayCompletion.heckeGRH_iff_li_nonneg {ψ : PrimitiveRayClassCharacter K} {e o c₂ : ℕ}
    {Q : ℝ} {F : ℂ → ℂ} (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) :
    HeckeGRH ψ.character ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff F n := by
  rw [h.heckeGRH_iff_forall_re_eq_half hψ]
  have hstrip : ∀ ρ, F ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (h.re_mem_Ioo_of_eq_zero hψ hρ)
  exact forall_re_eq_half_iff_liCoeff_nonneg h.orderLE h.differentiable (by norm_num) hstrip
    (h.ne_zero_of_re_nonpos hψ (by simp))
    (pair_of_analyticOrderNatAt_one_sub_conj h.differentiable hstrip
      h.analyticOrderNatAt_one_sub_conj)

/-- **Li's criterion for `IsRayCompletion` (multiplicity-weighted strict positivity)**. -/
theorem IsRayCompletion.heckeGRH_iff_li_pos {ψ : PrimitiveRayClassCharacter K} {e o c₂ : ℕ}
    {Q : ℝ} {F : ℂ → ℂ} (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) (hdeg : 0 < e + o + c₂) :
    HeckeGRH ψ.character ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff F n := by
  rw [h.heckeGRH_iff_forall_re_eq_half hψ]
  have hstrip : ∀ ρ, F ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (h.re_mem_Ioo_of_eq_zero hψ hρ)
  exact forall_re_eq_half_iff_liCoeff_pos h.orderLE h.differentiable (by norm_num) hstrip
    (h.ne_zero_of_re_nonpos hψ (by simp))
    (pair_of_analyticOrderNatAt_one_sub_conj h.differentiable hstrip
      h.analyticOrderNatAt_one_sub_conj)
    (h.unbounded_zeros hψ hdeg)

/-- **Distinct-zero Bombieri–Lagarias Li criterion for `IsRayCompletion`**. -/
theorem IsRayCompletion.heckeGRH_iff_li_distinct_pos {ψ : PrimitiveRayClassCharacter K}
    {e o c₂ : ℕ} {Q : ℝ} {F : ℂ → ℂ} (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1)
    (hdeg : 0 < e + o + c₂) :
    HeckeGRH ψ.character ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeffDistinct F n := by
  rw [h.heckeGRH_iff_forall_re_eq_half hψ]
  have hstrip : ∀ ρ, F ρ = 0 → ρ.re ∈ Icc 0 1 := fun _ hρ ↦
    Ioo_subset_Icc_self (h.re_mem_Ioo_of_eq_zero hψ hρ)
  exact forall_re_eq_half_iff_liCoeffDistinct_pos h.orderLE h.differentiable (by norm_num) hstrip
    (h.ne_zero_of_re_nonpos hψ (by simp))
    (pair_of_analyticOrderNatAt_one_sub_conj h.differentiable hstrip
      h.analyticOrderNatAt_one_sub_conj)
    (h.unbounded_zeros hψ hdeg)

/-- **Li's 1997 derivative criterion for `IsRayCompletion`**. -/
theorem IsRayCompletion.heckeGRH_iff_li_derivative_pos {ψ : PrimitiveRayClassCharacter K}
    {e o c₂ : ℕ} {Q : ℝ} {F : ℂ → ℂ} (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1)
    (hdeg : 0 < e + o + c₂) :
    HeckeGRH ψ.character ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (F s / F 1)) 1 /
          ((n - 1).factorial : ℂ)).re := by
  rw [h.heckeGRH_iff_li_pos hψ hdeg]
  exact forall₂_congr fun n hn ↦ by rw [h.liCoeff_eq_re_iteratedDeriv hψ hn]

/-- **Unconditional Li criterion for ideal class characters `χ ≠ 1`** (explicit completion
`heckeClassXi χ`). -/
theorem heckeClassGRH_iff_li_pos {χ : RayClassCharacter (Modulus.one K)} (hχ : χ ≠ 1) :
    HeckeGRH χ ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff (heckeClassXi χ) n := by
  have hdeg : 0 < nrRealPlaces K + 0 + nrComplexPlaces K := by
    simpa only [add_zero] using nrRealPlaces_add_nrComplexPlaces_pos K
  exact (isRayCompletion_heckeClassXi hχ).heckeGRH_iff_li_pos (heckeClassPrimitive_ne_one hχ) hdeg

/-- **Unconditional Li 1997 derivative criterion for ideal class characters `χ ≠ 1`**. -/
theorem heckeClassGRH_iff_li_derivative_pos {χ : RayClassCharacter (Modulus.one K)} (hχ : χ ≠ 1) :
    HeckeGRH χ ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) *
            Complex.log (heckeClassXi χ s / heckeClassXi χ 1)) 1 /
          ((n - 1).factorial : ℂ)).re := by
  have hdeg : 0 < nrRealPlaces K + 0 + nrComplexPlaces K := by
    simpa only [add_zero] using nrRealPlaces_add_nrComplexPlaces_pos K
  exact (isRayCompletion_heckeClassXi hχ).heckeGRH_iff_li_derivative_pos
    (heckeClassPrimitive_ne_one hχ) hdeg

/-- **Unconditional Li criterion (spectral + derivative forms) for every nontrivial primitive ray
class character `ψ ≠ 1`** (ramified or unramified) of any number field `K`. -/
theorem exists_rayCompletion_heckeGRH_iff_li {ψ : PrimitiveRayClassCharacter K} (hψ : ψ ≠ 1) :
    ∃ F : ℂ → ℂ,
      IsRayCompletion ψ (nrRealPlaces K - ψ.conductor.infinitePart.card)
        ψ.conductor.infinitePart.card (nrComplexPlaces K)
        (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) F ∧
      (HeckeGRH ψ.character ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff F n) ∧
      (HeckeGRH ψ.character ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeffDistinct F n) ∧
      (HeckeGRH ψ.character ↔
        ∀ n : ℕ, 1 ≤ n →
          0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (F s / F 1)) 1 /
            ((n - 1).factorial : ℂ)).re) := by
  obtain ⟨F, hF⟩ := exists_isRayCompletion hψ
  have hle : ψ.conductor.infinitePart.card ≤ nrRealPlaces K := by
    classical
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_congr (Equiv.refl _))
  have hdeg : 0 < (nrRealPlaces K - ψ.conductor.infinitePart.card) +
      ψ.conductor.infinitePart.card + nrComplexPlaces K := by
    rw [Nat.sub_add_cancel hle]
    exact nrRealPlaces_add_nrComplexPlaces_pos K
  exact ⟨F, hF, hF.heckeGRH_iff_li_pos hψ hdeg, hF.heckeGRH_iff_li_distinct_pos hψ hdeg,
    hF.heckeGRH_iff_li_derivative_pos hψ hdeg⟩

end RayClassLi

/-! ### Family 5: Automorphic cusp completions (`IsCuspCompletion`) -/

namespace IsCuspCompletion

variable {μ Q : ℝ} {a : ℕ → ℂ} {F : ℂ → ℂ}

/-- **Stage L1 for automorphic cusp completions**: `F` has zeros of arbitrarily large norm. -/
theorem unbounded_zeros (h : IsCuspCompletion μ Q a F) :
    ∀ R : ℝ, ∃ ρ : ℂ, F ρ = 0 ∧ R < ‖ρ‖ := by
  have hsum2 : LSeriesSummable a 2 := h.summable 2 (by norm_num)
  set B : ℝ := ∑' n : ℕ, ‖LSeries.term a 2 n‖
  set C : ℝ := -(Real.log Q / 2) + 1 + Real.eulerMascheroniConstant + Real.log (2 * Real.pi) + B
  refine unbounded_zeros_of_unbounded_logDeriv h.orderLE h.differentiable h.ne_zero_zero ?_
  refine exists_unbounded_logDeriv_of_log_lower (c := 1) (C := C) one_pos
    (fun N _ ↦ h.ne_zero_of_one_lt_re _ (by norm_cast; omega))
    fun N hN ↦ ?_
  set s : ℂ := ((2 * N + 2 : ℕ) : ℂ)
  have hs_re : 1 < s.re := by simp only [s, natCast_re]; norm_cast; omega
  rw [h.logDeriv_eq s hs_re]
  have hB : ‖LSeries a s‖ ≤ B := by
    have hσ : (2 : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by norm_cast; omega
    simpa only [s, Complex.ofReal_natCast] using norm_LSeries_le_of_two_le hsum2 hσ
  have hre_a : (LSeries a s).re ≤ B := by
    have habs : |(LSeries a s).re| ≤ B := (Complex.abs_re_le_norm _).trans hB
    exact (abs_le.mp habs).2
  have hdig := re_logDeriv_Gammaℂ_two_mul_add_two_add_ge h.mu_pos.le hN
  simp only [add_re, sub_re, div_ofNat_re, ofReal_re, one_mul, C]
  linarith

/-- **Stage L3 for automorphic cusp completions**: Xian-Jin Li's 1997 derivative identity. -/
theorem liCoeff_eq_re_iteratedDeriv (h : IsCuspCompletion μ Q a F) {n : ℕ} (hn : 1 ≤ n) :
    liCoeff F n =
      (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (F s / F 1)) 1 /
        ((n - 1).factorial : ℂ)).re := by
  refine liCoeff_eq_re_iteratedDeriv_pow_mul_log_div_of_one_sub h.orderLE h.differentiable
    (fun _ hρ ↦ h.re_mem_Icc_of_eq_zero hρ) h.ne_zero_zero h.ne_zero_one
    (by
      have h01 := congrArg Complex.re h.logDeriv_zero
      simp only [neg_re] at h01
      linarith)
    h.analyticOrderNatAt_one_sub hn

/-- **Li's criterion for `IsCuspCompletion` (multiplicity-weighted nonnegativity)**. -/
theorem grh_iff_li_nonneg (h : IsCuspCompletion μ Q a F) :
    (∀ ρ : ℂ, F ρ = 0 → ρ.re = 1 / 2) ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff F n :=
  forall_re_eq_half_iff_liCoeff_nonneg h.orderLE h.differentiable (by norm_num)
    (fun _ hρ ↦ h.re_mem_Icc_of_eq_zero hρ) h.ne_zero_zero
    (pair_of_analyticOrderNatAt_one_sub h.differentiable
      (fun _ hρ ↦ h.re_mem_Icc_of_eq_zero hρ) h.analyticOrderNatAt_one_sub)

/-- **Li's criterion for `IsCuspCompletion` (multiplicity-weighted strict positivity)**. -/
theorem grh_iff_li_pos (h : IsCuspCompletion μ Q a F) :
    (∀ ρ : ℂ, F ρ = 0 → ρ.re = 1 / 2) ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeff F n :=
  forall_re_eq_half_iff_liCoeff_pos h.orderLE h.differentiable (by norm_num)
    (fun _ hρ ↦ h.re_mem_Icc_of_eq_zero hρ) h.ne_zero_zero
    (pair_of_analyticOrderNatAt_one_sub h.differentiable
      (fun _ hρ ↦ h.re_mem_Icc_of_eq_zero hρ) h.analyticOrderNatAt_one_sub)
    h.unbounded_zeros

/-- **Distinct-zero Bombieri–Lagarias Li criterion for `IsCuspCompletion`**. -/
theorem grh_iff_li_distinct_pos (h : IsCuspCompletion μ Q a F) :
    (∀ ρ : ℂ, F ρ = 0 → ρ.re = 1 / 2) ↔ ∀ n : ℕ, 1 ≤ n → 0 < liCoeffDistinct F n :=
  forall_re_eq_half_iff_liCoeffDistinct_pos h.orderLE h.differentiable (by norm_num)
    (fun _ hρ ↦ h.re_mem_Icc_of_eq_zero hρ) h.ne_zero_zero
    (pair_of_analyticOrderNatAt_one_sub h.differentiable
      (fun _ hρ ↦ h.re_mem_Icc_of_eq_zero hρ) h.analyticOrderNatAt_one_sub)
    h.unbounded_zeros

/-- **Li's 1997 derivative criterion for `IsCuspCompletion`**. -/
theorem grh_iff_li_derivative_pos (h : IsCuspCompletion μ Q a F) :
    (∀ ρ : ℂ, F ρ = 0 → ρ.re = 1 / 2) ↔
      ∀ n : ℕ, 1 ≤ n →
        0 < (iteratedDeriv n (fun s : ℂ ↦ s ^ (n - 1) * Complex.log (F s / F 1)) 1 /
          ((n - 1).factorial : ℂ)).re := by
  rw [h.grh_iff_li_pos]
  exact forall₂_congr fun n hn ↦ by rw [h.liCoeff_eq_re_iteratedDeriv hn]

end IsCuspCompletion

end TauTrack.S75
