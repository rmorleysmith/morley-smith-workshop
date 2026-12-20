module

public import TauTrack.BSDLadder.Rank389Mellin

/-!
# The second-derivative series under a polynomial bound `|cₙ| ≤ C n²`

`Rank389Mellin.lean` proves `Λ″(1) = 2 Σ cₙ K(n x)` and the analytic rank two criterion for a
newform of level 389 whose real coefficients satisfy `|cₙ| ≤ n²` (a consequence of the Hasse
bound, or of modularity). For the theta newform of `Newform389.lean` the coefficients are lattice
point counts, for which a crude bound `|cₙ| ≤ C n²` with an explicit `C` is elementary. The
argument is the same: the bound only enters through `|cₙ| K(n x) ≤ C (2/x³) e^{−n x}`.

* `abs_c_mul_K_le_C`, `summable_c_mul_K_C`: the terms are dominated by a geometric series.
* `integral_log_sq_smul_psi_C`, `deriv_deriv_Λ_eq_series_C`: **`Λ″(1) = 2 Σ cₙ K(n x)`**.
* `analyticOrderAt_eq_two_of_series_C`, `analyticRank_eq_two_of_series_C`: **analytic rank
  exactly two when `Σ cₙ K(n x) ≠ 0`**, under `|cₙ| ≤ C n²`.

Lane D of the 8 Dec 2026 push (round 3).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real MeasureTheory Set Filter Topology Asymptotics
open TauCeti HeckeRing.GL2 CongruenceSubgroup
open scoped ModularForm

noncomputable section

namespace TauTrack.BSDLadder.Rank389

variable {f : Newform 389 2} {c : ℕ → ℝ} {C : ℝ}

theorem c_zero_of_bound_C (hb : ∀ m, |c m| ≤ C * (m : ℝ) ^ 2) : c 0 = 0 := by
  have h := hb 0
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at h
  exact abs_nonpos_iff.1 h

theorem integrableOn_term_C (hb : ∀ m, |c m| ≤ C * (m : ℝ) ^ 2) (m : ℕ) :
    IntegrableOn (term c m) (Ioi 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : term c 0 = 0 := by
      funext t
      simp [term, c_zero_of_bound_C hb]
    rw [h0]
    exact integrableOn_zero
  · exact (integrableOn_K (mul_pos (Nat.cast_pos.2 hm) x389_pos)).const_mul (c m)

/-- **`|cₘ| K(m x) ≤ C (2/x³) e^{−m x}`**, from `|cₘ| ≤ C m²` and `K(y) ≤ 2e^{−y}/y³`. -/
theorem abs_c_mul_K_le_C (hC : 0 ≤ C) (hb : ∀ m, |c m| ≤ C * (m : ℝ) ^ 2) (m : ℕ) :
    |c m| * K (m * x389) ≤ C * (2 / x389 ^ 3) * Real.exp (-x389) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [c_zero_of_bound_C hb, abs_zero, zero_mul, pow_zero, mul_one]
    exact mul_nonneg hC (div_nonneg (by norm_num) (pow_nonneg x389_pos.le 3))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy : 0 < (m : ℝ) * x389 := mul_pos (by linarith) x389_pos
  have hx := x389_pos
  have he : Real.exp (-x389) ^ m = Real.exp (-(m * x389)) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [he]
  calc |c m| * K (m * x389) ≤ C * (m : ℝ) ^ 2 * (2 * Real.exp (-(m * x389)) / (m * x389) ^ 3) :=
        mul_le_mul (hb m) (K_le_crude hy) (K_nonneg _) (by positivity)
    _ = C * (2 / x389 ^ 3) * Real.exp (-(m * x389)) / m := by
        field_simp
    _ ≤ C * (2 / x389 ^ 3) * Real.exp (-(m * x389)) := div_le_self (by positivity) hm1

theorem summable_geom_bound_C :
    Summable fun m : ℕ ↦ C * (2 / x389 ^ 3) * Real.exp (-x389) ^ m :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    ((Real.exp_lt_exp.2 (neg_neg_of_pos x389_pos)).trans_eq Real.exp_zero)).mul_left _

/-- The terms `cₘ K(m x)` are absolutely summable. -/
theorem summable_c_mul_K_C (hC : 0 ≤ C) (hb : ∀ m, |c m| ≤ C * (m : ℝ) ^ 2) :
    Summable fun m : ℕ ↦ c m * K (m * x389) :=
  summable_geom_bound_C.of_norm_bounded fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K_nonneg _)]
    exact abs_c_mul_K_le_C hC hb m

/-- **Term-by-term integration**: `∫₁^∞ log² t · ψ(t) dt = Σ cₘ K(m x)`. -/
theorem integral_log_sq_smul_psi_C (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    (hC : 0 ≤ C) (hb : ∀ m, |c m| ≤ C * (m : ℝ) ^ 2) :
    ∫ t in Ioi (1 : ℝ), log t • (log t • psi f t) =
      ((∑' m : ℕ, c m * K (m * x389) : ℝ) : ℂ) := by
  have hF : ∀ m : ℕ, Integrable (fun t ↦ ((term c m t : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    fun m ↦ (integrableOn_term_C hb m).ofReal
  have hsum : Summable fun m : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖((term c m t : ℝ) : ℂ)‖ := by
    simp only [integral_norm_term]
    exact Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (K_nonneg _))
      (abs_c_mul_K_le_C hC hb) summable_geom_bound_C
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ log_sq_smul_psi_eq_tsum hc (zero_lt_one.trans ht)),
    ← integral_tsum_of_summable_integral_norm hF hsum, Complex.ofReal_tsum]
  congr 1
  funext m
  rw [integral_complex_ofReal, integral_term]

/-- **`Λ″(1) = 2 Σ cₘ K(m x)`** under `|cₘ| ≤ C m²`. -/
theorem deriv_deriv_Λ_eq_series_C (hχ : f.χ = 1) (hε : f.frickeSign hχ = -1)
    (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    (hC : 0 ≤ C) (hb : ∀ m, |c m| ≤ C * (m : ℝ) ^ 2) :
    deriv (deriv (CuspForm.frickeCompletedL f.toCuspForm N389)) 1 =
      2 * ((∑' m : ℕ, c m * K (m * x389) : ℝ) : ℂ) := by
  rw [deriv_deriv_Λ_eq_integral f hχ hε, integral_log_sq_smul_psi_C hc hC hb]

/-- **Order exactly two at the centre** under `|cₘ| ≤ C m²`, when `Σ cₘ K(m x) ≠ 0`. -/
theorem analyticOrderAt_eq_two_of_series_C (hχ : f.χ = 1)
    (ha2 : (qExpansion 1 f.toCuspForm).coeff 2 = -2)
    (ha : (qExpansion 1 f.toCuspForm).coeff 389 = 1)
    (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    (hC : 0 ≤ C) (hb : ∀ m, |c m| ≤ C * (m : ℝ) ^ 2) (hS : ∑' m : ℕ, c m * K (m * x389) ≠ 0) :
    analyticOrderAt (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm) 1 = 2 := by
  have hε := frickeSign_eq_neg_one hχ ha
  rw [← CuspForm.analyticOrderAt_frickeCompletedL_eq_L _ N389 _ (by norm_num)]
  refine analyticOrderAt_eq_two_of_deriv_deriv_ne_zero
    ((CuspForm.differentiable_frickeCompletedL _ _).analyticAt 1) ?_ ?_
  · rw [CuspForm.analyticOrderAt_frickeCompletedL_eq_L _ N389 (by norm_num : (0 : ℤ) < 2)
      (by norm_num)]
    exact two_le_analyticOrderAt_L hχ ha2 ha
  · rw [deriv_deriv_Λ_eq_series_C hχ hε hc hC hb]
    exact mul_ne_zero two_ne_zero (by exact_mod_cast hS)

/-- **Analytic rank exactly two** under `|cₘ| ≤ C m²`, when `Σ cₘ K(m x) ≠ 0`. -/
theorem analyticRank_eq_two_of_series_C (hχ : f.χ = 1)
    (ha2 : (qExpansion 1 f.toCuspForm).coeff 2 = -2)
    (ha : (qExpansion 1 f.toCuspForm).coeff 389 = 1)
    (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    (hC : 0 ≤ C) (hb : ∀ m, |c m| ≤ C * (m : ℝ) ^ 2) (hS : ∑' m : ℕ, c m * K (m * x389) ≠ 0) :
    f.analyticRank (by norm_num : (0 : ℤ) < 2) = 2 := by
  rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num, analyticOrderNatAt,
    analyticOrderAt_eq_two_of_series_C hχ ha2 ha hc hC hb hS]
  rfl

end TauTrack.BSDLadder.Rank389
