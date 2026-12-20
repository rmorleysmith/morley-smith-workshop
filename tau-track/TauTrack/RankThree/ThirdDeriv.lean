/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankThree.K3
public import TauTrack.RankTwoTwist.SecondDeriv

/-!
# `L‴(F, 1) = 2x Σ aₘ K₃(m x)` for a weight-2 cusp form of root number `−1`

Let `Γ` be an arithmetic subgroup with `1` a strict period at `∞`, `F ∈ S₂(Γ)` with real
coefficients `aₘ`, and `N ≥ 1` with

  `F(−1/(Nz)) = N z² F(z)`  (`hfr`),

i.e. `F ∣₂ W_N = F` for the normalised Fricke involution, so that the root number of `L(F, s)` is
`−1`. With `ψ(t) = F(it/√N)`, `ψ(1/t) = −t² ψ(t)` (`DerivSeries.psi_inv`), and
`Λ_N(s) = ∫₀^∞ t^{s−1} ψ(t) dt` (TauCeti's `frickeCompletedL F N`), this file proves, one
derivative beyond `RankTwoTwist/SecondDeriv.lean`:

* `frickeCompletedL_two_sub`: **the functional equation `Λ_N(2 − s) = −Λ_N(s)`** (Hecke), by the
  Mellin changes of variables `t ↦ 1/t` and `t^{−2}`; in particular `Λ_N(1) = 0`.
* `deriv_deriv_frickeCompletedL_one`: **`Λ_N″(1) = 0`** (folding `(0, 1]` onto `[1, ∞)`: `log²` is
  even under `t ↦ 1/t`, `ψ` odd).
* `deriv_deriv_deriv_frickeCompletedL_eq_series`: if `|aₘ| ≤ C m²`,
  **`Λ_N‴(1) = 2 Σ aₘ K₃(m x)`**, `x = 2π/√N`, `K₃(y) = ∫₁^∞ log³ t · e^{−yt} dt`.
* `L_one_eq_zero`, `deriv_deriv_L_eq_zero`: **`L(F, 1) = 0`**, and **`L″(F, 1) = 0` as soon as
  `L′(F, 1) = 0`**.
* `deriv_deriv_deriv_L_eq_series`, `analyticOrderAt_L_eq_three`: if `L′(F, 1) = 0`, then
  **`L‴(F, 1) = 2x Σ aₘ K₃(m x)`**, and **`L(F, s)` vanishes to order exactly three at `s = 1`**
  when the series is not zero.

The third-derivative series is that of J. Buhler, B. Gross and D. Zagier, *On the conjecture of
Birch and Swinnerton-Dyer for an elliptic curve of rank 3*, Math. Comp. 44 (1985), 473–481, and of
J. Cremona, *Algorithms for modular elliptic curves*, §2.13: there `L‴(F, 1) = 6 Σ (aₘ/m) G₃(m x)`
with `G₃(y) = ½ ∫₁^∞ e^{−yt} log² t dt/t`, and `y K₃(y) = 6 G₃(y)` by one integration by parts.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real MeasureTheory Set Filter Topology Asymptotics
open TauCeti

noncomputable section

namespace TauTrack.RankThree

open TauTrack.TwistFamily.DerivSeries (psi xN lvl sqrtN_pos xN_pos frickeCompletedL_eq_mellin
  psi_inv continuousOn_psi image_inv_Ioi_one hasDerivWithinAt_inv_Ioi_one injOn_inv_Ioi_one
  hasSum_psi c_zero_of_bound frickeCompletedL_one)
open TauTrack.RankTwoTwist.SecondDeriv (log_isBigO_atTop log_isBigO_nhdsGT log_smul_isBigO
  continuousOn_log_smul_psi log_smul_psi_isBigO_atTop log_smul_psi_isBigO_nhdsGT
  deriv_mellin_psi_eventuallyEq deriv_deriv_frickeCompletedL_eq_mellin
  integrableOn_log_sq_smul_psi)
open TauTrack.BSDLadder.Rank389 (levelFactor levelFactor_one differentiable_levelFactor
  L_eq_mul_levelFactor L_eventuallyEq_mul_levelFactor hasDerivAt_L_one_of_eq_zero
  deriv_deriv_L_one_of_eq_zero)

/-! ### The functional equation -/

section Setup

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {F : CuspForm Γ 2} {N : ℕ} [NeZero N]

/-- **Hecke's functional equation with sign `−1`**: `Λ_N(2 − s) = −Λ_N(s)` for every `s`. -/
theorem frickeCompletedL_two_sub
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) (s : ℂ) :
    CuspForm.frickeCompletedL F (lvl N) (2 - s) = -CuspForm.frickeCompletedL F (lvl N) s := by
  rw [frickeCompletedL_eq_mellin]
  have hcongr : mellin (psi F N) (2 - s) =
      mellin (fun t ↦ (-1 : ℂ) • ((t : ℂ) ^ (-(2 : ℂ)) • psi F N t⁻¹)) (2 - s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have h := psi_inv hfr (inv_pos.2 ht0)
    rw [inv_inv] at h
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hp : (t : ℂ) ^ (-(2 : ℂ)) = ((t : ℂ) ^ 2)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_two]
    simp only
    rw [h, hp]
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [hcongr, mellin_const_smul, mellin_cpow_smul, show 2 - s + -(2 : ℂ) = -s by ring,
    mellin_comp_inv, neg_neg, neg_one_smul]

/-- `Λ_N(1) = 0`, the fixed point of `s ↦ 2 − s`. -/
theorem frickeCompletedL_one'
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    CuspForm.frickeCompletedL F (lvl N) 1 = 0 := by
  have h := frickeCompletedL_two_sub hfr 1
  rw [show (2 : ℂ) - 1 = 1 by norm_num] at h
  exact CharZero.eq_neg_self_iff.1 h

/-! ### Growth of `log² t · ψ(t)` and Mellin differentiation -/

variable (F N)

theorem continuousOn_log_sq_smul_psi :
    ContinuousOn (fun t ↦ log t • (log t • psi F N t)) (Ioi 0) :=
  (continuousOn_log.mono fun t ht ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ht.out.ne').smul (continuousOn_log_smul_psi F N)

variable [Γ.IsArithmetic]

theorem log_sq_smul_psi_isBigO_atTop :
    (fun t ↦ log t • (log t • psi F N t)) =O[atTop] (· ^ (-(2 : ℝ))) := by
  have h := log_smul_isBigO (eventually_gt_atTop 0) log_isBigO_atTop
    (log_smul_psi_isBigO_atTop F N)
  rwa [show (1 : ℝ) + -3 = -2 by norm_num] at h

theorem log_sq_smul_psi_isBigO_nhdsGT :
    (fun t ↦ log t • (log t • psi F N t)) =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  have h := log_smul_isBigO self_mem_nhdsWithin log_isBigO_nhdsGT
    (log_smul_psi_isBigO_nhdsGT F N)
  rwa [show (-1 : ℝ) + -(-1) = -0 by norm_num] at h

/-- **Mellin differentiation of `log t · ψ(t)`** on the strip `−1 < Re s < 3`. -/
theorem hasDerivAt_mellin_log_smul_psi' {s : ℂ} (h1 : -1 < s.re) (h2 : s.re < 3) :
    HasDerivAt (mellin (fun t ↦ log t • psi F N t))
      (mellin (fun t ↦ log t • (log t • psi F N t)) s) s :=
  (mellin_hasDerivAt_of_isBigO_rpow (a := 3) (b := -1)
    ((continuousOn_log_smul_psi F N).locallyIntegrableOn measurableSet_Ioi)
    (log_smul_psi_isBigO_atTop F N) h2 (log_smul_psi_isBigO_nhdsGT F N) h1).2

/-- **Mellin differentiation, three times**, at `s = 1`. -/
theorem hasDerivAt_mellin_log_sq_smul_psi :
    MellinConvergent (fun t ↦ log t • (log t • (log t • psi F N t))) 1 ∧
      HasDerivAt (mellin (fun t ↦ log t • (log t • psi F N t)))
        (mellin (fun t ↦ log t • (log t • (log t • psi F N t))) 1) 1 :=
  mellin_hasDerivAt_of_isBigO_rpow (a := 2) (b := 0)
    ((continuousOn_log_sq_smul_psi F N).locallyIntegrableOn measurableSet_Ioi)
    (log_sq_smul_psi_isBigO_atTop F N) (by norm_num) (log_sq_smul_psi_isBigO_nhdsGT F N)
    (by norm_num)

theorem deriv_deriv_mellin_psi_eventuallyEq :
    deriv (deriv (mellin (psi F N))) =ᶠ[𝓝 1] mellin (fun t ↦ log t • (log t • psi F N t)) := by
  have hU : {s : ℂ | -1 < s.re} ∩ {s : ℂ | s.re < 3} ∈ 𝓝 (1 : ℂ) := by
    refine IsOpen.mem_nhds ?_ ⟨by norm_num, by norm_num⟩
    exact (isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (-1 : ℝ))
      Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re (continuous_const : Continuous fun _ : ℂ ↦ (3 : ℝ)))
  refine (deriv_mellin_psi_eventuallyEq F N).deriv.trans ?_
  filter_upwards [hU] with s hs
  exact (hasDerivAt_mellin_log_smul_psi' F N hs.1 hs.2).deriv

/-- **`Λ_N‴(1) = ∫₀^∞ log³ t · ψ(t) dt`** (as a Mellin transform at `s = 1`). -/
theorem deriv_deriv_deriv_frickeCompletedL_eq_mellin :
    deriv (deriv (deriv (CuspForm.frickeCompletedL F (lvl N)))) 1 =
      mellin (fun t ↦ log t • (log t • (log t • psi F N t))) 1 := by
  rw [frickeCompletedL_eq_mellin, (deriv_deriv_mellin_psi_eventuallyEq F N).deriv_eq,
    (hasDerivAt_mellin_log_sq_smul_psi F N).2.deriv]

theorem integrableOn_log_cube_smul_psi :
    IntegrableOn (fun t : ℝ ↦ log t • (log t • (log t • psi F N t))) (Ioi 0) := by
  refine (hasDerivAt_mellin_log_sq_smul_psi F N).1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

variable {F N}

/-! ### Folding `(0, 1]` onto `[1, ∞)` -/

omit [Γ.IsArithmetic] in
/-- Folding: `∫₀¹ log² t · ψ(t) dt = −∫₁^∞ log² t · ψ(t) dt`. -/
theorem integral_Ioc_log_sq_smul_psi
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    ∫ t in Ioc (0 : ℝ) 1, log t • (log t • psi F N t) =
      -∫ t in Ioi (1 : ℝ), log t • (log t • psi F N t) := by
  rw [integral_Ioc_eq_integral_Ioo, ← image_inv_Ioi_one,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hasDerivWithinAt_inv_Ioi_one
      injOn_inv_Ioi_one, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  rw [psi_inv hfr hu0, Real.log_inv, abs_neg, abs_of_pos (by positivity)]
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-- **`Λ_N″(1) = 0`**: the root number is `−1`. -/
theorem deriv_deriv_frickeCompletedL_one
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    deriv (deriv (CuspForm.frickeCompletedL F (lvl N))) 1 = 0 := by
  have hint := integrableOn_log_sq_smul_psi F N
  rw [deriv_deriv_frickeCompletedL_eq_mellin, mellin]
  have h1 : ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1)) • (log t • (log t • psi F N t)) =
      ∫ t in Ioi (0 : ℝ), log t • (log t • psi F N t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  rw [h1, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_log_sq_smul_psi hfr, neg_add_cancel]

omit [Γ.IsArithmetic] in
/-- Folding: `∫₀¹ log³ t · ψ(t) dt = ∫₁^∞ log³ t · ψ(t) dt`. -/
theorem integral_Ioc_log_cube_smul_psi
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    ∫ t in Ioc (0 : ℝ) 1, log t • (log t • (log t • psi F N t)) =
      ∫ t in Ioi (1 : ℝ), log t • (log t • (log t • psi F N t)) := by
  rw [integral_Ioc_eq_integral_Ioo, ← image_inv_Ioi_one,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hasDerivWithinAt_inv_Ioi_one
      injOn_inv_Ioi_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  rw [psi_inv hfr hu0, Real.log_inv, abs_neg, abs_of_pos (by positivity)]
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-- **`Λ_N‴(1) = 2 ∫₁^∞ log³ t · ψ(t) dt`.** -/
theorem deriv_deriv_deriv_frickeCompletedL_eq_integral
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    deriv (deriv (deriv (CuspForm.frickeCompletedL F (lvl N)))) 1 =
      2 * ∫ t in Ioi (1 : ℝ), log t • (log t • (log t • psi F N t)) := by
  have hint := integrableOn_log_cube_smul_psi F N
  rw [deriv_deriv_deriv_frickeCompletedL_eq_mellin, mellin]
  have h1 : ∫ t in Ioi (0 : ℝ),
      ((t : ℂ) ^ ((1 : ℂ) - 1)) • (log t • (log t • (log t • psi F N t))) =
      ∫ t in Ioi (0 : ℝ), log t • (log t • (log t • psi F N t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  rw [h1, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_log_cube_smul_psi hfr, ← two_mul]

end Setup

/-! ### Term-by-term integration -/

section Series

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : CuspForm Γ 2} {N : ℕ} [NeZero N]
  {c : ℕ → ℝ} {C : ℝ}

/-- The `m`-th term `aₘ log³ t e^{−m x t}` of `log³ t · ψ(t)`. -/
def term3 (c : ℕ → ℝ) (N : ℕ) [NeZero N] (m : ℕ) (t : ℝ) : ℝ :=
  c m * (log t ^ 3 * Real.exp (-(m * xN N) * t))

theorem log_cube_smul_psi_eq_tsum (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) {t : ℝ} (ht : 0 < t) :
    log t • (log t • (log t • psi F N t)) = ∑' m, ((term3 c N m t : ℝ) : ℂ) := by
  rw [Complex.real_smul, Complex.real_smul, Complex.real_smul,
    ← ((((hasSum_psi h1 hc ht).mul_left (log t : ℂ)).mul_left (log t : ℂ)).mul_left
      (log t : ℂ)).tsum_eq]
  congr 1
  funext m
  simp only [term3]
  push_cast
  ring

omit [Γ.IsArithmetic] in
theorem integrableOn_term3 (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (m : ℕ) :
    IntegrableOn (term3 c N m) (Ioi 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : term3 c N 0 = 0 := by
      funext t
      simp [term3, c_zero_of_bound hb]
    rw [h0]
    exact integrableOn_zero
  · exact (integrableOn_K3 (mul_pos (Nat.cast_pos.2 hm) (xN_pos N))).const_mul (c m)

omit [Γ.IsArithmetic] in
theorem integral_term3 (m : ℕ) :
    ∫ t in Ioi (1 : ℝ), term3 c N m t = c m * K3 (m * xN N) := by
  simp only [term3]
  rw [integral_const_mul, K3]

omit [Γ.IsArithmetic] in
theorem integral_norm_term3 (m : ℕ) :
    ∫ t in Ioi (1 : ℝ), ‖((term3 c N m t : ℝ) : ℂ)‖ = |c m| * K3 (m * xN N) := by
  rw [K3, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, term3, abs_mul,
    abs_of_nonneg (log_cube_mul_exp_nonneg _ (le_of_lt ht))]

/-- **Term-by-term integration**: `∫₁^∞ log³ t · ψ(t) dt = Σ aₘ K₃(m x)`. -/
theorem integral_log_cube_smul_psi (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    ∫ t in Ioi (1 : ℝ), log t • (log t • (log t • psi F N t)) =
      ((∑' m : ℕ, c m * K3 (m * xN N) : ℝ) : ℂ) := by
  have hF : ∀ m : ℕ, Integrable (fun t ↦ ((term3 c N m t : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    fun m ↦ (integrableOn_term3 hb m).ofReal
  have hsum : Summable fun m : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖((term3 c N m t : ℝ) : ℂ)‖ := by
    simp only [integral_norm_term3]
    exact Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (K3_nonneg _))
      (abs_c_mul_K3_le (xN_pos N) hb) (summable_geomK3 (xN_pos N))
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ log_cube_smul_psi_eq_tsum h1 hc (zero_lt_one.trans ht)),
    ← integral_tsum_of_summable_integral_norm hF hsum, Complex.ofReal_tsum]
  congr 1
  funext m
  rw [integral_complex_ofReal, integral_term3]

/-- **`Λ_N‴(1) = 2 Σ aₘ K₃(m x)`.** -/
theorem deriv_deriv_deriv_frickeCompletedL_eq_series
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    deriv (deriv (deriv (CuspForm.frickeCompletedL F (lvl N)))) 1 =
      2 * ((∑' m : ℕ, c m * K3 (m * xN N) : ℝ) : ℂ) := by
  rw [deriv_deriv_deriv_frickeCompletedL_eq_integral hfr, integral_log_cube_smul_psi h1 hc hb]

/-! ### `L(F, s)` at the centre -/

theorem levelFactor_one_ne_zero : levelFactor ((lvl N : ℕ+) : ℕ) 1 ≠ 0 := by
  rw [levelFactor_one (PNat.ne_zero _)]
  have : (0 : ℝ) < 2 * π / Real.sqrt ((lvl N : ℕ+) : ℕ) :=
    div_pos (by positivity) (Real.sqrt_pos.2 (Nat.cast_pos.2 (PNat.pos _)))
  exact_mod_cast this.ne'

/-- **`L(F, 1) = 0`**: the root number is `−1`. -/
theorem L_one_eq_zero (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z) :
    ModularForm.L two_pos F 1 = 0 := by
  rw [L_eq_mul_levelFactor F (lvl N) two_pos one_ne_zero, frickeCompletedL_one hfr, zero_mul]

/-- `L′(F, 1) = 0` gives `Λ_N′(1) = 0`. -/
theorem deriv_frickeCompletedL_one_of_L
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    (hL' : deriv (ModularForm.L two_pos F) 1 = 0) :
    deriv (CuspForm.frickeCompletedL F (lvl N)) 1 = 0 := by
  have h := (hasDerivAt_L_one_of_eq_zero F (lvl N) two_pos (frickeCompletedL_one hfr)
    ((CuspForm.differentiable_frickeCompletedL F (lvl N)) 1).hasDerivAt).deriv
  rw [hL'] at h
  exact (mul_eq_zero.1 h.symm).resolve_right levelFactor_one_ne_zero

/-- **`L″(F, 1) = 0` when `L′(F, 1) = 0`** (`Λ_N″(1) = 0` by the sign). -/
theorem deriv_deriv_L_eq_zero
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    (hL' : deriv (ModularForm.L two_pos F) 1 = 0) :
    deriv (deriv (ModularForm.L two_pos F)) 1 = 0 := by
  rw [deriv_deriv_L_one_of_eq_zero F (lvl N) two_pos (frickeCompletedL_one hfr)
      (deriv_frickeCompletedL_one_of_L hfr hL'), deriv_deriv_frickeCompletedL_one hfr, zero_mul]

theorem iteratedDeriv_three (f : ℂ → ℂ) :
    iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]

theorem iteratedDeriv_two (f : ℂ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]

/-- **If `Λ_N(1) = Λ_N′(1) = Λ_N″(1) = 0` then `L‴(F, 1) = Λ_N‴(1) · h_N(1)`** (Leibniz). -/
theorem deriv_deriv_deriv_L_one_of_eq_zero
    (h0 : CuspForm.frickeCompletedL F (lvl N) 1 = 0)
    (h1 : deriv (CuspForm.frickeCompletedL F (lvl N)) 1 = 0)
    (h2 : deriv (deriv (CuspForm.frickeCompletedL F (lvl N))) 1 = 0) :
    deriv (deriv (deriv (ModularForm.L two_pos F))) 1 =
      deriv (deriv (deriv (CuspForm.frickeCompletedL F (lvl N)))) 1 *
        levelFactor ((lvl N : ℕ+) : ℕ) 1 := by
  have hΛ := CuspForm.differentiable_frickeCompletedL F (lvl N)
  have hh := differentiable_levelFactor (PNat.ne_zero (lvl N))
  rw [← iteratedDeriv_three, ← iteratedDeriv_three,
    (L_eventuallyEq_mul_levelFactor F (lvl N) two_pos).iteratedDeriv_eq 3,
    iteratedDeriv_mul (hΛ.contDiff.contDiffAt) (hh.contDiff.contDiffAt)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_two, h0, h1, h2]
  norm_num

/-- **`L‴(F, 1) = 2x Σ aₘ K₃(m x)`**, `x = 2π/√N`, when `L′(F, 1) = 0`. -/
theorem deriv_deriv_deriv_L_eq_series
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (hL' : deriv (ModularForm.L two_pos F) 1 = 0) :
    deriv (deriv (deriv (ModularForm.L two_pos F))) 1 =
      ((2 * xN N * ∑' m : ℕ, c m * K3 (m * xN N) : ℝ) : ℂ) := by
  rw [deriv_deriv_deriv_L_one_of_eq_zero (frickeCompletedL_one hfr)
      (deriv_frickeCompletedL_one_of_L hfr hL') (deriv_deriv_frickeCompletedL_one hfr),
    deriv_deriv_deriv_frickeCompletedL_eq_series hfr h1 hc hb,
    levelFactor_one (N := ((lvl N : ℕ+) : ℕ)) (PNat.ne_zero _)]
  simp only [xN, PNat.mk_coe]
  push_cast
  ring

/-- **`L(F, s)` vanishes to order exactly three at `s = 1`** when the root number is `−1`,
`L′(F, 1) = 0` and `Σ aₘ K₃(m x) ≠ 0`. -/
theorem analyticOrderAt_L_eq_three
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (hL' : deriv (ModularForm.L two_pos F) 1 = 0)
    (hS : ∑' m : ℕ, c m * K3 (m * xN N) ≠ 0) :
    analyticOrderAt (ModularForm.L two_pos F) 1 = 3 := by
  have hA := (CuspForm.differentiable_frickeCompletedL F (lvl N)).analyticAt (1 : ℂ)
  rw [← CuspForm.analyticOrderAt_frickeCompletedL_eq_L F (lvl N) two_pos (by norm_num),
    show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hA]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · interval_cases k
    · rw [iteratedDeriv_zero]
      exact frickeCompletedL_one hfr
    · rw [iteratedDeriv_one]
      exact deriv_frickeCompletedL_one_of_L hfr hL'
    · rw [iteratedDeriv_two]
      exact deriv_deriv_frickeCompletedL_one hfr
  · rw [iteratedDeriv_three, deriv_deriv_deriv_frickeCompletedL_eq_series hfr h1 hc hb]
    exact mul_ne_zero two_ne_zero (by exact_mod_cast hS)

end Series

end TauTrack.RankThree
