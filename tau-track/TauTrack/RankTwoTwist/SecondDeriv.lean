/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.KCert

/-!
# `L″(F, 1) = 2x Σ aₘ K(m x)` for any weight-2 cusp form of root number `+1`

Let `Γ` be an arithmetic subgroup with `1` a strict period at `∞`, `F ∈ S₂(Γ)` with real
coefficients `aₘ`, and `N ≥ 1` with

  `F(−1/(Nz)) = −N z² F(z)`  (`hfr`),

i.e. `F ∣₂ W_N = −F` for the normalised Fricke involution, so that the root number of `L(F, s)` is
`+1`. With `ψ(t) = F(it/√N)` and `Λ_N(s) = ∫₀^∞ t^{s−1} ψ(t) dt` (TauCeti's `frickeCompletedL F N`)
this file proves, generalising `BSDLadder/Rank389Mellin.lean` (level `389`, `Γ₀(389)`) as
`TwistFamily/DerivSeries.lean` generalises the first derivative:

* `psi_inv`: **`ψ(1/t) = t² ψ(t)`**.
* `deriv_frickeCompletedL_one`: **`Λ_N′(1) = 0`** (folding `(0, 1]` onto `[1, ∞)`: `log` is odd
  under `t ↦ 1/t`).
* `deriv_deriv_frickeCompletedL_eq_series`: if `|aₘ| ≤ C m²`, **`Λ_N″(1) = 2 Σ aₘ K(m x)`**,
  `x = 2π/√N`, `K(y) = ∫₁^∞ log² t · e^{−yt} dt`.
* `deriv_deriv_L_eq_series`, `analyticOrderAt_L_eq_two`: if moreover `L(F, 1) = 0`, then
  **`L″(F, 1) = 2x Σ aₘ K(m x)`**, and **`L(F, s)` vanishes to order exactly two at `s = 1`** when
  the series is not zero.

The second-derivative series is the rank-two case of J. Buhler, B. Gross, D. Zagier, *On the
conjecture of Birch and Swinnerton-Dyer for an elliptic curve of rank 3*, Math. Comp. 44 (1985),
and of J. Cremona, *Algorithms for modular elliptic curves*, §2.13, recalled.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real MeasureTheory Set Filter Topology Asymptotics
open TauCeti

noncomputable section

namespace TauTrack.RankTwoTwist.SecondDeriv

open TauTrack.TwistFamily.DerivSeries (psi xN lvl sqrtN_pos xN_pos frickeCompletedL_eq_mellin
  coe_frickeGL_smul' psi_eq_of_pos continuousOn_psi tendsto_div_sqrtN_atTop tendsto_div_sqrtN_nhdsGT
  image_inv_Ioi_one hasDerivWithinAt_inv_Ioi_one injOn_inv_Ioi_one hasSum_psi c_zero_of_bound
  hasDerivAt_mellin integrableOn_log_smul_psi)
open TauTrack.BSDLadder.Rank389 (K integrableOn_K K_nonneg log_sq_mul_exp_nonneg levelFactor
  levelFactor_one deriv_deriv_L_one_of_eq_zero analyticOrderAt_eq_two_of_deriv_deriv_ne_zero
  L_eq_mul_levelFactor)

/-! ### The functional equation on the axis -/

section Setup

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {F : CuspForm Γ 2} {N : ℕ} [NeZero N]

/-- **`ψ(1/t) = t² ψ(t)`** for `t > 0`, from `F(−1/(Nz)) = −N z² F(z)`. -/
theorem psi_inv (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * F z)
    {t : ℝ} (ht : 0 < t) : psi F N t⁻¹ = (t : ℂ) ^ 2 * psi F N t := by
  have hs := sqrtN_pos N
  have ht' : 0 < t / Real.sqrt N := div_pos ht hs
  have hti : 0 < t⁻¹ / Real.sqrt N := div_pos (inv_pos.2 ht) hs
  have hsC : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsq : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hpt : (⟨Complex.I * ((t⁻¹ / Real.sqrt N : ℝ) : ℂ), by simpa using hti⟩ : ℍ) =
      frickeGL ℝ N • (⟨Complex.I * ((t / Real.sqrt N : ℝ) : ℂ), by simpa using ht'⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    rw [coe_frickeGL_smul']
    have hden : (N : ℂ) * (Complex.I * ((t / Real.sqrt N : ℝ) : ℂ)) ≠ 0 := by
      push_cast
      exact mul_ne_zero hNC (mul_ne_zero Complex.I_ne_zero (div_ne_zero htC hsC))
    rw [eq_div_iff hden]
    push_cast
    rw [← hsq]
    field_simp
    rw [Complex.I_sq]
  rw [psi, psi, resToImagAxis_of_pos _ hti, resToImagAxis_of_pos _ ht', hpt, hfr]
  have e : -(N : ℂ) * (Complex.I * ((t / Real.sqrt N : ℝ) : ℂ)) ^ 2 = (t : ℂ) ^ 2 := by
    push_cast
    rw [mul_pow, div_pow, hsq, Complex.I_sq]
    field_simp
  rw [e]

/-! ### Growth of `ψ` and of `log t · ψ(t)` -/

variable (F N)

/-- Rescaling `t ↦ t/√N` does not change `O(t^r)`. -/
theorem rpow_div_sqrtN_isBigO (l : Filter ℝ) (hl : ∀ᶠ t in l, 0 < t) (r : ℝ) :
    (fun t : ℝ ↦ (t / Real.sqrt N) ^ r) =O[l] (· ^ r) := by
  refine ((isBigO_refl (· ^ r) l).const_mul_left ((Real.sqrt N) ^ r)⁻¹).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hl] with t ht
  rw [Real.div_rpow ht.le (sqrtN_pos N).le, div_eq_inv_mul]

variable [Γ.IsArithmetic]

theorem psi_isBigO_atTop' (r : ℝ) : psi F N =O[atTop] (· ^ r) := by
  have hP := (CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 2) F).hf_top r
  have h1 := hP.comp_tendsto (tendsto_div_sqrtN_atTop N)
  refine (h1.trans (rpow_div_sqrtN_isBigO N atTop (eventually_gt_atTop 0) r)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, psi_eq_of_pos F N ht]

theorem psi_isBigO_nhdsGT' (r : ℝ) : psi F N =O[𝓝[>] 0] (· ^ r) := by
  have hP := (CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 2) F).hf_zero r
  have h1 := hP.comp_tendsto (tendsto_div_sqrtN_nhdsGT N)
  refine (h1.trans (rpow_div_sqrtN_isBigO N _ self_mem_nhdsWithin r)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, psi_eq_of_pos F N ht]

omit [Γ.IsArithmetic] in
theorem continuousOn_log_smul_psi : ContinuousOn (fun t ↦ log t • psi F N t) (Ioi 0) :=
  (continuousOn_log.mono fun t ht ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ht.out.ne').smul (continuousOn_psi F N)

omit [Γ.IsArithmetic] in
theorem log_isBigO_atTop : (fun t : ℝ ↦ log t) =O[atTop] (· ^ (1 : ℝ)) := by
  refine Real.isLittleO_log_id_atTop.isBigO.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp

omit [Γ.IsArithmetic] in
theorem log_isBigO_nhdsGT : (fun t : ℝ ↦ log t) =O[𝓝[>] 0] (· ^ (-1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have h := abs_log_mul_self_lt t ht.1 ht.2.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos ht.1, one_mul,
    inv_eq_one_div, le_div_iff₀ ht.1]
  rw [abs_mul, abs_of_pos ht.1] at h
  linarith

omit [Γ.IsArithmetic] in
/-- `log t · g(t)` is `O(t^{s+r})` when `log = O(t^s)` and `g = O(t^r)`. -/
theorem log_smul_isBigO {l : Filter ℝ} {g : ℝ → ℂ} {r s : ℝ} (hl : ∀ᶠ t in l, 0 < t)
    (hlog : (fun t : ℝ ↦ log t) =O[l] (· ^ s)) (hg : g =O[l] (· ^ r)) :
    (fun t ↦ log t • g t) =O[l] (· ^ (s + r)) := by
  refine (hlog.smul hg).congr' EventuallyEq.rfl ?_
  filter_upwards [hl] with t ht
  rw [smul_eq_mul, ← Real.rpow_add ht]

/-! ### Two derivatives at the centre -/

/-- **Mellin differentiation, once**, on the strip `−2 < Re s < 4`. -/
theorem hasDerivAt_mellin_psi {s : ℂ} (h1 : -2 < s.re) (h2 : s.re < 4) :
    HasDerivAt (mellin (psi F N)) (mellin (fun t ↦ log t • psi F N t) s) s :=
  (mellin_hasDerivAt_of_isBigO_rpow (a := 4) (b := -2)
    ((continuousOn_psi F N).locallyIntegrableOn measurableSet_Ioi) (psi_isBigO_atTop' F N (-4)) h2
    (by simpa using psi_isBigO_nhdsGT' F N 2) h1).2

theorem log_smul_psi_isBigO_atTop :
    (fun t ↦ log t • psi F N t) =O[atTop] (· ^ (-(3 : ℝ))) := by
  have h := log_smul_isBigO (eventually_gt_atTop 0) log_isBigO_atTop (psi_isBigO_atTop' F N (-4))
  rwa [show (1 : ℝ) + -4 = -3 by norm_num] at h

theorem log_smul_psi_isBigO_nhdsGT :
    (fun t ↦ log t • psi F N t) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
  have h := log_smul_isBigO self_mem_nhdsWithin log_isBigO_nhdsGT (psi_isBigO_nhdsGT' F N 2)
  rwa [show (-1 : ℝ) + 2 = -(-1) by norm_num] at h

/-- **Mellin differentiation, twice**, at `s = 1`. -/
theorem hasDerivAt_mellin_log_smul_psi :
    MellinConvergent (fun t ↦ log t • (log t • psi F N t)) 1 ∧
      HasDerivAt (mellin (fun t ↦ log t • psi F N t))
        (mellin (fun t ↦ log t • (log t • psi F N t)) 1) 1 :=
  mellin_hasDerivAt_of_isBigO_rpow (a := 3) (b := -1)
    ((continuousOn_log_smul_psi F N).locallyIntegrableOn measurableSet_Ioi)
    (log_smul_psi_isBigO_atTop F N) (by norm_num) (log_smul_psi_isBigO_nhdsGT F N) (by norm_num)

theorem deriv_mellin_psi_eventuallyEq :
    deriv (mellin (psi F N)) =ᶠ[𝓝 1] mellin (fun t ↦ log t • psi F N t) := by
  have hU : {s : ℂ | -2 < s.re} ∩ {s : ℂ | s.re < 4} ∈ 𝓝 (1 : ℂ) := by
    refine IsOpen.mem_nhds ?_ ⟨by norm_num, by norm_num⟩
    exact (isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (-2 : ℝ))
      Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re (continuous_const : Continuous fun _ : ℂ ↦ (4 : ℝ)))
  filter_upwards [hU] with s hs
  exact (hasDerivAt_mellin_psi F N hs.1 hs.2).deriv

/-- **`Λ_N″(1) = ∫₀^∞ log² t · ψ(t) dt`** (as a Mellin transform at `s = 1`). -/
theorem deriv_deriv_frickeCompletedL_eq_mellin :
    deriv (deriv (CuspForm.frickeCompletedL F (lvl N))) 1 =
      mellin (fun t ↦ log t • (log t • psi F N t)) 1 := by
  rw [frickeCompletedL_eq_mellin, (deriv_mellin_psi_eventuallyEq F N).deriv_eq,
    (hasDerivAt_mellin_log_smul_psi F N).2.deriv]

theorem integrableOn_log_sq_smul_psi :
    IntegrableOn (fun t : ℝ ↦ log t • (log t • psi F N t)) (Ioi 0) := by
  refine (hasDerivAt_mellin_log_smul_psi F N).1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

variable {F N}

omit [Γ.IsArithmetic] in
/-- Folding: `∫₀¹ log t · ψ(t) dt = −∫₁^∞ log t · ψ(t) dt`. -/
theorem integral_Ioc_log_smul_psi
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * F z) :
    ∫ t in Ioc (0 : ℝ) 1, log t • psi F N t = -∫ t in Ioi (1 : ℝ), log t • psi F N t := by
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

/-- **`Λ_N′(1) = 0`**: the root number is `+1`. -/
theorem deriv_frickeCompletedL_one
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * F z) :
    deriv (CuspForm.frickeCompletedL F (lvl N)) 1 = 0 := by
  rw [frickeCompletedL_eq_mellin, (hasDerivAt_mellin F N).2.deriv, mellin]
  have e : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) • (log t • psi F N t) =
      ∫ t in Ioi (0 : ℝ), log t • psi F N t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  rw [e, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_log_smul_psi F N).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_log_smul_psi F N).mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_log_smul_psi hfr, neg_add_cancel]

omit [Γ.IsArithmetic] in
/-- Folding: `∫₀¹ log² t · ψ(t) dt = ∫₁^∞ log² t · ψ(t) dt`. -/
theorem integral_Ioc_log_sq_smul_psi
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * F z) :
    ∫ t in Ioc (0 : ℝ) 1, log t • (log t • psi F N t) =
      ∫ t in Ioi (1 : ℝ), log t • (log t • psi F N t) := by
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

/-- **`Λ_N″(1) = 2 ∫₁^∞ log² t · ψ(t) dt`.** -/
theorem deriv_deriv_frickeCompletedL_eq_integral
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * F z) :
    deriv (deriv (CuspForm.frickeCompletedL F (lvl N))) 1 =
      2 * ∫ t in Ioi (1 : ℝ), log t • (log t • psi F N t) := by
  have hint := integrableOn_log_sq_smul_psi F N
  rw [deriv_deriv_frickeCompletedL_eq_mellin, mellin]
  have h1 : ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1)) • (log t • (log t • psi F N t)) =
      ∫ t in Ioi (0 : ℝ), log t • (log t • psi F N t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  rw [h1, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_log_sq_smul_psi hfr, ← two_mul]

end Setup

/-! ### Term-by-term integration -/

section Series

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : CuspForm Γ 2} {N : ℕ} [NeZero N]
  {c : ℕ → ℝ} {C : ℝ}

/-- The `m`-th term `aₘ log² t e^{−m x t}` of `log² t · ψ(t)`. -/
def term (c : ℕ → ℝ) (N : ℕ) [NeZero N] (m : ℕ) (t : ℝ) : ℝ :=
  c m * (log t ^ 2 * Real.exp (-(m * xN N) * t))

theorem log_sq_smul_psi_eq_tsum (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) {t : ℝ} (ht : 0 < t) :
    log t • (log t • psi F N t) = ∑' m, ((term c N m t : ℝ) : ℂ) := by
  rw [Complex.real_smul, Complex.real_smul,
    ← (((hasSum_psi h1 hc ht).mul_left (log t : ℂ)).mul_left (log t : ℂ)).tsum_eq]
  congr 1
  funext m
  simp only [term]
  push_cast
  ring

theorem integrableOn_term (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (m : ℕ) :
    IntegrableOn (term c N m) (Ioi 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : term c N 0 = 0 := by
      funext t
      simp [term, c_zero_of_bound hb]
    rw [h0]
    exact integrableOn_zero
  · exact (integrableOn_K (mul_pos (Nat.cast_pos.2 hm) (xN_pos N))).const_mul (c m)

theorem integral_term (m : ℕ) : ∫ t in Ioi (1 : ℝ), term c N m t = c m * K (m * xN N) := by
  simp only [term]
  rw [integral_const_mul, K]

theorem integral_norm_term (m : ℕ) :
    ∫ t in Ioi (1 : ℝ), ‖((term c N m t : ℝ) : ℂ)‖ = |c m| * K (m * xN N) := by
  rw [K, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, term, abs_mul,
    abs_of_nonneg (log_sq_mul_exp_nonneg _ _)]

/-- **Term-by-term integration**: `∫₁^∞ log² t · ψ(t) dt = Σ aₘ K(m x)`. -/
theorem integral_log_sq_smul_psi (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    ∫ t in Ioi (1 : ℝ), log t • (log t • psi F N t) =
      ((∑' m : ℕ, c m * K (m * xN N) : ℝ) : ℂ) := by
  have hF : ∀ m : ℕ, Integrable (fun t ↦ ((term c N m t : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    fun m ↦ (integrableOn_term hb m).ofReal
  have hsum : Summable fun m : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖((term c N m t : ℝ) : ℂ)‖ := by
    simp only [integral_norm_term]
    exact Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (K_nonneg _))
      (abs_c_mul_K_le (xN_pos N) hb) (summable_geomK (xN_pos N))
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ log_sq_smul_psi_eq_tsum h1 hc (zero_lt_one.trans ht)),
    ← integral_tsum_of_summable_integral_norm hF hsum, Complex.ofReal_tsum]
  congr 1
  funext m
  rw [integral_complex_ofReal, integral_term]

/-- **`Λ_N″(1) = 2 Σ aₘ K(m x)`.** -/
theorem deriv_deriv_frickeCompletedL_eq_series
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    deriv (deriv (CuspForm.frickeCompletedL F (lvl N))) 1 =
      2 * ((∑' m : ℕ, c m * K (m * xN N) : ℝ) : ℂ) := by
  rw [deriv_deriv_frickeCompletedL_eq_integral hfr, integral_log_sq_smul_psi h1 hc hb]

/-! ### `L(F, s)` at the centre -/

/-- `L(F, 1) = 0` gives `Λ_N(1) = 0`. -/
theorem frickeCompletedL_one_of_L (hL : ModularForm.L two_pos F 1 = 0) :
    CuspForm.frickeCompletedL F (lvl N) 1 = 0 := by
  have h := L_eq_mul_levelFactor F (lvl N) two_pos one_ne_zero
  rw [hL, levelFactor_one (N := ((lvl N : ℕ+) : ℕ)) (PNat.ne_zero _)] at h
  have hx : ((2 * π / Real.sqrt ((lvl N : ℕ+) : ℕ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * π / Real.sqrt ((lvl N : ℕ+) : ℕ) :=
      div_pos (by positivity) (Real.sqrt_pos.2 (Nat.cast_pos.2 (PNat.pos _)))
    exact_mod_cast this.ne'
  exact (mul_eq_zero.1 h.symm).resolve_right hx

/-- **`L″(F, 1) = 2x Σ aₘ K(m x)`**, `x = 2π/√N`, when `L(F, 1) = 0`. -/
theorem deriv_deriv_L_eq_series
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (hL : ModularForm.L two_pos F 1 = 0) :
    deriv (deriv (ModularForm.L two_pos F)) 1 =
      ((2 * xN N * ∑' m : ℕ, c m * K (m * xN N) : ℝ) : ℂ) := by
  rw [deriv_deriv_L_one_of_eq_zero F (lvl N) two_pos (frickeCompletedL_one_of_L hL)
      (deriv_frickeCompletedL_one hfr),
    deriv_deriv_frickeCompletedL_eq_series hfr h1 hc hb,
    levelFactor_one (N := ((lvl N : ℕ+) : ℕ)) (PNat.ne_zero _)]
  simp only [xN, PNat.mk_coe]
  push_cast
  ring

/-- **`L(F, s)` vanishes to order exactly two at `s = 1`** when `L(F, 1) = 0` and
`Σ aₘ K(m x) ≠ 0`. -/
theorem analyticOrderAt_L_eq_two
    (hfr : ∀ z : ℍ, F (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * F z)
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (hL : ModularForm.L two_pos F 1 = 0)
    (hS : ∑' m : ℕ, c m * K (m * xN N) ≠ 0) :
    analyticOrderAt (ModularForm.L two_pos F) 1 = 2 := by
  have hA := (CuspForm.differentiable_frickeCompletedL F (lvl N)).analyticAt (1 : ℂ)
  have h0 := frickeCompletedL_one_of_L (N := N) hL
  have hd := deriv_frickeCompletedL_one hfr
  have h2 : 2 ≤ analyticOrderAt (CuspForm.frickeCompletedL F (lvl N)) 1 := by
    have e1 := hA.analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at e1
    rw [← e1]
    have hA' := hA.deriv
    have : 1 ≤ analyticOrderAt (deriv (CuspForm.frickeCompletedL F (lvl N))) 1 := by
      rw [Order.one_le_iff_ne_zero, Ne, hA'.analyticOrderAt_eq_zero, not_not]
      exact hd
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ := add_le_add this le_rfl
  rw [← CuspForm.analyticOrderAt_frickeCompletedL_eq_L F (lvl N) two_pos (by norm_num)]
  refine analyticOrderAt_eq_two_of_deriv_deriv_ne_zero hA h2 ?_
  rw [deriv_deriv_frickeCompletedL_eq_series hfr h1 hc hb]
  exact mul_ne_zero two_ne_zero (by exact_mod_cast hS)

end Series

end TauTrack.RankTwoTwist.SecondDeriv
