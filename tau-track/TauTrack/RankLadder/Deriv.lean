/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankLadder.Parity

/-!
# `L^{(k)}(F, 1) = 2x Σ aₘ K_k(m x)` for every `k`, and the order of vanishing `π + 2j`

Let `Γ` be an arithmetic subgroup with `1` a strict period at `∞`, `F ∈ S₂(Γ)` with real
coefficients `aₘ`, `|aₘ| ≤ C m²`, `N ≥ 1`, `ψ(t) = F(it/√N)`, `Λ_N(s) = ∫₀^∞ t^{s−1} ψ(t) dt`,
`x = 2π/√N`, and

  `K_k(y) = ∫₁^∞ log^k t · e^{−yt} dt`  (`Kk`; `K₁ = J`, `K₂ = K`, `K₃ = K3` of the corpus).

This file generalises `TwistFamily/DerivSeries.lean` (`k = 1`), `RankTwoTwist/SecondDeriv.lean`
(`k = 2`) and `RankThree/ThirdDeriv.lean` (`k = 3`) to every `k`:

* `iteratedDeriv_mellin_psi`: **`Λ_N^{(j)}(s) = ∫₀^∞ t^{s−1} log^j t · ψ(t) dt`** for every `j`
  and every `s` (Mellin differentiation under the integral, `ψ` decaying faster than any power at
  `0` and at `∞`).
* `iteratedDeriv_frickeCompletedL_one`: for `F` of root number `ε = ±1`,
  **`Λ_N^{(j)}(1) = (1 + (−1)^j ε) ∫₁^∞ log^j t · ψ(t) dt`** (folding `(0, 1]` onto `[1, ∞)`).
* `integral_logPow_smul_psi`: **`∫₁^∞ log^j t · ψ(t) dt = Σ aₘ K_j(m x)`** (term by term, with
  `K_j(m y) ≤ e^{−(m−1)y} K_j(y)`).
* `iteratedDeriv_L_one_of_le`: if `ord_{s=1} L(F, s) ≥ k` then
  `L^{(k)}(F, 1) = Λ_N^{(k)}(1) · 2π/√N` (Leibniz).
* `iteratedDeriv_L_eq_series`, `analyticOrderAt_L_eq_of_series`: **for `F` of root number
  `(−1)^k` with `ord_{s=1} L(F, s) ≥ k`, `L^{(k)}(F, 1) = 2x Σ aₘ K_k(m x)`, and the order is
  exactly `k` when the series is not zero**.
* `le_analyticOrderAt_of_ladder`, `analyticOrderAt_L_eq_ladder`: **the rung-`j` rule**: for `F` of
  root number `(−1)^π` (`π ≤ 1`), if `L^{(π + 2i)}(F, 1) = 0` for every `i < j` and
  `Σ aₘ K_{π+2j}(m x) ≠ 0`, then `ord_{s=1} L(F, s) = π + 2j`. The derivatives of the other parity
  vanish by the functional equation (`Parity.lean`).

The series is that of J. Buhler, B. Gross and D. Zagier, *On the conjecture of Birch and
Swinnerton-Dyer for an elliptic curve of rank 3*, Math. Comp. 44 (1985), and of J. Cremona,
*Algorithms for modular elliptic curves*, §2.13, where `L^{(k)}(F, 1) = 2 k! Σ (aₘ/m) G_k(m x)`;
by repeated integration by parts `y K_k(y) = k! G_k(y)` (up to the normalisation of `G_k`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real MeasureTheory Set Filter Topology Asymptotics
open TauCeti
open TauTrack.TwistFamily.DerivSeries (psi xN lvl sqrtN_pos xN_pos frickeCompletedL_eq_mellin
  continuousOn_psi image_inv_Ioi_one hasDerivWithinAt_inv_Ioi_one injOn_inv_Ioi_one hasSum_psi
  c_zero_of_bound C_nonneg_of_bound integrableOn_psi)
open TauTrack.RankTwoTwist.SecondDeriv (log_isBigO_atTop log_isBigO_nhdsGT log_smul_isBigO
  psi_isBigO_atTop' psi_isBigO_nhdsGT')
open TauTrack.BSDLadder.Rank389 (levelFactor levelFactor_one differentiable_levelFactor
  L_eventuallyEq_mul_levelFactor)

noncomputable section

namespace TauTrack.RankLadder

/-! ### 1. The kernels `K_k` -/

/-- **`K_k(y) = ∫₁^∞ log^k t · e^{−yt} dt`.** -/
def Kk (k : ℕ) (y : ℝ) : ℝ := ∫ t in Ioi 1, log t ^ k * exp (-y * t)

/-- `K₂` is the kernel `K` of the second derivative (`BSDLadder/Rank389Integrals.lean`). -/
theorem Kk_two : Kk 2 = TauTrack.BSDLadder.Rank389.K := rfl

/-- `K₃` is the kernel `K3` of the third derivative (`RankThree/K3.lean`). -/
theorem Kk_three : Kk 3 = TauTrack.RankThree.K3 := rfl

/-- `K₁` is the kernel `J` of the first derivative (`BSDLadder/Rank37Integrals.lean`). -/
theorem Kk_one : Kk 1 = TauTrack.BSDLadder.Rank37.J := by
  funext y
  simp only [Kk, pow_one, TauTrack.BSDLadder.Rank37.J]

theorem logPow_mul_exp_nonneg (k : ℕ) (y : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ log t ^ k * exp (-y * t) :=
  mul_nonneg (pow_nonneg (log_nonneg ht) k) (exp_pos _).le

/-- `log^k t · e^{−yt} ≤ t^k e^{−(y/2) t}` on `[1, ∞)`. -/
theorem logPow_mul_exp_le (k : ℕ) {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 1 ≤ t) :
    log t ^ k * exp (-y * t) ≤ t ^ (k : ℝ) * exp (-(y / 2) * t ^ (1 : ℝ)) := by
  rw [rpow_one, rpow_natCast]
  have hl : log t ≤ t := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine mul_le_mul (pow_le_pow_left₀ (log_nonneg ht) hl k) (exp_le_exp.2 ?_) (exp_pos _).le
    (by positivity)
  nlinarith

theorem integrableOn_logPow_mul_exp (k : ℕ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t ↦ log t ^ k * exp (-y * t)) (Ioi 1) := by
  have hg : IntegrableOn (fun t : ℝ ↦ t ^ (k : ℝ) * exp (-(y / 2) * t ^ (1 : ℝ))) (Ioi 1) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by have := k.cast_nonneg (α := ℝ); linarith)
      one_pos (by positivity)).mono_set (Ioi_subset_Ioi zero_le_one)
  refine hg.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
  · exact ((measurable_log.pow_const k).mul
      (measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (logPow_mul_exp_nonneg k y (le_of_lt ht))]
    exact logPow_mul_exp_le k hy (le_of_lt ht)

theorem Kk_nonneg (k : ℕ) (y : ℝ) : 0 ≤ Kk k y :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ logPow_mul_exp_nonneg k y (le_of_lt ht)

/-- **`K_k(m y) ≤ e^{−(m−1) y} K_k(y)`** for `m ≥ 1`: on `[1, ∞)`,
`e^{−myt} ≤ e^{−(m−1)y} e^{−yt}`. -/
theorem Kk_mul_le (k : ℕ) {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 1 ≤ m) :
    Kk k (m * y) ≤ exp (-((m - 1 : ℝ) * y)) * Kk k y := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Kk, Kk, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_logPow_mul_exp k (by positivity))
    ((integrableOn_logPow_mul_exp k hy).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hl := pow_nonneg (log_nonneg ht1) k
  rw [mul_left_comm, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hl
  nlinarith [mul_nonneg (mul_nonneg hy.le (sub_nonneg.2 hm')) (sub_nonneg.2 ht1)]

/-! ### 2. Mellin differentiation, `j` times -/

section Mellin

variable {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2) (N : ℕ) [NeZero N]

/-- `log^j t · ψ(t)`. -/
def logPowPsi (j : ℕ) (t : ℝ) : ℂ := log t ^ j • psi F N t

omit [NeZero N] in
theorem logPowPsi_zero : logPowPsi F N 0 = psi F N := by
  funext t
  simp [logPowPsi]

omit [NeZero N] in
theorem log_smul_logPowPsi (j : ℕ) :
    (fun t ↦ log t • logPowPsi F N j t) = logPowPsi F N (j + 1) := by
  funext t
  simp only [logPowPsi, smul_smul, pow_succ']

theorem continuousOn_logPowPsi (j : ℕ) : ContinuousOn (logPowPsi F N j) (Ioi 0) :=
  ((continuousOn_log.mono fun t ht ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ht.out.ne').pow j).smul (continuousOn_psi F N)

variable [Γ.IsArithmetic]

theorem logPowPsi_isBigO_atTop (j : ℕ) (r : ℝ) : logPowPsi F N j =O[atTop] (· ^ r) := by
  induction j generalizing r with
  | zero => rw [logPowPsi_zero]; exact psi_isBigO_atTop' F N r
  | succ j ih =>
    rw [← log_smul_logPowPsi]
    have h := log_smul_isBigO (eventually_gt_atTop 0) log_isBigO_atTop (ih (r - 1))
    rwa [show (1 : ℝ) + (r - 1) = r by ring] at h

theorem logPowPsi_isBigO_nhdsGT (j : ℕ) (r : ℝ) : logPowPsi F N j =O[𝓝[>] 0] (· ^ r) := by
  induction j generalizing r with
  | zero => rw [logPowPsi_zero]; exact psi_isBigO_nhdsGT' F N r
  | succ j ih =>
    rw [← log_smul_logPowPsi]
    have h := log_smul_isBigO self_mem_nhdsWithin log_isBigO_nhdsGT (ih (r + 1))
    rwa [show (-1 : ℝ) + (r + 1) = r by ring] at h

/-- **Mellin differentiation**: `(d/ds) ∫₀^∞ t^{s−1} log^j t ψ(t) dt = ∫₀^∞ t^{s−1} log^{j+1} t ψ(t) dt`
for every `s`. -/
theorem hasDerivAt_mellin_logPowPsi (j : ℕ) (s : ℂ) :
    MellinConvergent (logPowPsi F N (j + 1)) s ∧
      HasDerivAt (mellin (logPowPsi F N j)) (mellin (logPowPsi F N (j + 1)) s) s := by
  have h := mellin_hasDerivAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    ((continuousOn_logPowPsi F N j).locallyIntegrableOn measurableSet_Ioi)
    (logPowPsi_isBigO_atTop F N j _) (by linarith) (logPowPsi_isBigO_nhdsGT F N j _)
    (by linarith)
  rwa [log_smul_logPowPsi] at h

theorem deriv_mellin_logPowPsi (j : ℕ) :
    deriv (mellin (logPowPsi F N j)) = mellin (logPowPsi F N (j + 1)) := by
  funext s
  exact (hasDerivAt_mellin_logPowPsi F N j s).2.deriv

/-- **`Λ_N^{(j)} = ∫₀^∞ t^{s−1} log^j t · ψ(t) dt`.** -/
theorem iteratedDeriv_mellin_psi (j : ℕ) :
    iteratedDeriv j (mellin (psi F N)) = mellin (logPowPsi F N j) := by
  induction j with
  | zero => rw [iteratedDeriv_zero, logPowPsi_zero]
  | succ j ih => rw [iteratedDeriv_succ, ih, deriv_mellin_logPowPsi]

theorem iteratedDeriv_frickeCompletedL (j : ℕ) :
    iteratedDeriv j (CuspForm.frickeCompletedL F (lvl N)) = mellin (logPowPsi F N j) := by
  rw [frickeCompletedL_eq_mellin, iteratedDeriv_mellin_psi]

theorem integrableOn_logPowPsi (j : ℕ) : IntegrableOn (logPowPsi F N j) (Ioi 0) := by
  have h : MellinConvergent (logPowPsi F N j) 1 :=
    mellinConvergent_of_isBigO_rpow (a := 2) (b := 0)
      ((continuousOn_logPowPsi F N j).locallyIntegrableOn measurableSet_Ioi)
      (logPowPsi_isBigO_atTop F N j _) (by norm_num) (logPowPsi_isBigO_nhdsGT F N j _)
      (by norm_num)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

end Mellin

/-! ### 3. Folding `(0, 1]` onto `[1, ∞)` -/

section Fold

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {F : CuspForm Γ 2} {N : ℕ} [NeZero N] {ε : ℂ}

/-- **Folding**: `∫₀¹ log^j t · ψ(t) dt = (−1)^j ε ∫₁^∞ log^j t · ψ(t) dt`. -/
theorem integral_Ioc_logPowPsi (h : HasRootNumber F N ε) (hε : ε = 1 ∨ ε = -1) (j : ℕ) :
    ∫ t in Ioc (0 : ℝ) 1, logPowPsi F N j t =
      ((-1 : ℂ) ^ j * ε) * ∫ t in Ioi (1 : ℝ), logPowPsi F N j t := by
  rw [integral_Ioc_eq_integral_Ioo, ← image_inv_Ioi_one,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hasDerivWithinAt_inv_Ioi_one
      injOn_inv_Ioi_one, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  simp only [logPowPsi]
  rw [psi_inv h hε hu0, Real.log_inv, abs_neg, abs_of_pos (by positivity)]
  simp only [Complex.real_smul]
  push_cast
  field_simp
  ring

variable [Γ.IsArithmetic]

/-- **`Λ_N^{(j)}(1) = (1 + (−1)^j ε) ∫₁^∞ log^j t · ψ(t) dt`.** -/
theorem iteratedDeriv_frickeCompletedL_one (h : HasRootNumber F N ε) (hε : ε = 1 ∨ ε = -1)
    (j : ℕ) :
    iteratedDeriv j (CuspForm.frickeCompletedL F (lvl N)) 1 =
      (1 + (-1 : ℂ) ^ j * ε) * ∫ t in Ioi (1 : ℝ), logPowPsi F N j t := by
  have hint := integrableOn_logPowPsi F N j
  rw [iteratedDeriv_frickeCompletedL, mellin]
  have h1 : ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1)) • logPowPsi F N j t =
      ∫ t in Ioi (0 : ℝ), logPowPsi F N j t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  rw [h1, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_logPowPsi h hε j]
  ring

/-- **`Λ_N^{(k)}(1) = 2 ∫₁^∞ log^k t · ψ(t) dt`** for root number `(−1)^k`. -/
theorem iteratedDeriv_frickeCompletedL_one_eq_two_mul {k : ℕ}
    (h : HasRootNumber F N ((-1) ^ k)) :
    iteratedDeriv k (CuspForm.frickeCompletedL F (lvl N)) 1 =
      2 * ∫ t in Ioi (1 : ℝ), logPowPsi F N k t := by
  rw [iteratedDeriv_frickeCompletedL_one h (neg_one_pow_eq_or ℂ k), ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow]
  norm_num

end Fold

/-! ### 4. Term-by-term integration -/

section Series

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : CuspForm Γ 2} {N : ℕ} [NeZero N]
  {c : ℕ → ℝ} {C : ℝ}

/-- The `m`-th term `aₘ log^j t e^{−m x t}` of `log^j t · ψ(t)`. -/
def termK (c : ℕ → ℝ) (N : ℕ) [NeZero N] (j m : ℕ) (t : ℝ) : ℝ :=
  c m * (log t ^ j * exp (-(m * xN N) * t))

theorem logPowPsi_eq_tsum (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    logPowPsi F N j t = ∑' m, ((termK c N j m t : ℝ) : ℂ) := by
  rw [logPowPsi, Complex.real_smul, ← ((hasSum_psi h1 hc ht).mul_left ((log t ^ j : ℝ) : ℂ)).tsum_eq]
  congr 1
  funext m
  simp only [termK]
  push_cast
  ring

omit [Γ.IsArithmetic] in
theorem integrableOn_termK (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (j m : ℕ) :
    IntegrableOn (termK c N j m) (Ioi 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : termK c N j 0 = 0 := by
      funext t
      simp [termK, c_zero_of_bound hb]
    rw [h0]
    exact integrableOn_zero
  · exact (integrableOn_logPow_mul_exp j (mul_pos (Nat.cast_pos.2 hm) (xN_pos N))).const_mul (c m)

omit [Γ.IsArithmetic] in
theorem integral_termK (j m : ℕ) :
    ∫ t in Ioi (1 : ℝ), termK c N j m t = c m * Kk j (m * xN N) := by
  simp only [termK]
  rw [integral_const_mul, Kk]

omit [Γ.IsArithmetic] in
theorem integral_norm_termK (j m : ℕ) :
    ∫ t in Ioi (1 : ℝ), ‖((termK c N j m t : ℝ) : ℂ)‖ = |c m| * Kk j (m * xN N) := by
  rw [Kk, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, termK, abs_mul,
    abs_of_nonneg (logPow_mul_exp_nonneg j _ (le_of_lt ht))]

/-- `|aₘ| K_j(m x) ≤ (C e^x K_j(x)) m² e^{−x m}`. -/
theorem abs_c_mul_Kk_le {x : ℝ} (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (j m : ℕ) :
    |c m| * Kk j (m * x) ≤ C * exp x * Kk j x * ((m : ℝ) ^ 2 * exp (-x * m)) := by
  have hC := C_nonneg_of_bound hb
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [c_zero_of_bound hb, abs_zero, zero_mul]
    simp
  have hK := Kk_mul_le j hx hm
  have h2 : exp (-((m - 1 : ℝ) * x)) = exp x * exp (-x * m) := by
    rw [← exp_add]
    ring_nf
  rw [h2] at hK
  calc |c m| * Kk j (m * x) ≤ (C * (m : ℝ) ^ 2) * (exp x * exp (-x * m) * Kk j x) :=
        mul_le_mul (hb m) hK (Kk_nonneg _ _) (by positivity)
    _ = C * exp x * Kk j x * ((m : ℝ) ^ 2 * exp (-x * m)) := by ring

theorem summable_abs_c_mul_Kk {x : ℝ} (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (j : ℕ) : Summable fun m : ℕ ↦ |c m| * Kk j (m * x) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (Kk_nonneg _ _))
    (abs_c_mul_Kk_le hx hb j) ((Real.summable_pow_mul_exp_neg_nat_mul 2 hx).mul_left _)

/-- The terms `aₘ K_j(m x)` are absolutely summable. -/
theorem summable_c_mul_Kk {x : ℝ} (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (j : ℕ) : Summable fun m : ℕ ↦ c m * Kk j (m * x) := by
  refine Summable.of_norm_bounded (summable_abs_c_mul_Kk hx hb j) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Kk_nonneg _ _)]

/-- **Term-by-term integration**: `∫₁^∞ log^j t · ψ(t) dt = Σ aₘ K_j(m x)`. -/
theorem integral_logPow_smul_psi (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (j : ℕ) :
    ∫ t in Ioi (1 : ℝ), logPowPsi F N j t = ((∑' m : ℕ, c m * Kk j (m * xN N) : ℝ) : ℂ) := by
  have hF : ∀ m : ℕ, Integrable (fun t ↦ ((termK c N j m t : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    fun m ↦ (integrableOn_termK hb j m).ofReal
  have hsum : Summable fun m : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖((termK c N j m t : ℝ) : ℂ)‖ := by
    simp only [integral_norm_termK]
    exact summable_abs_c_mul_Kk (xN_pos N) hb j
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ logPowPsi_eq_tsum h1 hc j (zero_lt_one.trans ht)),
    ← integral_tsum_of_summable_integral_norm hF hsum, Complex.ofReal_tsum]
  congr 1
  funext m
  rw [integral_complex_ofReal, integral_termK]

/-- **`Λ_N^{(k)}(1) = 2 Σ aₘ K_k(m x)`** for root number `(−1)^k`. -/
theorem iteratedDeriv_frickeCompletedL_one_eq_series {k : ℕ}
    (h : HasRootNumber F N ((-1) ^ k)) (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ)) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    iteratedDeriv k (CuspForm.frickeCompletedL F (lvl N)) 1 =
      2 * ((∑' m : ℕ, c m * Kk k (m * xN N) : ℝ) : ℂ) := by
  rw [iteratedDeriv_frickeCompletedL_one_eq_two_mul h, integral_logPow_smul_psi h1 hc hb]

end Series

/-! ### 5. From `Λ_N` to `L(F, s)` -/

section LFunction

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : CuspForm Γ 2} {N : ℕ} [NeZero N]
  {c : ℕ → ℝ} {C : ℝ}

/-- **Leibniz at a zero of order `≥ k`**: `L^{(k)}(F, 1) = Λ_N^{(k)}(1) · h_N(1)`, `h_N(1) = 2π/√N`. -/
theorem iteratedDeriv_L_one_of_le {k : ℕ}
    (hk : (k : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1) :
    iteratedDeriv k (ModularForm.L two_pos F) 1 =
      iteratedDeriv k (CuspForm.frickeCompletedL F (lvl N)) 1 * ((xN N : ℝ) : ℂ) := by
  have hvan := (natCast_le_analyticOrderAt_L_iff (N := N)).1 hk
  have hΛ := CuspForm.differentiable_frickeCompletedL F (lvl N)
  have hh := differentiable_levelFactor (PNat.ne_zero (lvl N))
  rw [(L_eventuallyEq_mul_levelFactor F (lvl N) two_pos).iteratedDeriv_eq k,
    iteratedDeriv_mul hΛ.contDiff.contDiffAt hh.contDiff.contDiffAt, Finset.sum_range_succ,
    Finset.sum_eq_zero fun i hi ↦ by rw [hvan i (Finset.mem_range.1 hi), mul_zero, zero_mul],
    zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
    levelFactor_one (PNat.ne_zero _)]
  simp only [xN, PNat.mk_coe]

/-- **`L^{(k)}(F, 1) = 2x Σ aₘ K_k(m x)`**, `x = 2π/√N`, for `F` of root number `(−1)^k` with
`ord_{s=1} L(F, s) ≥ k`. -/
theorem iteratedDeriv_L_eq_series {k : ℕ} (h : HasRootNumber F N ((-1) ^ k))
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (hk : (k : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1) :
    iteratedDeriv k (ModularForm.L two_pos F) 1 =
      ((2 * xN N * ∑' m : ℕ, c m * Kk k (m * xN N) : ℝ) : ℂ) := by
  rw [iteratedDeriv_L_one_of_le (N := N) hk,
    iteratedDeriv_frickeCompletedL_one_eq_series h h1 hc hb]
  push_cast
  ring

/-- **`ord_{s=1} L(F, s) = k`** for `F` of root number `(−1)^k` with `ord ≥ k` and
`Σ aₘ K_k(m x) ≠ 0`. -/
theorem analyticOrderAt_L_eq_of_series {k : ℕ} (h : HasRootNumber F N ((-1) ^ k))
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (hk : (k : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1)
    (hS : ∑' m : ℕ, c m * Kk k (m * xN N) ≠ 0) :
    analyticOrderAt (ModularForm.L two_pos F) 1 = k := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    ((CuspForm.differentiable_L two_pos F).analyticAt (1 : ℂ))]
  refine ⟨(natCast_le_analyticOrderAt_L_iff' (F := F)).1 hk, ?_⟩
  rw [iteratedDeriv_L_eq_series h h1 hc hb hk]
  exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero (xN_pos N).ne') hS

/-! ### 6. The rung-`j` rule -/

/-- **The ladder of vanishing**: for `F` of root number `(−1)^p` with `p ≤ 1`, if
`L^{(p + 2i)}(F, 1) = 0` for every `i < j`, then `ord_{s=1} L(F, s) ≥ p + 2j`. The derivatives of
order `≢ p (mod 2)` vanish by the functional equation. -/
theorem le_analyticOrderAt_of_ladder {p : ℕ} (hp : p ≤ 1) (h : HasRootNumber F N ((-1) ^ p))
    (j : ℕ) (hvan : ∀ i < j, iteratedDeriv (p + 2 * i) (ModularForm.L two_pos F) 1 = 0) :
    ((p + 2 * j : ℕ) : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1 := by
  have hε := neg_one_pow_eq_or ℂ p
  induction j with
  | zero =>
    rw [mul_zero, add_zero]
    interval_cases p
    · simp
    · have := le_analyticOrderAt_L_succ h hε (m := 0) (by simp) (by norm_num)
      simpa using this
  | succ j ih =>
    have hj := ih fun i hi ↦ hvan i (by omega)
    have hj1 : ((p + 2 * j + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1 := by
      rw [natCast_le_analyticOrderAt_L_iff'] at hj ⊢
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hj i hi
      · exact hvan j (by omega)
    have h2 := le_analyticOrderAt_L_succ h hε hj1 (by
      rw [pow_succ, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      intro he
      have : (-1 : ℂ) ^ p * 2 = 0 := by linear_combination -he
      rcases neg_one_pow_eq_or ℂ p with h' | h' <;> rw [h'] at this <;> norm_num at this)
    rwa [show p + 2 * j + 1 + 1 = p + 2 * (j + 1) by ring] at h2

/-- **The rung-`j` rule**: for `F` of root number `(−1)^p` with `p ≤ 1`, if
`L^{(p + 2i)}(F, 1) = 0` for every `i < j` and `Σ aₘ K_{p+2j}(m x) ≠ 0`, then
**`ord_{s=1} L(F, s) = p + 2j`**. -/
theorem analyticOrderAt_L_eq_ladder {p : ℕ} (hp : p ≤ 1) (h : HasRootNumber F N ((-1) ^ p))
    (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hc : ∀ m, (qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (j : ℕ)
    (hvan : ∀ i < j, iteratedDeriv (p + 2 * i) (ModularForm.L two_pos F) 1 = 0)
    (hS : ∑' m : ℕ, c m * Kk (p + 2 * j) (m * xN N) ≠ 0) :
    analyticOrderAt (ModularForm.L two_pos F) 1 = (p + 2 * j : ℕ) := by
  have h' : HasRootNumber F N ((-1) ^ (p + 2 * j)) := by
    rwa [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  exact analyticOrderAt_L_eq_of_series h' h1 hc hb (le_analyticOrderAt_of_ladder hp h j hvan) hS

end LFunction

end TauTrack.RankLadder
