import TauTrack.S73.KraichnanEquilibrium
import TauTrack.S73.LatticeDyadic
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# The free energy of Kraichnan's equilibria as lattice-point moments (S73 §21)

On a symmetric set of wave vectors `S ∌ 0` the partition function of the absolute equilibrium
`e^{−αE − βH}` satisfies `Z(α, β)² ∏_{k ∈ S}(α² − β²|k|²) = Z(1, 0)²` (`Kraichnan.Z_sq_mul_prod`).
Expanding the logarithm gives the free energy as a power series in `β²/α²` whose coefficients are
the moments of `S`:

  `2 log(Z(α, β)/Z(α, 0)) = ∑_{j ≥ 1} (β²/α²)ʲ/j · M_j(S)`,   `M_j(S) = ∑_{k ∈ S} |k|^{2j}`.

* `mom`, `mom_ball`: on the lattice ball `S_N` the moments are `∑_{n ≤ N} r₃(n) nʲ`.
* `two_mul_log_Z_ratio`, **`hasSum_freeEnergy`**, **`hasSum_freeEnergy_ball`**: the expansion.
* `mom_ball_eq_term`, **`Z3_neg_nat`**: `M_j(S_N)` is the `N`-th partial sum of the Epstein zeta
  function `∑ r₃(n) n^{−s}` at `s = −j`; its continuation (`LatticeDyadic.Z3`) vanishes there for
  `j ≥ 1` (the trivial zeros), and `Z3 0 = −1`.
* **`hasSum_shell_mean`**, **`hasSum_shell_spectrum`**: Kraichnan's shell spectrum
  `r₃(n)α/(α² − β²n)` is `∑_j β^{2j}/α^{2j+1} · nʲ r₃(n)`, and `nʲ r₃(n)` is the `n`-th coefficient
  of `Dʲθ³`, `D = q d/dq`.
-/

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace TauTrack.S73.FreeEnergy

open GalerkinEnergy GalerkinExistence Helical GalerkinLiouville LatticeShells LatticeGalerkin
  Kraichnan

/-! ### Moments of a set of wave vectors -/

/-- **The moments** `M_j(S) = ∑_{k ∈ S} |k|^{2j}`. -/
noncomputable def mom (S : Finset Wave) (j : ℕ) : ℝ := ∑ k ∈ S, ksq k ^ j

lemma mom_nonneg (S : Finset Wave) (j : ℕ) : 0 ≤ mom S j :=
  sum_nonneg fun k _ => pow_nonneg (GalerkinExistence.ksq_nonneg k) j

/-- **The moments of the lattice ball are shell sums**: `M_j(S_N) = ∑_{n=1}^N r₃(n) nʲ`. -/
theorem mom_ball (N j : ℕ) : mom (ball N) j = ∑ n ∈ Icc 1 N, (r3 n : ℝ) * (n : ℝ) ^ j := by
  rw [mom, ← sum_fiberwise_of_maps_to (g := normSq) (t := Icc 1 N) fun k hk => mapsTo_ball N k hk]
  refine sum_congr rfl fun n hn => ?_
  have e : (ball N).filter (fun k => normSq k = n) = shell n := by
    ext k
    simp only [mem_filter, mem_ball, mem_shell_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨mem_Icc.mp hn, rfl⟩
  rw [sum_congr rfl fun k hk => by rw [ksq_eq_normSq, (mem_filter.mp hk).2], sum_const, e,
    nsmul_eq_mul, r3]

/-- `M₀(S_N) = #S_N`. -/
theorem mom_zero (S : Finset Wave) : mom S 0 = #S := by simp [mom]

/-! ### The partition function is positive -/

section Partition

variable {S : Finset Wave} (hS : NegStable S) (h0 : (0 : Wave) ∉ S)
  (μ : Measure (V S)) [μ.IsAddHaarMeasure]

include hS h0 in
theorem Z_toReal_pos {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) : 0 < (Z μ α β).toReal := by
  rw [Z_toReal hS h0 μ hα]
  refine mul_pos (NNReal.coe_pos.2 (scale_pos hS h0 μ)) (prod_pos fun k _ => ?_)
  have hk := (mem_half.mp k.2).1
  have hN := nrm_pos (ne_zero_of_mem h0 hk)
  have hd := ksq_sub_pos (hα k hk)
  positivity

lemma one_sub_pos {α β : ℝ} (hα0 : 0 < α) {k : Wave} (h : |β| * kap k < α) :
    0 < 1 - β ^ 2 * ksq k / α ^ 2 := by
  have := ksq_sub_pos h
  rw [sub_pos, div_lt_one (by positivity)]
  linarith

lemma abs_lt_one {α β : ℝ} (hα0 : 0 < α) {k : Wave} (h : |β| * kap k < α) :
    |β ^ 2 * ksq k / α ^ 2| < 1 := by
  have h1 := one_sub_pos hα0 h
  have h2 : 0 ≤ β ^ 2 * ksq k / α ^ 2 := by
    have := GalerkinExistence.ksq_nonneg k; positivity
  rw [abs_of_nonneg h2]
  linarith

include hS h0 in
/-- **The free energy as a sum over modes**: for `α > |β||k|` on `S`,

  `2 log(Z(α, β)/Z(α, 0)) = −∑_{k ∈ S} log(1 − β²|k|²/α²)`. -/
theorem two_mul_log_Z_ratio {α β : ℝ} (hα0 : 0 < α) (hα : ∀ k ∈ S, |β| * kap k < α) :
    2 * Real.log ((Z μ α β).toReal / (Z μ α 0).toReal) =
      ∑ k ∈ S, -Real.log (1 - β ^ 2 * ksq k / α ^ 2) := by
  have h0' : ∀ k ∈ S, |(0 : ℝ)| * kap k < α := by simp [hα0]
  have hZβ := Z_toReal_pos hS h0 μ hα
  have hZ0 := Z_toReal_pos hS h0 μ h0'
  have e1 := Z_sq_mul_prod hS h0 μ hα
  have e0 := Z_sq_mul_prod hS h0 μ h0'
  have hfac : ∀ k ∈ S, α ^ 2 - β ^ 2 * ksq k = α ^ 2 * (1 - β ^ 2 * ksq k / α ^ 2) := by
    intro k _
    field_simp
  have hx : ∀ k ∈ S, 0 < 1 - β ^ 2 * ksq k / α ^ 2 := fun k hk => one_sub_pos hα0 (hα k hk)
  rw [prod_congr rfl hfac, prod_mul_distrib] at e1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at e0
  have hP : (∏ _k ∈ S, α ^ 2) ≠ 0 := prod_ne_zero_iff.2 fun _ _ => by positivity
  have hQ : 0 < ∏ k ∈ S, (1 - β ^ 2 * ksq k / α ^ 2) := prod_pos hx
  set Q := ∏ k ∈ S, (1 - β ^ 2 * ksq k / α ^ 2)
  set r := (Z μ α β).toReal / (Z μ α 0).toReal
  have key : r ^ 2 * Q = 1 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (pow_pos hZ0 2).ne']
    apply mul_right_cancel₀ hP
    linear_combination e1 - e0
  have hr2 : r ^ 2 = Q⁻¹ := eq_inv_of_mul_eq_one_left key
  have hlog : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; norm_num
  rw [← hlog, hr2, Real.log_inv, Real.log_prod (fun k hk => (hx k hk).ne'), ← sum_neg_distrib]

include hS h0 in
/-- **The free-energy expansion**: for `α > |β||k|` on `S`,

  `2 log(Z(α, β)/Z(α, 0)) = ∑_{j ≥ 1} (β²/α²)ʲ/j · M_j(S)`,

with `M_j(S) = ∑_{k ∈ S} |k|^{2j}` the moments of `S`. -/
theorem hasSum_freeEnergy {α β : ℝ} (hα0 : 0 < α) (hα : ∀ k ∈ S, |β| * kap k < α) :
    HasSum (fun j : ℕ => (β ^ 2 / α ^ 2) ^ (j + 1) / (j + 1) * mom S (j + 1))
      (2 * Real.log ((Z μ α β).toReal / (Z μ α 0).toReal)) := by
  rw [two_mul_log_Z_ratio hS h0 μ hα0 hα]
  have hk : ∀ k ∈ S, HasSum (fun j : ℕ => (β ^ 2 * ksq k / α ^ 2) ^ (j + 1) / (j + 1))
      (-Real.log (1 - β ^ 2 * ksq k / α ^ 2)) := fun k hk =>
    Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt_one hα0 (hα k hk))
  convert hasSum_sum hk using 1
  funext j
  rw [mom, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show β ^ 2 * ksq k / α ^ 2 = β ^ 2 / α ^ 2 * ksq k by ring, mul_pow]
  ring

end Partition

/-! ### The lattice ball -/

section Ball

variable {N : ℕ} (μ : Measure (V (ball N))) [μ.IsAddHaarMeasure]

lemma pos_of_ball {α β : ℝ} (hα : |β| * Real.sqrt N < α) : 0 < α :=
  lt_of_le_of_lt (by positivity) hα

lemma forall_ball {α β : ℝ} (hα : |β| * Real.sqrt N < α) : ∀ k ∈ ball N, |β| * kap k < α :=
  fun _ hk => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (kap_le_of_mem_ball hk) (abs_nonneg _)) hα

/-- **The free energy of Kraichnan's equilibrium on the lattice ball `S_N`**: for `α > |β|√N`,

  `2 log(Z(α, β)/Z(α, 0)) = ∑_{j ≥ 1} (β²/α²)ʲ/j · ∑_{n=1}^N r₃(n) nʲ`.

The coefficients are the truncated Epstein sums of `ℤ³` at `s = −j` (`mom_ball_eq_term`). -/
theorem hasSum_freeEnergy_ball {α β : ℝ} (hα : |β| * Real.sqrt N < α) :
    HasSum (fun j : ℕ => (β ^ 2 / α ^ 2) ^ (j + 1) / (j + 1) *
        ∑ n ∈ Icc 1 N, (r3 n : ℝ) * (n : ℝ) ^ (j + 1))
      (2 * Real.log ((Z μ α β).toReal / (Z μ α 0).toReal)) := by
  simpa only [mom_ball] using hasSum_freeEnergy (negStable_ball N) (zero_notMem_ball N) μ
    (pos_of_ball hα) (forall_ball hα)

end Ball

/-! ### The moments as values of the Epstein zeta function -/

/-- **`M_j(S_N)` is a partial sum of `∑ r₃(n) n^{−s}` at `s = −j`.** -/
theorem mom_ball_eq_term (N j : ℕ) :
    (mom (ball N) j : ℂ) = ∑ n ∈ Icc 1 N, LSeries.term (fun n => (r3 n : ℂ)) (-(j : ℂ)) n := by
  rw [mom_ball]
  push_cast
  refine sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul]

/-- **The trivial zeros**: the continuation of `∑ r₃(n) n^{−s}` vanishes at `s = −j` for every
`j ≥ 1`. With `Z3 0 = −1` (`LatticeDyadic.Z3_zero`), the regularised moments of `ℤ³ ∖ 0` are
`#S_∞ = −1` and `M_j(S_∞) = 0`. -/
theorem Z3_neg_nat {j : ℕ} (hj : j ≠ 0) : LatticeDyadic.Z3 (-(j : ℂ)) = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h1 : Complex.Gamma (-((i.succ : ℕ) : ℂ)) = 0 := Complex.Gamma_neg_nat_eq_zero _
  have h2 : Complex.Gamma (-((i.succ : ℕ) : ℂ) + 1) = 0 := by
    rw [show -((i.succ : ℕ) : ℂ) + 1 = -(i : ℂ) by push_cast; ring]
    exact Complex.Gamma_neg_nat_eq_zero _
  rw [LatticeDyadic.Z3, h1, h2]
  simp

/-! ### The shell spectrum as a derivative series -/

/-- **The shell spectrum as a series**: for `β²n < α²`,

  `r₃(n) α/(α² − β²n) = ∑_{j ≥ 0} β^{2j}/α^{2j+1} · nʲ r₃(n)`,

and `nʲ r₃(n)` is the `n`-th coefficient of `Dʲθ³` with `D = q d/dq`. -/
theorem hasSum_shell_mean {α β : ℝ} {n : ℕ} (hα0 : 0 < α) (h : β ^ 2 * n < α ^ 2) :
    HasSum (fun j : ℕ => β ^ (2 * j) / α ^ (2 * j + 1) * ((n : ℝ) ^ j * r3 n))
      (r3 n * (α / (α ^ 2 - β ^ 2 * n))) := by
  have hx0 : 0 ≤ β ^ 2 * n / α ^ 2 := by positivity
  have hx1 : β ^ 2 * n / α ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact h
  have hg := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (r3 n / α)
  have hd : α ^ 2 - β ^ 2 * n ≠ 0 := by linarith
  have hd' : 1 - β ^ 2 * n / α ^ 2 ≠ 0 := by linarith
  convert hg using 1
  · funext j
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, pow_succ]
    ring
  · field_simp

lemma sq_mul_lt_of_ball {N n : ℕ} {α β : ℝ} (hα : |β| * Real.sqrt N < α) (hn : n ≤ N) :
    β ^ 2 * n < α ^ 2 := by
  have hs : (|β| * Real.sqrt N) ^ 2 = β ^ 2 * N := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h1 : β ^ 2 * n ≤ β ^ 2 * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (sq_nonneg _)
  have h2 : (|β| * Real.sqrt N) ^ 2 < α ^ 2 :=
    pow_lt_pow_left₀ hα (by positivity) two_ne_zero
  linarith

/-- **Kraichnan's shell spectrum on `S_N` as a derivative series**: for `1 ≤ n ≤ N` and
`α > |β|√N`, the Gibbs mean of the energy of the shell `|k|² = n` is

  `⟨∑_{|k|² = n} |û_k|²⟩ = ∑_{j ≥ 0} β^{2j}/α^{2j+1} · nʲ r₃(n)`,

the `n`-th coefficient of `∑_j β^{2j}/α^{2j+1} Dʲ(θ³ − 1)`. -/
theorem hasSum_shell_spectrum {N : ℕ} (μ : Measure (V (ball N))) [μ.IsAddHaarMeasure]
    {α β : ℝ} (hα : |β| * Real.sqrt N < α) {n : ℕ} (hn : n ∈ Icc 1 N) :
    HasSum (fun j : ℕ => β ^ (2 * j) / α ^ (2 * j + 1) * ((n : ℝ) ^ j * r3 n) *
        ∫ v, gR α β v ∂μ)
      (∫ v, (∑ k ∈ shell n, modeE k v) * gR α β v ∂μ) := by
  rw [integral_shell_modeE μ hα hn]
  exact (hasSum_shell_mean (pos_of_ball hα) (sq_mul_lt_of_ball hα (mem_Icc.mp hn).2)).mul_right _

/-! ### Helicity cumulants under the energy-only equilibrium -/

section Cumulants

open ProbabilityTheory

variable {S : Finset Wave} (hS : NegStable S) (h0 : (0 : Wave) ∉ S)
  (μ : Measure (V S)) [μ.IsAddHaarMeasure]

/-- The helicity on the state space. -/
noncomputable def hel (w : V S) : ℝ := Hel S w

/-- **The energy-only Gibbs measure** `P_α = e^{−αE} dμ / Z(α, 0)`. -/
noncomputable def gibbsP (α : ℝ) : Measure (V S) := (Z μ α 0)⁻¹ • μ.withDensity (gibbs α 0)

lemma continuous_gR (α β : ℝ) : Continuous (gR (S := S) α β) :=
  Real.continuous_exp.comp ((continuous_E.const_mul α).add
    (((continuous_Hel (S := S)).comp continuous_subtypeVal).const_mul β)).neg

lemma gibbs_lt_top (α β : ℝ) (w : V S) : gibbs α β w < ∞ := ENNReal.ofReal_lt_top

omit [μ.IsAddHaarMeasure] in
/-- `∫ e^{−αE − βH} dμ = Z(α, β)`. -/
lemma integral_gR_eq (α β : ℝ) : ∫ w, gR α β w ∂μ = (Z μ α β).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (continuous_gR α β).aestronglyMeasurable

include hS h0 in
lemma integrable_gR {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) : Integrable (gR α β) μ := by
  refine integrable_of_comp hS h0 μ ?_
  simp only [gR_mequiv hS h0]
  exact integrable_gauss _ ((all_coef_pos_iff hS h0 α β).mpr hα)

lemma gibbs_toReal_mul (α t : ℝ) (w : V S) :
    (gibbs α 0 w).toReal * Real.exp (t * hel w) = gR α (-t) w := by
  rw [gibbs, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, gR, hel]
  congr 1
  ring

include hS h0 in
lemma Z_ne_zero {α : ℝ} (hα0 : 0 < α) : Z μ α 0 ≠ 0 :=
  (ENNReal.toReal_pos_iff.1 (Z_toReal_pos hS h0 μ (by simp [hα0]))).1.ne'

include hS h0 in
lemma Z_ne_top {α : ℝ} (hα0 : 0 < α) : Z μ α 0 ≠ ∞ :=
  (ENNReal.toReal_pos_iff.1 (Z_toReal_pos hS h0 μ (by simp [hα0]))).2.ne

include hS h0 in
theorem isProbabilityMeasure_gibbsP {α : ℝ} (hα0 : 0 < α) :
    IsProbabilityMeasure (gibbsP μ α) := by
  constructor
  rw [gibbsP, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Z_ne_zero hS h0 μ hα0) (Z_ne_top hS h0 μ hα0)

omit [μ.IsAddHaarMeasure] in
/-- **The moment generating function of the helicity** under `P_α` is a ratio of partition
functions: `E[e^{tH}] = Z(α, −t)/Z(α, 0)`. -/
theorem mgf_hel (α t : ℝ) :
    mgf hel (gibbsP μ α) t = (Z μ α (-t)).toReal / (Z μ α 0).toReal := by
  rw [mgf, gibbsP, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (measurable_gibbs α 0) (Eventually.of_forall (gibbs_lt_top α 0)), ENNReal.toReal_inv,
    smul_eq_mul]
  simp only [smul_eq_mul, gibbs_toReal_mul, integral_gR_eq]
  rw [div_eq_inv_mul]

include hS h0 in
/-- **The helicity cumulant generating function is the free energy**: for `α > |t||k|` on `S`,

  `log E[e^{tH}] = ∑_{j ≥ 1} (t²/α²)ʲ/(2j) · M_j(S)`. -/
theorem hasSum_cgf_hel {α t : ℝ} (hα0 : 0 < α) (hα : ∀ k ∈ S, |t| * kap k < α) :
    HasSum (fun j : ℕ => (t ^ 2 / α ^ 2) ^ (j + 1) / (j + 1) * mom S (j + 1) / 2)
      (cgf hel (gibbsP μ α) t) := by
  have hα' : ∀ k ∈ S, |-t| * kap k < α := by simpa only [abs_neg] using hα
  have h := (hasSum_freeEnergy hS h0 μ hα0 hα').div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  have e : cgf hel (gibbsP μ α) t = Real.log (mgf hel (gibbsP μ α) t) := rfl
  rw [e, mgf_hel μ]
  simpa only [neg_sq] using h

/-- The coefficients of the cumulant series: `M_{m/2}(S)/(m αᵐ)` for even `m ≥ 2`, else `0`. -/
noncomputable def cumCoeff (S : Finset Wave) (α : ℝ) (m : ℕ) : ℝ :=
  if Even m ∧ m ≠ 0 then mom S (m / 2) / (m * α ^ m) else 0

lemma cumCoeff_two_mul (S : Finset Wave) (α : ℝ) (j : ℕ) :
    cumCoeff S α (2 * (j + 1)) = mom S (j + 1) / ((2 * (j + 1) : ℕ) * α ^ (2 * (j + 1))) := by
  rw [cumCoeff, ite_eq_left ⟨even_two_mul _, by omega⟩]
  congr 2
  omega

lemma cumCoeff_nonneg (S : Finset Wave) {α : ℝ} (hα0 : 0 < α) (m : ℕ) : 0 ≤ cumCoeff S α m := by
  unfold cumCoeff
  split_ifs
  · exact div_nonneg (mom_nonneg _ _) (by positivity)
  · exact le_rfl

include hS h0 in
lemma hasSum_cumCoeff {α t : ℝ} (hα0 : 0 < α) (hα : ∀ k ∈ S, |t| * kap k < α) :
    HasSum (fun m : ℕ => cumCoeff S α m * t ^ m) (cgf hel (gibbsP μ α) t) := by
  have hinj : Function.Injective fun j : ℕ => 2 * (j + 1) := fun a b h => by simp at h; omega
  have hzero : ∀ m ∉ Set.range (fun j : ℕ => 2 * (j + 1)), cumCoeff S α m * t ^ m = 0 := by
    intro m hm
    rw [cumCoeff, ite_eq_right, zero_mul]
    rintro ⟨⟨i, hi⟩, hm0⟩
    exact hm ⟨i - 1, by simp only; omega⟩
  refine (hinj.hasSum_iff hzero).1 ?_
  convert hasSum_cgf_hel hS h0 μ hα0 hα using 1
  funext j
  simp only [Function.comp_apply, cumCoeff_two_mul]
  have hj : ((2 * (j + 1) : ℕ) : ℝ) = 2 * (j + 1) := by push_cast; ring
  rw [hj, pow_mul, pow_mul, div_pow]
  field_simp

/-- A radius of convergence for the cumulant series. -/
noncomputable def cumRadius (S : Finset Wave) (α : ℝ) : ℝ≥0 :=
  (α / (1 + ∑ k ∈ S, kap k)).toNNReal

lemma sum_kap_nonneg (S : Finset Wave) : 0 ≤ ∑ k ∈ S, kap k :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma cumRadius_pos {α : ℝ} (hα0 : 0 < α) : 0 < cumRadius S α := by
  rw [cumRadius, Real.toNNReal_pos]
  have := sum_kap_nonneg S
  positivity

lemma lt_of_le_cumRadius {α t : ℝ} (hα0 : 0 < α) (ht : |t| ≤ cumRadius S α) :
    ∀ k ∈ S, |t| * kap k < α := by
  intro k hk
  have hs := sum_kap_nonneg S
  have hr : (cumRadius S α : ℝ) = α / (1 + ∑ k ∈ S, kap k) := Real.coe_toNNReal _ (by positivity)
  have hk' : kap k ≤ ∑ k ∈ S, kap k :=
    single_le_sum (f := kap) (fun _ _ => Real.sqrt_nonneg _) hk
  have h1 : |t| * kap k ≤ (cumRadius S α : ℝ) * ∑ k ∈ S, kap k :=
    mul_le_mul ht hk' (Real.sqrt_nonneg _) (NNReal.coe_nonneg _)
  have h2 : (cumRadius S α : ℝ) * ∑ k ∈ S, kap k < α := by
    rw [hr, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

include hS h0 in
/-- **The cumulant series is the Taylor series of the helicity `cgf` at `0`.** -/
theorem hasFPowerSeriesAt_cgf_hel {α : ℝ} (hα0 : 0 < α) :
    HasFPowerSeriesAt (cgf hel (gibbsP μ α))
      (FormalMultilinearSeries.ofScalars ℝ (cumCoeff S α)) 0 := by
  refine ⟨cumRadius S α, ?_, ENNReal.coe_pos.2 (cumRadius_pos hα0), ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    have h := hasSum_cumCoeff hS h0 μ hα0 (t := cumRadius S α)
      (lt_of_le_cumRadius hα0 (by rw [abs_of_nonneg (NNReal.coe_nonneg _)]))
    refine h.summable.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (cumCoeff_nonneg S hα0 n)]
  · intro y hy
    have hy' : edist y 0 < (cumRadius S α : ℝ≥0∞) := hy
    rw [edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, Real.dist_eq, sub_zero] at hy'
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hasSum_cumCoeff hS h0 μ hα0 (lt_of_le_cumRadius hα0 hy'.le)

include hS h0 in
lemma iteratedDeriv_cgf_hel {α : ℝ} (hα0 : 0 < α) (m : ℕ) :
    iteratedDeriv m (cgf hel (gibbsP μ α)) 0 = m.factorial * cumCoeff S α m := by
  have h1 := hasFPowerSeriesAt_cgf_hel hS h0 μ hα0
  have h := congrArg (fun p => p m fun _ => (1 : ℝ))
    (h1.eq_formalMultilinearSeries h1.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h
  rw [h]
  field_simp

include hS h0 in
/-- **The odd helicity cumulants vanish.** -/
theorem cumulant_hel_odd {α : ℝ} (hα0 : 0 < α) (j : ℕ) :
    iteratedDeriv (2 * j + 1) (cgf hel (gibbsP μ α)) 0 = 0 := by
  rw [iteratedDeriv_cgf_hel hS h0 μ hα0, cumCoeff,
    ite_eq_right (fun h => Nat.not_even_two_mul_add_one j h.1), mul_zero]

include hS h0 in
/-- **The even helicity cumulants are the moments of `S`**: under the energy-only equilibrium,

  `κ_{2j}(H) = (2j − 1)! · α^{−2j} · ∑_{k ∈ S} |k|^{2j}`   (`j ≥ 1`). -/
theorem cumulant_hel_even {α : ℝ} (hα0 : 0 < α) (j : ℕ) :
    iteratedDeriv (2 * (j + 1)) (cgf hel (gibbsP μ α)) 0 =
      (2 * j + 1).factorial * mom S (j + 1) / α ^ (2 * (j + 1)) := by
  rw [iteratedDeriv_cgf_hel hS h0 μ hα0, cumCoeff_two_mul,
    show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ]
  push_cast
  field_simp

include hS h0 in
/-- **Helicity fluctuations**: under the energy-only equilibrium the helicity has mean `0` and
second moment `E[H²] = α^{−2} ∑_{k ∈ S} |k|²`. -/
theorem integral_hel_sq {α : ℝ} (hα0 : 0 < α) :
    ∫ w, hel w ^ 2 ∂(gibbsP μ α) = mom S 1 / α ^ 2 := by
  have := isProbabilityMeasure_gibbsP hS h0 μ hα0
  have hr := cumRadius_pos (S := S) hα0
  have hI : (0 : ℝ) ∈ interior (integrableExpSet hel (gibbsP μ α)) := by
    refine mem_interior.2 ⟨Set.Ioo (-(cumRadius S α : ℝ)) (cumRadius S α), ?_, isOpen_Ioo,
      ⟨by simpa using hr, by simpa using hr⟩⟩
    intro t ht
    have hα := lt_of_le_cumRadius hα0 (abs_lt.2 ht).le
    show Integrable _ _
    refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (Z_ne_zero hS h0 μ hα0))
    rw [integrable_withDensity_iff (measurable_gibbs α 0) (Eventually.of_forall (gibbs_lt_top α 0))]
    have hα' : ∀ k ∈ S, |-t| * kap k < α := by simpa only [abs_neg] using hα
    refine (integrable_gR hS h0 μ hα').congr (Eventually.of_forall fun w => ?_)
    rw [← gibbs_toReal_mul, mul_comm]
  have h2 := iteratedDeriv_two_cgf_eq_integral hI
  have h1 : deriv (cgf hel (gibbsP μ α)) 0 = 0 := by
    have := cumulant_hel_odd hS h0 μ hα0 0
    simpa only [mul_zero, zero_add, iteratedDeriv_one] using this
  have hk := cumulant_hel_even hS h0 μ hα0 0
  simp only [h1, sub_zero, zero_mul, Real.exp_zero, mul_one, mgf_zero, div_one] at h2
  rw [← h2, hk]
  norm_num

end Cumulants

/-! ### Sobolev moments of the equilibrium, and the heat flow from it -/

section Sobolev

variable {S : Finset Wave} (hS : NegStable S) (h0 : (0 : Wave) ∉ S)
  (μ : Measure (V S)) [μ.IsAddHaarMeasure]

include hS h0 in
/-- **Weighted spectra**: `⟨∑_{k ∈ S} w_k |û_k|²⟩ = ∑_{k ∈ S} w_k α/(α² − β²|k|²)`. -/
theorem integral_weighted_modeE {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) (w : Wave → ℝ) :
    ∫ v, (∑ k ∈ S, w k * modeE k v) * gR α β v ∂μ =
      (∑ k ∈ S, w k * (α / (α ^ 2 - β ^ 2 * ksq k))) * ∫ v, gR α β v ∂μ := by
  simp_rw [sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun k hk => (integrable_modeE hS h0 μ hα hk).const_mul (w k)]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_const_mul, integral_modeE hS h0 μ hα hk]

/-- **The Sobolev moment** `‖u‖²_{Ḣʲ} = ∑_{k ∈ S} |k|^{2j} |û_k|²` (S73(a)). -/
noncomputable def sob (S : Finset Wave) (j : ℕ) (v : V S) : ℝ := ∑ k ∈ S, ksq k ^ j * modeE k v

include hS h0 in
/-- **The Gibbs field at `β = 0` has the flat spectrum `1/α`**, so its Sobolev moments are the
moments of `S`: `⟨‖u‖²_{Ḣʲ}⟩ = M_j(S)/α`. -/
theorem integral_sob {α : ℝ} (hα0 : 0 < α) (j : ℕ) :
    ∫ v, sob S j v * gR α 0 v ∂μ = mom S j / α * ∫ v, gR α 0 v ∂μ := by
  rw [show (fun v => sob S j v * gR α 0 v) = fun v => (∑ k ∈ S, ksq k ^ j * modeE k v) *
    gR α 0 v from rfl, integral_weighted_modeE hS h0 μ (by simp [hα0])]
  congr 1
  rw [mom, sum_div]
  refine sum_congr rfl fun k _ => ?_
  field_simp
  ring

include hS h0 in
/-- **The free energy through the Sobolev moments of the `β = 0` field**:

  `2 log(Z(α, β)/Z(α, 0)) = ∑_{j ≥ 1} (β²/α²)ʲ/j · α⟨‖u‖²_{Ḣʲ}⟩_{α,0}`. -/
theorem hasSum_freeEnergy_sob {α β : ℝ} (hα0 : 0 < α) (hα : ∀ k ∈ S, |β| * kap k < α) :
    HasSum (fun j : ℕ => (β ^ 2 / α ^ 2) ^ (j + 1) / (j + 1) *
        (α * ((∫ v, sob S (j + 1) v * gR α 0 v ∂μ) / ∫ v, gR α 0 v ∂μ)))
      (2 * Real.log ((Z μ α β).toReal / (Z μ α 0).toReal)) := by
  have hZ : 0 < ∫ v, gR α 0 v ∂μ := by
    rw [integral_gR_eq]; exact Z_toReal_pos hS h0 μ (by simp [hα0])
  convert hasSum_freeEnergy hS h0 μ hα0 hα using 3 with j
  rw [integral_sob hS h0 μ hα0]
  field_simp

/-- **The `σ`-moment at time `τ` of the Stokes flow** `û_k(τ) = e^{−ν|k|²τ}û_k` started from `v`:
`∑_{k ∈ S} |k|^{2σ} e^{−2ν|k|²τ} |û_k|²`. -/
noncomputable def stokesMom (S : Finset Wave) (ν σ τ : ℝ) (v : V S) : ℝ :=
  ∑ k ∈ S, ksq k ^ σ * Real.exp (-(2 * ν * ksq k) * τ) * modeE k v

include hS h0 in
/-- **The Stokes flow from the equilibrium**: averaged over the `β = 0` Gibbs field, the
`σ`-moment at time `τ` is `α⁻¹ ∑_{k ∈ S} |k|^{2σ} e^{−2ν|k|²τ}`, the heat moment of the flat
spectrum (`LatticeEpstein.heatMoment`, truncated to `S`). -/
theorem integral_stokesMom {α : ℝ} (hα0 : 0 < α) (ν σ τ : ℝ) :
    ∫ v, stokesMom S ν σ τ v * gR α 0 v ∂μ =
      (∑ k ∈ S, ksq k ^ σ * Real.exp (-(2 * ν * ksq k) * τ)) / α * ∫ v, gR α 0 v ∂μ := by
  rw [show (fun v => stokesMom S ν σ τ v * gR α 0 v) = fun v =>
    (∑ k ∈ S, ksq k ^ σ * Real.exp (-(2 * ν * ksq k) * τ) * modeE k v) * gR α 0 v from rfl,
    integral_weighted_modeE hS h0 μ (by simp [hα0])]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  field_simp
  ring

end Sobolev

/-- The heat moment of the flat spectrum on the lattice ball:
`∑_{k ∈ S_N} |k|^{2σ} e^{−2ν|k|²τ}`. -/
noncomputable def heatBall (ν σ τ : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ ball N, ksq k ^ σ * Real.exp (-(2 * ν * ksq k) * τ)

lemma ball_mono : Monotone fun N : ℕ => insert (0 : Wave) (ball N) := fun a b hab =>
  insert_subset_insert _ fun k hk => by
    rw [mem_ball] at hk ⊢
    exact ⟨hk.1, hk.2.trans hab⟩

/-- **The truncated heat moments converge to the heat moment of `ℤ³`**: for `ν, τ > 0`,
`∑_{k ∈ S_N} |k|^{2σ} e^{−2ν|k|²τ} → M_σ(τ)` as `N → ∞`, whose Mellin transform in `τ` is
`Γ(w)(2ν)^{−w} ∑ r₃(n) n^{−(w−σ)}` (`LatticeEpstein.mellin_heatMoment`). -/
theorem tendsto_heatBall {ν σ τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) :
    Tendsto (fun N => (heatBall ν σ τ N : ℂ)) atTop (𝓝 (LatticeEpstein.heatMoment ν σ τ)) := by
  have hs := (LatticeEpstein.summable_heatMoment (σ := σ) hν hτ).hasSum
  have ht : Tendsto (fun s : Finset Wave => ∑ k ∈ s, LatticeEpstein.momentWeight σ k *
      ((Real.exp (-(2 * ν * normSq k) * τ) : ℝ) : ℂ)) atTop
      (𝓝 (LatticeEpstein.heatMoment ν σ τ)) := hs
  have hcov : ∀ k : Wave, ∃ N, k ∈ insert 0 (ball N) := fun k => by
    refine ⟨normSq k, ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_ball.2 ⟨Nat.pos_of_ne_zero fun h => hk ?_, le_rfl⟩)
      exact LatticeEpstein.normSq_eq_zero_iff.1 h
  refine (ht.comp (tendsto_atTop_finset_of_monotone ball_mono hcov)).congr fun N => ?_
  rw [Function.comp_apply, sum_insert (zero_notMem_ball N), heatBall]
  have h00 : LatticeEpstein.momentWeight σ 0 = 0 := by
    simp [LatticeEpstein.momentWeight, normSq]
  rw [h00, zero_mul, zero_add]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  have hk0 : normSq k ≠ 0 := (Nat.pos_iff_ne_zero.1 (mem_ball.1 hk).1)
  rw [LatticeEpstein.momentWeight, ite_eq_right hk0, ksq_eq_normSq]
  push_cast
  rfl

/-! ### The cumulants on the lattice ball -/

section BallCumulants

open ProbabilityTheory

variable {N : ℕ} (μ : Measure (V (ball N))) [μ.IsAddHaarMeasure]

/-- **Helicity cumulants on `S_N` are lattice-point moments**: under the energy-only equilibrium,

  `κ_{2j}(H) = (2j − 1)! · α^{−2j} · ∑_{n=1}^N r₃(n) nʲ`   (`j ≥ 1`),

and the odd cumulants vanish (`cumulant_hel_odd`). -/
theorem cumulant_hel_ball {α : ℝ} (hα0 : 0 < α) (j : ℕ) :
    iteratedDeriv (2 * (j + 1)) (cgf hel (gibbsP μ α)) 0 =
      (2 * j + 1).factorial * (∑ n ∈ Icc 1 N, (r3 n : ℝ) * (n : ℝ) ^ (j + 1)) /
        α ^ (2 * (j + 1)) := by
  rw [cumulant_hel_even (negStable_ball N) (zero_notMem_ball N) μ hα0, mom_ball]

/-- **Helicity fluctuations on `S_N`**: `E[H²] = α^{−2} ∑_{n=1}^N n r₃(n)`. -/
theorem integral_hel_sq_ball {α : ℝ} (hα0 : 0 < α) :
    ∫ w, hel w ^ 2 ∂(gibbsP μ α) = (∑ n ∈ Icc 1 N, (r3 n : ℝ) * n) / α ^ 2 := by
  rw [integral_hel_sq (negStable_ball N) (zero_notMem_ball N) μ hα0, mom_ball]
  simp only [pow_one]

end BallCumulants

end TauTrack.S73.FreeEnergy
