module

public import TauTrack.BSDLadder.Rank389Factor
public import TauTrack.BSDLadder.Rank389Integrals
public import TauTrack.S52.Analytic389
import all Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import all Mathlib.Analysis.BoxIntegral.Basic
import all Mathlib.Analysis.MellinTransform
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.L1
import all Mathlib.MeasureTheory.VectorMeasure.Integral
import all Mathlib.NumberTheory.Chebyshev
import all Mathlib.NumberTheory.Cyclotomic.Basic
import all Mathlib.Probability.Kernel.Disintegration.CDFToKernel
import all TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import all TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.BSDLadder.Rank37Derivative
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# `Λ″(1) = 2 Σ aₙ K(n x)` for a newform of level 389 with root number `+1`

Let `f` be a newform of level 389, weight 2 and trivial nebentypus with `a₃₈₉ = 1`, let
`ψ(t) = f(it/√389)` and `Λ(s) = ∫₀^∞ t^{s−1} ψ(t) dt` (TauCeti's `frickeCompletedL f 389`).
Nothing else about `f` is assumed in the first two sections.

* `frickeSign_eq_neg_one`: TauCeti's bad-prime formula `a_p = −ε_p` (weight 2) at `p = 389` gives
  **Fricke sign `−1`**, so `slash_fricke`: `f ∣₂ W₃₈₉ = −f`, and `psi_inv`: **`ψ(1/t) = t² ψ(t)`**.
* `hasDerivAt_mellin_psi`, `hasDerivAt_mellin_log_smul_psi`, `deriv_deriv_Λ_eq_mellin`:
  differentiating the Mellin transform twice under the integral,
  **`Λ″(1) = ∫₀^∞ log² t · ψ(t) dt`**; `deriv_deriv_Λ_eq_integral`: folding `(0, 1]` onto
  `[1, ∞)` by `t ↦ 1/t`, **`Λ″(1) = 2 ∫₁^∞ log² t · ψ(t) dt`**.
* `integral_log_sq_smul_psi`, `deriv_deriv_Λ_eq_series`: if the coefficients are real numbers
  `cₙ` with `|cₙ| ≤ n²`, then term by term **`Λ″(1) = 2 Σ cₙ K(n x)`**, `x = 2π/√389` and
  `K(y) = ∫₁^∞ log² t e^{−yt} dt` (`Rank389Integrals.lean`).
* `analyticOrderAt_eq_two_of_series`, `analyticRank_eq_two_of_series`: with S52's order at least
  two (`a₂ = −2`: a modular symbols certificate), **`Σ cₙ K(n x) ≠ 0` gives analytic rank exactly
  two**; `deriv_deriv_L_eq_series`: **`L″(f, 1) = 2x Σ cₙ K(n x)`** (`Rank389Factor.lean`).

The second-derivative series is the rank-two case of J. Buhler, B. Gross, D. Zagier, *On the
conjecture of Birch and Swinnerton-Dyer for an elliptic curve of rank 3*, Math. Comp. 44 (1985),
and of J. Cremona, *Algorithms for modular elliptic curves*, §2.13 (there with the functions `G_r`).

Lane D of the 8 Dec 2026 push (round 2).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real MeasureTheory Set Filter Topology Asymptotics
open TauCeti HeckeRing.GL2 CongruenceSubgroup
open scoped ModularForm

noncomputable section

namespace TauTrack.BSDLadder.Rank389

open TauTrack.BSDLadder.Rank37 (continuousOn_resToImagAxis)

/-- The level `389` as a positive natural number. -/
abbrev N389 : ℕ+ := (389 : ℕ).toPNat (NeZero.pos 389)

/-- `x = 2π/√389`. -/
def x389 : ℝ := 2 * π / Real.sqrt 389

theorem sqrt389_pos : 0 < Real.sqrt (389 : ℕ) := Real.sqrt_pos.2 (by norm_num)

theorem x389_pos : 0 < x389 := div_pos (by positivity) (Real.sqrt_pos.2 (by norm_num))

theorem sqrt_natCast_389 : Real.sqrt (389 : ℕ) = Real.sqrt 389 := by norm_num

variable (f : Newform 389 2)

/-- `ψ(t) = f(it/√389)`. -/
def psi (t : ℝ) : ℂ := resToImagAxis (⇑f.toCuspForm) (t / Real.sqrt (389 : ℕ))

theorem frickeCompletedL_eq_mellin :
    CuspForm.frickeCompletedL f.toCuspForm N389 = mellin (psi f) := by rfl

/-! ### The Fricke sign and the functional equation on the axis -/

variable {f}

/-- **`a₃₈₉ = 1` forces the Fricke sign `−1`** (TauCeti's `a_p = −ε_p (√p)^{k−2}`). -/
theorem frickeSign_eq_neg_one (hχ : f.χ = 1) (ha : (qExpansion 1 f.toCuspForm).coeff 389 = 1) :
    f.frickeSign hχ = -1 := by
  have hpsq : ¬ 389 ^ 2 ∣ 389 := by norm_num
  have h := f.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul hχ
    (by norm_num : Nat.Prime 389) dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one, f.atkinLehnerSign_self hχ, ha] at h
  linear_combination h

/-- With Fricke sign `−1`, **`f ∣₂ W₃₈₉ = −f`**. -/
theorem slash_fricke (hχ : f.χ = 1) (hε : f.frickeSign hχ = -1) :
    (⇑f.toCuspForm ∣[(2 : ℤ)] frickeGL ℝ 389) = -⇑f.toCuspForm := by
  have h := coe_normalizedFrickeOperatorCusp (N := 389) 2 f.toCuspForm
  rw [f.normalizedFrickeOperatorCusp_eq_frickeSign_smul hχ, hε, atkinLehnerNormalizer_def,
    sub_self, zpow_zero, one_smul] at h
  rw [← h]
  funext τ
  simp

theorem resToImagAxis_neg (F : ℍ → ℂ) (t : ℝ) : resToImagAxis (-F) t = -resToImagAxis F t := by
  unfold resToImagAxis
  split_ifs <;> simp

/-- **`ψ(1/t) = t² ψ(t)`** for `t > 0`. -/
theorem psi_inv (hχ : f.χ = 1) (hε : f.frickeSign hχ = -1) {t : ℝ} (ht : 0 < t) :
    psi f t⁻¹ = (t : ℂ) ^ 2 * psi f t := by
  have h := UpperHalfPlane.resToImagAxis_slash_frickeGL (N := 389) (k := 2)
    (⇑f.toCuspForm) (t := t)
  rw [slash_fricke hχ hε, resToImagAxis_neg] at h
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [psi]
  rw [one_div, sub_self, zpow_zero, one_mul, zpow_neg, zpow_neg, zpow_two, zpow_two,
    Complex.I_mul_I] at h
  generalize resToImagAxis (⇑f.toCuspForm) (t⁻¹ / Real.sqrt (389 : ℕ)) = A at h ⊢
  generalize resToImagAxis (⇑f.toCuspForm) (t / Real.sqrt (389 : ℕ)) = B at h ⊢
  field_simp at h
  linear_combination h

/-! ### Continuity and growth of `ψ` -/

variable (f)

theorem psi_eq_of_pos {t : ℝ} (ht : 0 < t) :
    psi f t = (ModularForm.weakFEPair (by norm_num : (0 : ℤ) < 2) f.toCuspForm).f
      (t / Real.sqrt (389 : ℕ)) := by
  have ht' : 0 < t / Real.sqrt (389 : ℕ) := div_pos ht sqrt389_pos
  rw [psi, resToImagAxis_of_pos _ ht', ModularForm.weakFEPair_f,
    ofComplex_apply_of_im_pos (by simpa using ht')]

theorem continuousOn_psi : ContinuousOn (psi f) (Ioi 0) := by
  have hs : ContinuousOn (fun t : ℝ ↦ t / Real.sqrt (389 : ℕ)) (Ioi 0) := by fun_prop
  exact (continuousOn_resToImagAxis f.toCuspForm).comp hs fun t ht ↦ div_pos ht sqrt389_pos

theorem continuousOn_log_smul_psi : ContinuousOn (fun t ↦ log t • psi f t) (Ioi 0) :=
  (continuousOn_log.mono fun t ht ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ht.out.ne').smul (continuousOn_psi f)

theorem tendsto_div_sqrt389_atTop :
    Tendsto (fun t : ℝ ↦ t / Real.sqrt (389 : ℕ)) atTop atTop :=
  tendsto_id.atTop_div_const sqrt389_pos

theorem tendsto_div_sqrt389_nhdsGT :
    Tendsto (fun t : ℝ ↦ t / Real.sqrt (389 : ℕ)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_id.div_const (Real.sqrt (389 : ℕ))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht sqrt389_pos

/-- Rescaling `t ↦ t/√389` does not change `O(t^r)`. -/
theorem rpow_div_sqrt389_isBigO (l : Filter ℝ) (hl : ∀ᶠ t in l, 0 < t) (r : ℝ) :
    (fun t : ℝ ↦ (t / Real.sqrt (389 : ℕ)) ^ r) =O[l] (· ^ r) := by
  refine ((isBigO_refl (· ^ r) l).const_mul_left ((Real.sqrt (389 : ℕ)) ^ r)⁻¹).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hl] with t ht
  rw [Real.div_rpow ht.le sqrt389_pos.le, div_eq_inv_mul]

theorem psi_isBigO_atTop (r : ℝ) : psi f =O[atTop] (· ^ r) := by
  have hP := (CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 2) f.toCuspForm).hf_top r
  have h1 := hP.comp_tendsto tendsto_div_sqrt389_atTop
  refine (h1.trans (rpow_div_sqrt389_isBigO atTop (eventually_gt_atTop 0) r)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, psi_eq_of_pos f ht]

theorem psi_isBigO_nhdsGT (r : ℝ) : psi f =O[𝓝[>] 0] (· ^ r) := by
  have hP := (CuspForm.isStrongFEPair (by norm_num : (0 : ℤ) < 2) f.toCuspForm).hf_zero r
  have h1 := hP.comp_tendsto tendsto_div_sqrt389_nhdsGT
  refine (h1.trans (rpow_div_sqrt389_isBigO _ self_mem_nhdsWithin r)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, psi_eq_of_pos f ht]

theorem log_isBigO_atTop : (fun t : ℝ ↦ log t) =O[atTop] (· ^ (1 : ℝ)) := by
  refine Real.isLittleO_log_id_atTop.isBigO.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp

theorem log_isBigO_nhdsGT : (fun t : ℝ ↦ log t) =O[𝓝[>] 0] (· ^ (-1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have h := abs_log_mul_self_lt t ht.1 ht.2.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg_one, abs_inv, abs_of_pos ht.1, one_mul,
    inv_eq_one_div, le_div_iff₀ ht.1]
  rw [abs_mul, abs_of_pos ht.1] at h
  linarith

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
    HasDerivAt (mellin (psi f)) (mellin (fun t ↦ log t • psi f t) s) s :=
  (mellin_hasDerivAt_of_isBigO_rpow (a := 4) (b := -2)
    ((continuousOn_psi f).locallyIntegrableOn measurableSet_Ioi) (psi_isBigO_atTop f (-4)) h2
    (by simpa using psi_isBigO_nhdsGT f 2) h1).2

theorem log_smul_psi_isBigO_atTop :
    (fun t ↦ log t • psi f t) =O[atTop] (· ^ (-(3 : ℝ))) := by
  have h := log_smul_isBigO (eventually_gt_atTop 0) log_isBigO_atTop (psi_isBigO_atTop f (-4))
  rwa [show (1 : ℝ) + -4 = -3 by norm_num] at h

theorem log_smul_psi_isBigO_nhdsGT :
    (fun t ↦ log t • psi f t) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
  have h := log_smul_isBigO self_mem_nhdsWithin log_isBigO_nhdsGT (psi_isBigO_nhdsGT f 2)
  rwa [show (-1 : ℝ) + 2 = -(-1) by norm_num] at h

/-- **Mellin differentiation, twice**, at `s = 1`. -/
theorem hasDerivAt_mellin_log_smul_psi :
    MellinConvergent (fun t ↦ log t • (log t • psi f t)) 1 ∧
      HasDerivAt (mellin (fun t ↦ log t • psi f t))
        (mellin (fun t ↦ log t • (log t • psi f t)) 1) 1 :=
  mellin_hasDerivAt_of_isBigO_rpow (a := 3) (b := -1)
    ((continuousOn_log_smul_psi f).locallyIntegrableOn measurableSet_Ioi)
    (log_smul_psi_isBigO_atTop f) (by norm_num) (log_smul_psi_isBigO_nhdsGT f) (by norm_num)

theorem deriv_mellin_psi_eventuallyEq :
    deriv (mellin (psi f)) =ᶠ[𝓝 1] mellin (fun t ↦ log t • psi f t) := by
  have hU : {s : ℂ | -2 < s.re} ∩ {s : ℂ | s.re < 4} ∈ 𝓝 (1 : ℂ) := by
    refine IsOpen.mem_nhds ?_ ⟨by norm_num, by norm_num⟩
    exact (isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (-2 : ℝ))
      Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re (continuous_const : Continuous fun _ : ℂ ↦ (4 : ℝ)))
  filter_upwards [hU] with s hs
  exact (hasDerivAt_mellin_psi f hs.1 hs.2).deriv

/-- **`Λ″(1) = ∫₀^∞ log² t · ψ(t) dt`** (as a Mellin transform at `s = 1`). -/
theorem deriv_deriv_Λ_eq_mellin :
    deriv (deriv (CuspForm.frickeCompletedL f.toCuspForm N389)) 1 =
      mellin (fun t ↦ log t • (log t • psi f t)) 1 := by
  rw [frickeCompletedL_eq_mellin, (deriv_mellin_psi_eventuallyEq f).deriv_eq,
    (hasDerivAt_mellin_log_smul_psi f).2.deriv]

theorem integrableOn_log_sq_smul_psi :
    IntegrableOn (fun t : ℝ ↦ log t • (log t • psi f t)) (Ioi 0) := by
  refine (hasDerivAt_mellin_log_smul_psi f).1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp

variable {f}

/-- Folding `(0, 1]` onto `[1, ∞)`: `∫₀¹ log² t · ψ(t) dt = ∫₁^∞ log² t · ψ(t) dt`. -/
theorem integral_Ioc_log_sq_smul_psi (hχ : f.χ = 1) (hε : f.frickeSign hχ = -1) :
    ∫ t in Ioc (0 : ℝ) 1, log t • (log t • psi f t) =
      ∫ t in Ioi (1 : ℝ), log t • (log t • psi f t) := by
  have himg : (fun x : ℝ ↦ x⁻¹) '' Ioi 1 = Ioo 0 1 := by
    rw [Set.image_inv_eq_inv, Set.inv_Ioi₀ one_pos, inv_one]
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(x ^ 2)⁻¹) (Ioi 1) x :=
    fun x hx ↦ (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x⁻¹) (Ioi 1) := fun x _ y _ h ↦ inv_injective h
  rw [integral_Ioc_eq_integral_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
  rw [psi_inv hχ hε hu0, Real.log_inv, abs_neg, abs_of_pos (by positivity)]
  simp only [Complex.real_smul]
  push_cast
  field_simp

variable (f) in
/-- **`Λ″(1) = 2 ∫₁^∞ log² t · ψ(t) dt`.** -/
theorem deriv_deriv_Λ_eq_integral (hχ : f.χ = 1) (hε : f.frickeSign hχ = -1) :
    deriv (deriv (CuspForm.frickeCompletedL f.toCuspForm N389)) 1 =
      2 * ∫ t in Ioi (1 : ℝ), log t • (log t • psi f t) := by
  have hint := integrableOn_log_sq_smul_psi f
  rw [deriv_deriv_Λ_eq_mellin, mellin]
  have h1 : ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ ((1 : ℂ) - 1)) • (log t • (log t • psi f t)) =
      ∫ t in Ioi (0 : ℝ), log t • (log t • psi f t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  rw [h1, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_Ioc_log_sq_smul_psi hχ hε, ← two_mul]

/-! ### The `q`-series on the axis and term-by-term integration -/

/-- `q^m = e^{−m x t}` at `τ = it/√389`, `x = 2π/√389`. -/
theorem qParam_pow_eq (t : ℝ) (m : ℕ) :
    Function.Periodic.qParam 1 (Complex.I * ((t / Real.sqrt (389 : ℕ) : ℝ) : ℂ)) ^ m =
      ((Real.exp (-(m * x389) * t) : ℝ) : ℂ) := by
  have hs : (Real.sqrt 389 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 389)).ne'
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul, Complex.ofReal_exp, x389,
    sqrt_natCast_389]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

variable {c : ℕ → ℝ}

/-- **`ψ(t) = Σ cₘ e^{−m x t}`** for `t > 0`, when the coefficients are the real numbers `cₘ`. -/
theorem hasSum_psi (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ)) {t : ℝ}
    (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ ((c m * Real.exp (-(m * x389) * t) : ℝ) : ℂ)) (psi f t) := by
  have ht' : 0 < t / Real.sqrt (389 : ℕ) := div_pos ht sqrt389_pos
  have h := ModularForm.hasSum_qExpansion (f := f.toCuspForm) one_pos
    (one_mem_strictPeriods_Gamma1_map 389)
    ⟨Complex.I * ((t / Real.sqrt (389 : ℕ) : ℝ) : ℂ), by simpa using ht'⟩
  rw [psi, resToImagAxis_of_pos _ ht']
  convert h using 1
  funext m
  rw [hc, UpperHalfPlane.coe_mk, qParam_pow_eq t m]
  push_cast
  ring

variable (c) in
/-- The `m`-th term `cₘ log² t e^{−m x t}`. -/
def term (m : ℕ) (t : ℝ) : ℝ := c m * (log t ^ 2 * Real.exp (-(m * x389) * t))

theorem log_sq_smul_psi_eq_tsum (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    {t : ℝ} (ht : 0 < t) :
    log t • (log t • psi f t) = ∑' m, ((term c m t : ℝ) : ℂ) := by
  rw [Complex.real_smul, Complex.real_smul,
    ← (((hasSum_psi hc ht).mul_left (log t : ℂ)).mul_left (log t : ℂ)).tsum_eq]
  congr 1
  funext m
  simp only [term]
  push_cast
  ring

theorem c_zero_of_bound (hb : ∀ m, |c m| ≤ (m : ℝ) ^ 2) : c 0 = 0 := by
  have h := hb 0
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  exact abs_nonpos_iff.1 h

theorem integrableOn_term (hb : ∀ m, |c m| ≤ (m : ℝ) ^ 2) (m : ℕ) :
    IntegrableOn (term c m) (Ioi 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : term c 0 = 0 := by
      funext t
      simp [term, c_zero_of_bound hb]
    rw [h0]
    exact integrableOn_zero
  · exact (integrableOn_K (mul_pos (Nat.cast_pos.2 hm) x389_pos)).const_mul (c m)

theorem integral_term (m : ℕ) : ∫ t in Ioi (1 : ℝ), term c m t = c m * K (m * x389) := by
  simp only [term]
  rw [integral_const_mul, K]

theorem integral_norm_term (m : ℕ) :
    ∫ t in Ioi (1 : ℝ), ‖((term c m t : ℝ) : ℂ)‖ = |c m| * K (m * x389) := by
  rw [K, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, term, abs_mul,
    abs_of_nonneg (log_sq_mul_exp_nonneg _ _)]

/-- **`|cₘ| K(m x) ≤ (2/x³) e^{−m x}`**, from `|cₘ| ≤ m²` and `K(y) ≤ 2e^{−y}/y³`. -/
theorem abs_c_mul_K_le (hb : ∀ m, |c m| ≤ (m : ℝ) ^ 2) (m : ℕ) :
    |c m| * K (m * x389) ≤ 2 / x389 ^ 3 * Real.exp (-x389) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [c_zero_of_bound hb, abs_zero, zero_mul, pow_zero, mul_one]
    exact div_nonneg (by norm_num) (pow_nonneg x389_pos.le 3)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy : 0 < (m : ℝ) * x389 := mul_pos (by linarith) x389_pos
  have hx := x389_pos
  have he : Real.exp (-x389) ^ m = Real.exp (-(m * x389)) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [he]
  calc |c m| * K (m * x389) ≤ (m : ℝ) ^ 2 * (2 * Real.exp (-(m * x389)) / (m * x389) ^ 3) :=
        mul_le_mul (hb m) (K_le_crude hy) (K_nonneg _) (by positivity)
    _ = 2 / x389 ^ 3 * Real.exp (-(m * x389)) / m := by
        field_simp
    _ ≤ 2 / x389 ^ 3 * Real.exp (-(m * x389)) := div_le_self (by positivity) hm1

theorem summable_geom_bound :
    Summable fun m : ℕ ↦ 2 / x389 ^ 3 * Real.exp (-x389) ^ m :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    ((Real.exp_lt_exp.2 (neg_neg_of_pos x389_pos)).trans_eq Real.exp_zero)).mul_left _

/-- The terms `cₘ K(m x)` are absolutely summable. -/
theorem summable_c_mul_K (hb : ∀ m, |c m| ≤ (m : ℝ) ^ 2) :
    Summable fun m : ℕ ↦ c m * K (m * x389) :=
  summable_geom_bound.of_norm_bounded fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K_nonneg _)]
    exact abs_c_mul_K_le hb m

/-- **Term-by-term integration**: `∫₁^∞ log² t · ψ(t) dt = Σ cₘ K(m x)`. -/
theorem integral_log_sq_smul_psi (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    (hb : ∀ m, |c m| ≤ (m : ℝ) ^ 2) :
    ∫ t in Ioi (1 : ℝ), log t • (log t • psi f t) =
      ((∑' m : ℕ, c m * K (m * x389) : ℝ) : ℂ) := by
  have hF : ∀ m : ℕ, Integrable (fun t ↦ ((term c m t : ℝ) : ℂ)) (volume.restrict (Ioi 1)) :=
    fun m ↦ (integrableOn_term hb m).ofReal
  have hsum : Summable fun m : ℕ ↦ ∫ t in Ioi (1 : ℝ), ‖((term c m t : ℝ) : ℂ)‖ := by
    simp only [integral_norm_term]
    exact Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (K_nonneg _))
      (abs_c_mul_K_le hb) summable_geom_bound
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht ↦ log_sq_smul_psi_eq_tsum hc (zero_lt_one.trans ht)),
    ← integral_tsum_of_summable_integral_norm hF hsum, Complex.ofReal_tsum]
  congr 1
  funext m
  rw [integral_complex_ofReal, integral_term]

/-- **`Λ″(1) = 2 Σ cₘ K(m x)`.** -/
theorem deriv_deriv_Λ_eq_series (hχ : f.χ = 1) (hε : f.frickeSign hχ = -1)
    (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    (hb : ∀ m, |c m| ≤ (m : ℝ) ^ 2) :
    deriv (deriv (CuspForm.frickeCompletedL f.toCuspForm N389)) 1 =
      2 * ((∑' m : ℕ, c m * K (m * x389) : ℝ) : ℂ) := by
  rw [deriv_deriv_Λ_eq_integral f hχ hε, integral_log_sq_smul_psi hc hb]

/-! ### Order exactly two -/

/-- S52's order at least two, read as an order of `L` in `ℕ∞`. -/
theorem two_le_analyticOrderAt_L (hχ : f.χ = 1) (ha2 : (qExpansion 1 f.toCuspForm).coeff 2 = -2)
    (ha : (qExpansion 1 f.toCuspForm).coeff 389 = 1) :
    2 ≤ analyticOrderAt (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm) 1 := by
  have h := TauTrack.S52.two_le_analyticRank f hχ ha2 ha
  rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num, analyticOrderNatAt] at h
  rcases ENat.ne_top_iff_exists.1 (fun ht ↦ by rw [ht] at h; simp at h :
    analyticOrderAt (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm) 1 ≠ ⊤)
    with ⟨n, hn⟩
  rw [← hn] at h ⊢
  simp only [ENat.toNat_natCast] at h
  exact_mod_cast h

/-- **Order exactly two at the centre**, given that the series `Σ cₘ K(m x)` is not zero. -/
theorem analyticOrderAt_eq_two_of_series (hχ : f.χ = 1)
    (ha2 : (qExpansion 1 f.toCuspForm).coeff 2 = -2)
    (ha : (qExpansion 1 f.toCuspForm).coeff 389 = 1)
    (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    (hb : ∀ m, |c m| ≤ (m : ℝ) ^ 2) (hS : ∑' m : ℕ, c m * K (m * x389) ≠ 0) :
    analyticOrderAt (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm) 1 = 2 := by
  have hε := frickeSign_eq_neg_one hχ ha
  rw [← CuspForm.analyticOrderAt_frickeCompletedL_eq_L _ N389 _ (by norm_num)]
  refine analyticOrderAt_eq_two_of_deriv_deriv_ne_zero
    ((CuspForm.differentiable_frickeCompletedL _ _).analyticAt 1) ?_ ?_
  · rw [CuspForm.analyticOrderAt_frickeCompletedL_eq_L _ N389 (by norm_num : (0 : ℤ) < 2)
      (by norm_num)]
    exact two_le_analyticOrderAt_L hχ ha2 ha
  · rw [deriv_deriv_Λ_eq_series hχ hε hc hb]
    exact mul_ne_zero two_ne_zero (by exact_mod_cast hS)

/-- **Analytic rank exactly two**, given that the series `Σ cₘ K(m x)` is not zero. -/
theorem analyticRank_eq_two_of_series (hχ : f.χ = 1)
    (ha2 : (qExpansion 1 f.toCuspForm).coeff 2 = -2)
    (ha : (qExpansion 1 f.toCuspForm).coeff 389 = 1)
    (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    (hb : ∀ m, |c m| ≤ (m : ℝ) ^ 2) (hS : ∑' m : ℕ, c m * K (m * x389) ≠ 0) :
    f.analyticRank (by norm_num : (0 : ℤ) < 2) = 2 := by
  rw [Newform.analyticRank_def, show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num, analyticOrderNatAt,
    analyticOrderAt_eq_two_of_series hχ ha2 ha hc hb hS]
  rfl

/-- **`L″(f, 1) = 2x Σ cₘ K(m x)`** with `x = 2π/√389` (`L` vanishes to order at least two at the
centre, so `L″(1) = (2π/√389) Λ″(1)`). -/
theorem deriv_deriv_L_eq_series (hχ : f.χ = 1) (ha2 : (qExpansion 1 f.toCuspForm).coeff 2 = -2)
    (ha : (qExpansion 1 f.toCuspForm).coeff 389 = 1)
    (hc : ∀ m, (qExpansion 1 f.toCuspForm).coeff m = (c m : ℂ))
    (hb : ∀ m, |c m| ≤ (m : ℝ) ^ 2) :
    deriv (deriv (ModularForm.L (by norm_num : (0 : ℤ) < 2) f.toCuspForm)) 1 =
      ((2 * x389 * ∑' m : ℕ, c m * K (m * x389) : ℝ) : ℂ) := by
  have hε := frickeSign_eq_neg_one hχ ha
  have h2 : 2 ≤ analyticOrderAt (CuspForm.frickeCompletedL f.toCuspForm N389) 1 := by
    rw [CuspForm.analyticOrderAt_frickeCompletedL_eq_L _ N389 (by norm_num : (0 : ℤ) < 2)
      (by norm_num)]
    exact two_le_analyticOrderAt_L hχ ha2 ha
  have hA := (CuspForm.differentiable_frickeCompletedL f.toCuspForm N389).analyticAt (1 : ℂ)
  have h0 : CuspForm.frickeCompletedL f.toCuspForm N389 1 = 0 := by
    by_contra h
    rw [hA.analyticOrderAt_eq_zero.2 h] at h2
    exact absurd h2 (by norm_num)
  have e1 := hA.analyticOrderAt_deriv_add_one
  simp only [h0, sub_zero] at e1
  have h1 : deriv (CuspForm.frickeCompletedL f.toCuspForm N389) 1 = 0 := by
    by_contra h
    rw [hA.deriv.analyticOrderAt_eq_zero.2 h, zero_add] at e1
    rw [← e1] at h2
    exact absurd h2 (by norm_num)
  rw [deriv_deriv_L_one_of_eq_zero f.toCuspForm N389 (by norm_num) h0 h1,
    deriv_deriv_Λ_eq_series hχ hε hc hb, levelFactor_one (by norm_num),
    show ((N389 : ℕ) : ℝ) = (389 : ℕ) from rfl, sqrt_natCast_389,
    show 2 * π / Real.sqrt 389 = x389 from rfl]
  push_cast
  ring

end TauTrack.BSDLadder.Rank389
