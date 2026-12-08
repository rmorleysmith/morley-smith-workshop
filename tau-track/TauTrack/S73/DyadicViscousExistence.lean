import TauTrack.S73.DyadicExistence
import TauTrack.S73.DyadicViscous

/-!
# The viscous dyadic model: existence by Duhamel's formula, and blow-up (S73 F2, §17)

S73-PLAN §9.2, §16.3 (a) and §17. `DyadicViscous.lifespan_le_visc` bounds the lifespan of any
regular solution of the viscous dyadic model

  `a_j' = λ^{j−1} a_{j−1}² − λ^j a_j a_{j+1} − ν κ^j a_j`

with large data when `qκ² < λ`. Here solutions are constructed, so that the bound becomes a
blow-up theorem. In the variables `b_j = λ^j a_j` the model reads `b_j' = Φ(b)_j − ν κ^j b_j`,
with the quadratic field `Φ` of `DyadicExistence`. The dissipation `ν κ^j` is unbounded on
`ℕ →ᵇ ℝ`, so Picard–Lindelöf does not apply; but it is diagonal, so each mode is solved by
Duhamel's formula

  `b_j(t) = e^{−νκ^j t} b_j(0) + ∫_0^t e^{−νκ^j (t − s)} Φ(b(s))_j ds,`

whose kernels are at most `1` for `ν, κ ≥ 0`: the dissipation only helps.

* `duh`, `hasDerivAt_duh`, `abs_duh_le`, `abs_duh_sub_le`: Duhamel's formula for one mode.
* `Path`: bounded sequences of bounded continuous functions of time, `ℕ →ᵇ (ℝ →ᵇ ℝ)`, a
  complete space with the norm `sup_j sup_t |y_j(t)|`. (The heat semigroup `e^{−νκ^j t}` is not
  strongly continuous on `ℕ →ᵇ ℝ`, so paths are continuous mode by mode, not in norm.)
* `duhMap`, `dist_duhMap_le`: the Duhamel map on paths (with the cut-off field `Φ ∘ clamp` and
  time clamped to `[0, T]`) is Lipschitz with constant `T · 2 C R`.
* `exists_localV`: **local existence** by Banach's fixed point theorem: data of norm `≤ R` give a
  solution on `[0, ε_V(R)]`, `ε_V(R) = 1/(8 C R)`, of norm `≤ 2R`, continuous in each mode.
* `abs_sub_le_solV`: **Lipschitz dependence on the data** among solutions of size `≤ M` on
  `[a, b]`, with constant `2^⌈(b − a)(4CM + 2)⌉`: in each mode
  `(e^{νκ^j t}(y_j − z_j))' = e^{νκ^j t}(Φ(y) − Φ(z))_j`, and the mean value theorem at most
  doubles the difference on steps of length `1/(4CM + 2)`; `eqOn_solV`: **uniqueness**.
* `ReachV`, `TmaxV`, `add_mem_reachV`: the maximal time and **continuation**: a solution that
  stays of norm `≤ M` on `[0, T)` extends past `T`, by `ε_V(M + 1)/2`.
* `lifespan_le_solV`: `lifespan_le_visc` for these solutions. The viscous model is not backward
  solvable, so the solution is shifted by `t₁ > 0` and `t₁ → 0⁺`.
* `blowupV`: **blow-up for the viscous dyadic model with large data in Katz–Pavlović's range**:
  `qκ² < λ` (with `q = λ^β`, `κ = λ^{2α}`: `β + 4α < 1`, so `α < 1/4`), `H(0) = ∑ q^j a_j(0)`
  with `ν²/((q − 1)(1 − qκ²/λ)) < (q − 1)(1 − q/λ) H(0)²/2`. Then
  `0 < Tmax ≤ 4/((q − 1)(1 − q/λ) H(0))`, solutions exist up to `Tmax`, and the norm is
  unbounded as `t → Tmax`.
* `blowupV_unit`: a witness: `λ = 4`, `κ = 3/2`, `ν = 1/10`, one excited shell; `Tmax ≤ 64/5`.

Classical: blow-up for the viscous dyadic model is due to Katz and Pavlović (Trans. AMS 357,
2005) for `α < 1/4`, and Cheskidov (Trans. AMS 360, 2008) for `α < 1/3`; local well-posedness
by Duhamel's formula (the mild formulation) is the standard semigroup argument, as in Kato's and
Fujita–Kato's treatment of Navier–Stokes. The estimate here reaches `α < 1/4`, not `1/3`.
-/

open Filter Topology Set
open scoped BoundedContinuousFunction NNReal

namespace TauTrack.S73.DyadicViscousExistence

open DyadicBlowup DyadicExistence DyadicViscous

variable {lam ν κ : ℝ}

/-! ### Duhamel's formula for one mode -/

/-- Duhamel's formula for `x' = −μ x + g(t)`, `x(0) = x₀`. -/
noncomputable def duh (μ x₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(μ * t)) * (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * g s)

section Duhamel

variable {μ x₀ : ℝ} {g h : ℝ → ℝ}

lemma duh_zero : duh μ x₀ g 0 = x₀ := by simp [duh]

lemma continuous_expMul (hg : Continuous g) : Continuous fun s => Real.exp (μ * s) * g s :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg

lemma hasDerivAt_duh (hg : Continuous g) (t : ℝ) :
    HasDerivAt (duh μ x₀ g) (-μ * duh μ x₀ g t + g t) t := by
  have h1 : HasDerivAt (fun t => Real.exp (-(μ * t))) (Real.exp (-(μ * t)) * (-μ)) t := by
    simpa using (((hasDerivAt_id' t).const_mul μ).neg).exp
  have h2 : HasDerivAt (fun t => x₀ + ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * g s)
      (Real.exp (μ * t) * g t) t :=
    ((continuous_expMul hg).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀
  have h3 : HasDerivAt (duh μ x₀ g) (Real.exp (-(μ * t)) * (-μ) *
      (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * g s) +
      Real.exp (-(μ * t)) * (Real.exp (μ * t) * g t)) t := h1.mul h2
  have e : Real.exp (-(μ * t)) * Real.exp (μ * t) = 1 := by
    rw [← Real.exp_add]; simp
  convert h3 using 1
  simp only [duh]
  linear_combination (-(g t)) * e

lemma continuous_duh (hg : Continuous g) : Continuous (duh μ x₀ g) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_duh hg t).continuousAt

lemma duh_eq (t : ℝ) : duh μ x₀ g t =
    Real.exp (-(μ * t)) * x₀ + ∫ s in (0 : ℝ)..t, Real.exp (μ * (s - t)) * g s := by
  have e : (fun s => Real.exp (-(μ * t)) * (Real.exp (μ * s) * g s)) =
      fun s => Real.exp (μ * (s - t)) * g s := by
    funext s
    rw [← mul_assoc, ← Real.exp_add, show -(μ * t) + μ * s = μ * (s - t) by ring]
  rw [duh, mul_add, ← intervalIntegral.integral_const_mul, e]

/-- `|x(t)| ≤ |x₀| + t sup |g|`: the kernels `e^{−μ(t−s)}` are at most `1`. -/
lemma abs_duh_le (hμ : 0 ≤ μ) {t G : ℝ} (ht : 0 ≤ t) (hG : ∀ s ∈ Icc 0 t, |g s| ≤ G) :
    |duh μ x₀ g t| ≤ |x₀| + t * G := by
  rw [duh_eq]
  have h1 : |Real.exp (-(μ * t)) * x₀| ≤ |x₀| := by
    rw [abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hμ ht)))
  have h2 : ‖∫ s in (0 : ℝ)..t, Real.exp (μ * (s - t)) * g s‖ ≤ G * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le ht] at hs
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans
      (hG s ⟨hs.1.le, hs.2⟩)
    exact mul_nonpos_of_nonneg_of_nonpos hμ (by linarith [hs.2])
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht, mul_comm] at h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma duh_sub (hg : Continuous g) (hh : Continuous h) (t : ℝ) :
    duh μ x₀ g t - duh μ x₀ h t = duh μ 0 (fun s => g s - h s) t := by
  have e : (fun s => Real.exp (μ * s) * (g s - h s)) =
      fun s => Real.exp (μ * s) * g s - Real.exp (μ * s) * h s :=
    funext fun s => mul_sub _ _ _
  simp only [duh, zero_add]
  rw [← mul_sub, add_sub_add_left_eq_sub, e,
    intervalIntegral.integral_sub ((continuous_expMul (μ := μ) hg).intervalIntegrable _ _)
      ((continuous_expMul (μ := μ) hh).intervalIntegrable _ _)]

lemma abs_duh_sub_le (hμ : 0 ≤ μ) (hg : Continuous g) (hh : Continuous h) {t D : ℝ}
    (ht : 0 ≤ t) (hD : ∀ s ∈ Icc 0 t, |g s - h s| ≤ D) :
    |duh μ x₀ g t - duh μ x₀ h t| ≤ t * D := by
  rw [duh_sub hg hh]
  simpa using abs_duh_le (x₀ := 0) (g := fun s => g s - h s) hμ ht hD

end Duhamel

/-! ### Paths and the Duhamel map -/

/-- Clamping time to `[0, T]`. -/
noncomputable def tc (T t : ℝ) : ℝ := max 0 (min T t)

lemma tc_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : tc T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

lemma tc_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : tc T t = t := by
  rw [tc, min_eq_right ht.2, max_eq_right ht.1]

lemma continuous_tc (T : ℝ) : Continuous (tc T) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Paths of states: bounded sequences of bounded continuous functions of time, with the norm
`sup_j sup_t |y_j(t)|`. -/
abbrev Path := ℕ →ᵇ (ℝ →ᵇ ℝ)

lemma abs_path_le (y : Path) (j : ℕ) (t : ℝ) : |y j t| ≤ ‖y‖ := by
  rw [← Real.norm_eq_abs]
  exact ((y j).norm_coe_le_norm t).trans (y.norm_coe_le_norm j)

lemma abs_path_sub_le (y z : Path) (j : ℕ) (t : ℝ) : |y j t - z j t| ≤ dist y z := by
  rw [← Real.dist_eq]
  exact (BoundedContinuousFunction.dist_coe_le_dist t).trans
    (BoundedContinuousFunction.dist_coe_le_dist j)

lemma continuous_clampF (R : ℝ) : Continuous (clampF R) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma continuous_phiFun {f : ℕ → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) (j : ℕ) :
    Continuous fun s => phiFun lam (fun i => f i s) j := by
  unfold phiFun
  exact Continuous.sub (continuous_if_const _ (fun _ => continuous_const)
    (fun _ => continuous_const.mul ((hf _).pow 2))) ((continuous_const.mul (hf j)).mul (hf _))

/-- The cut-off forcing of mode `j` along a path: `s ↦ Φ(clamp_R y(s))_j`. -/
noncomputable def frc (lam R : ℝ) (y : Path) (j : ℕ) (s : ℝ) : ℝ :=
  phiFun lam (fun i => clampF R (y i s)) j

lemma continuous_frc (lam R : ℝ) (y : Path) (j : ℕ) : Continuous (frc lam R y j) :=
  continuous_phiFun (fun i => (continuous_clampF R).comp (y i).continuous) j

lemma abs_frc_le {R : ℝ} (hR : 0 ≤ R) (y : Path) (j : ℕ) (s : ℝ) :
    |frc lam R y j s| ≤ C lam * R ^ 2 :=
  abs_phiFun_le (fun _ => (abs_clampF_le' R _).trans_eq (abs_of_nonneg hR)) j

lemma abs_frc_sub_le {R : ℝ} (hR : 0 ≤ R) (y z : Path) (j : ℕ) (s : ℝ) :
    |frc lam R y j s - frc lam R z j s| ≤ 2 * C lam * R * dist y z :=
  abs_phiFun_sub_le (fun _ => (abs_clampF_le' R _).trans_eq (abs_of_nonneg hR))
    (fun _ => (abs_clampF_le' R _).trans_eq (abs_of_nonneg hR))
    (fun i => (abs_clampF_sub_le R _ _).trans (abs_path_sub_le y z i s)) j

/-- Hypotheses of the Duhamel map. -/
structure DParams (ν κ R T : ℝ) : Prop where
  nu : 0 ≤ ν
  kappa : 0 ≤ κ
  R_nonneg : 0 ≤ R
  T_nonneg : 0 ≤ T

variable {R T : ℝ}

lemma DParams.mu (hp : DParams ν κ R T) (j : ℕ) : 0 ≤ ν * κ ^ j :=
  mul_nonneg hp.nu (pow_nonneg hp.kappa j)

/-- The bound `‖b₀‖ + T C R²` of the Duhamel map. -/
noncomputable def Bd (lam R T : ℝ) (b₀ : Seq) : ℝ := ‖b₀‖ + T * (C lam * R ^ 2)

lemma Bd_nonneg (hp : DParams ν κ R T) (b₀ : Seq) : 0 ≤ Bd lam R T b₀ := by
  unfold Bd; have := C_nonneg lam; have := hp.T_nonneg; positivity

lemma abs_duhMode_le (hp : DParams ν κ R T) (b₀ : Seq) (y : Path) (j : ℕ) (t : ℝ) :
    |duh (ν * κ ^ j) (b₀ j) (frc lam R y j) (tc T t)| ≤ Bd lam R T b₀ := by
  have hm := tc_mem hp.T_nonneg t
  refine (abs_duh_le (hp.mu j) hm.1 fun s _ => abs_frc_le hp.R_nonneg y j s).trans ?_
  exact add_le_add (abs_le_norm b₀ j)
    (mul_le_mul_of_nonneg_right hm.2 (mul_nonneg (C_nonneg lam) (sq_nonneg R)))

/-- One mode of the Duhamel map: `t ↦ (Duhamel of Φ(clamp_R y)_j)(tc T t)`. -/
noncomputable def duhMode (hp : DParams ν κ R T) (lam : ℝ) (b₀ : Seq) (y : Path) (j : ℕ) :
    ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => duh (ν * κ ^ j) (b₀ j) (frc lam R y j) (tc T t))
    ((continuous_duh (continuous_frc lam R y j)).comp (continuous_tc T))
    (Bd lam R T b₀) fun t => by rw [Real.norm_eq_abs]; exact abs_duhMode_le hp b₀ y j t

/-- **The Duhamel map** on paths. -/
noncomputable def duhMap (hp : DParams ν κ R T) (lam : ℝ) (b₀ : Seq) (y : Path) : Path :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (duhMode hp lam b₀ y) (Bd lam R T b₀)
    fun _ => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (Bd_nonneg hp b₀) _

lemma duhMap_apply (hp : DParams ν κ R T) (b₀ : Seq) (y : Path) (j : ℕ) (t : ℝ) :
    duhMap hp lam b₀ y j t = duh (ν * κ ^ j) (b₀ j) (frc lam R y j) (tc T t) := rfl

/-- The Duhamel map is Lipschitz with constant `T · 2 C R`. -/
lemma dist_duhMap_le (hp : DParams ν κ R T) (b₀ : Seq) (y z : Path) :
    dist (duhMap hp lam b₀ y) (duhMap hp lam b₀ z) ≤ T * (2 * C lam * R) * dist y z := by
  have hC := C_nonneg lam
  have hT := hp.T_nonneg
  have hR := hp.R_nonneg
  have h0 : 0 ≤ T * (2 * C lam * R) * dist y z := by
    have := dist_nonneg (x := y) (y := z); positivity
  refine (BoundedContinuousFunction.dist_le h0).2 fun j => ?_
  refine (BoundedContinuousFunction.dist_le h0).2 fun t => ?_
  rw [Real.dist_eq, duhMap_apply, duhMap_apply]
  have hm := tc_mem hT t
  refine (abs_duh_sub_le (hp.mu j) (continuous_frc lam R y j) (continuous_frc lam R z j) hm.1
    fun s _ => abs_frc_sub_le hR y z j s).trans ?_
  rw [mul_assoc T]
  exact mul_le_mul_of_nonneg_right hm.2 (by have := dist_nonneg (x := y) (y := z); positivity)

/-! ### Local existence -/

/-- The viscous field in the rescaled variables: `Φ(b)_j − ν κ^j b_j`. -/
noncomputable def fieldVB (lam ν κ : ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  phiFun lam b j - ν * κ ^ j * b j

/-- The local existence time of the viscous model, `ε(R)/2 = 1/(8 C R)`. -/
noncomputable def epsV (lam R : ℝ) : ℝ := eps lam R / 2

lemma epsV_pos (hlam : lam ≠ 0) (hR : 0 < R) : 0 < epsV lam R := by
  unfold epsV; have := eps_pos hlam hR; positivity

/-- **Local existence for the viscous dyadic model** (Banach's fixed point theorem for the
Duhamel map): data of norm at most `R` give a solution on `[0, ε_V(R)]`, `ε_V(R) = 1/(8 C R)`,
continuous in each mode and of norm at most `2R`. -/
theorem exists_localV (hlam : lam ≠ 0) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hR : 0 < R) {b₀ : Seq}
    (hb₀ : ‖b₀‖ ≤ R) :
    ∃ y : ℕ → ℝ → ℝ, (∀ j, y j 0 = b₀ j) ∧ (∀ j, Continuous (y j)) ∧
      (∀ j t, |y j t| ≤ 2 * R) ∧
      ∀ j, ∀ t ∈ Ioo 0 (epsV lam R), HasDerivAt (y j) (fieldVB lam ν κ (fun i => y i t) j) t :=
  by
  have hC := C_pos hlam
  set T := epsV lam R with hT_def
  have hT : 0 < T := epsV_pos hlam hR
  have hp : DParams ν κ (2 * R) T := ⟨hν, hκ, by linarith, hT.le⟩
  have hK : T * (2 * C lam * (2 * R)) = 2⁻¹ := by
    rw [hT_def, epsV, eps]; field_simp; ring
  have hB : Bd lam (2 * R) T b₀ ≤ 2 * R := by
    have e : T * (C lam * (2 * R) ^ 2) = R / 2 := by
      rw [hT_def, epsV, eps]; field_simp; ring
    unfold Bd; rw [e]; linarith
  have hlip : LipschitzWith (2⁻¹ : ℝ≥0) (duhMap hp lam b₀) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    have := dist_duhMap_le (lam := lam) hp b₀ y z
    rw [hK] at this
    simpa using this
  have hcon : ContractingWith (2⁻¹ : ℝ≥0) (duhMap hp lam b₀) :=
    ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, hlip⟩
  set y := ContractingWith.fixedPoint (duhMap hp lam b₀) hcon with hy_def
  have hfix : duhMap hp lam b₀ y = y := ContractingWith.fixedPoint_isFixedPt hcon
  have hy : ∀ j t, y j t = duh (ν * κ ^ j) (b₀ j) (frc lam (2 * R) y j) (tc T t) := by
    intro j t
    conv_lhs => rw [← hfix]
    rfl
  have hbd : ∀ j t, |y j t| ≤ 2 * R := fun j t => by
    rw [hy]; exact (abs_duhMode_le hp b₀ y j t).trans hB
  have hfrc : ∀ j s, frc lam (2 * R) y j s = phiFun lam (fun i => y i s) j := by
    intro j s
    unfold frc
    congr 1
    funext i
    exact clampF_of_abs_le (hbd i s)
  refine ⟨fun j t => y j t, fun j => ?_, fun j => (y j).continuous, hbd, fun j t ht => ?_⟩
  · show y j 0 = b₀ j
    rw [hy, tc_of_mem ⟨le_rfl, hT.le⟩, duh_zero]
  · have hev : (fun t => y j t) =ᶠ[𝓝 t] duh (ν * κ ^ j) (b₀ j) (frc lam (2 * R) y j) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hy, tc_of_mem (Ioo_subset_Icc_self hs)]
    have hd := (hasDerivAt_duh (μ := ν * κ ^ j) (x₀ := b₀ j)
      (continuous_frc lam (2 * R) y j) t).congr_of_eventuallyEq hev
    have e1 : duh (ν * κ ^ j) (b₀ j) (frc lam (2 * R) y j) t = y j t := by
      rw [hy, tc_of_mem (Ioo_subset_Icc_self ht)]
    rw [e1, hfrc] at hd
    convert hd using 1
    unfold fieldVB
    ring

/-! ### Uniqueness -/

/-- A solution of the viscous model on `[a, b]` of size at most `M`: continuous modes,
differentiable inside with `b_j' = Φ(b)_j − ν κ^j b_j`. -/
structure SolV (lam ν κ a b M : ℝ) (y : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ j, ContinuousOn (y j) (Icc a b)
  deriv : ∀ j, ∀ t ∈ Ioo a b, HasDerivAt (y j) (fieldVB lam ν κ (fun i => y i t) j) t
  bound : ∀ j, ∀ t ∈ Icc a b, |y j t| ≤ M

variable {a b M : ℝ} {y z : ℕ → ℝ → ℝ}

lemma SolV.mono (h : SolV lam ν κ a b M y) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    SolV lam ν κ a' b' M y where
  cont j := (h.cont j).mono (Icc_subset_Icc ha hb)
  deriv j t ht := h.deriv j t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  bound j t ht := h.bound j t ⟨ha.trans ht.1, ht.2.trans hb⟩

/-- One step of the dependence argument: if the data differ by at most `D₀` and the difference
is at most `B` on `[a, b]`, it is at most `D₀ + (b − a) 2CM B`, by the mean value theorem for
`e^{νκ^j t}(y_j − z_j)`. -/
lemma abs_sub_le_of_solV (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hy : SolV lam ν κ a b M y)
    (hz : SolV lam ν κ a b M z) {D₀ : ℝ} (hD₀ : ∀ j, |y j a - z j a| ≤ D₀) {B : ℝ}
    (hB : ∀ i, ∀ s ∈ Icc a b, |y i s - z i s| ≤ B) (j : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    |y j t - z j t| ≤ D₀ + (b - a) * (2 * C lam * M) * B := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hy.bound 0 t ht)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 t ht)
  have hC := C_nonneg lam
  have hba : 0 ≤ b - a := by linarith [ht.1, ht.2]
  have hR : 0 ≤ (b - a) * (2 * C lam * M) * B := by positivity
  rcases ht.1.eq_or_lt with hat | hat
  · rw [← hat]; linarith [hD₀ j]
  have hμ : 0 ≤ ν * κ ^ j := mul_nonneg hν (pow_nonneg hκ j)
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  obtain ⟨c, hc, hfc⟩ : ∃ c ∈ Ioo a t, Real.exp (ν * κ ^ j * c) *
      (phiFun lam (fun i => y i c) j - phiFun lam (fun i => z i c) j) =
      (Real.exp (ν * κ ^ j * t) * (y j t - z j t) -
        Real.exp (ν * κ ^ j * a) * (y j a - z j a)) / (t - a) :=
    exists_hasDerivAt_eq_slope
      (fun s => Real.exp (ν * κ ^ j * s) * (y j s - z j s))
      (fun s => Real.exp (ν * κ ^ j * s) *
        (phiFun lam (fun i => y i s) j - phiFun lam (fun i => z i s) j)) hat
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((hy.cont j).mono hsub).sub ((hz.cont j).mono hsub)))
      (fun s hs => by
        have hs' : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
        have := ((hasDerivAt_id' s).const_mul (ν * κ ^ j)).exp.mul
          ((hy.deriv j s hs').sub (hz.deriv j s hs'))
        convert this using 1
        simp only [fieldVB, Pi.sub_apply]
        ring)
  have hc' : c ∈ Icc a b := ⟨hc.1.le, hc.2.le.trans ht.2⟩
  have hdiff := abs_phiFun_sub_le (lam := lam) (fun i => hy.bound i c hc')
    (fun i => hz.bound i c hc') (fun i => hB i c hc') j
  have hta : 0 < t - a := sub_pos.2 hat
  have hft : Real.exp (ν * κ ^ j * t) * (y j t - z j t) =
      Real.exp (ν * κ ^ j * a) * (y j a - z j a) + Real.exp (ν * κ ^ j * c) *
        (phiFun lam (fun i => y i c) j - phiFun lam (fun i => z i c) j) * (t - a) := by
    rw [hfc, div_mul_cancel₀ _ hta.ne']; ring
  have hexpc : Real.exp (ν * κ ^ j * c) ≤ Real.exp (ν * κ ^ j * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hc.2.le hμ)
  have hexpa : Real.exp (ν * κ ^ j * a) ≤ Real.exp (ν * κ ^ j * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hat.le hμ)
  have hpos := Real.exp_pos (ν * κ ^ j * t)
  have e1 : Real.exp (ν * κ ^ j * t) * |y j t - z j t| =
      |Real.exp (ν * κ ^ j * t) * (y j t - z j t)| := by
    rw [abs_mul, abs_of_pos hpos]
  have ha : |Real.exp (ν * κ ^ j * a) * (y j a - z j a)| ≤ Real.exp (ν * κ ^ j * t) * D₀ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexpa (hD₀ j) (abs_nonneg _) hpos.le
  have hcb : |Real.exp (ν * κ ^ j * c) *
      (phiFun lam (fun i => y i c) j - phiFun lam (fun i => z i c) j) * (t - a)| ≤
      Real.exp (ν * κ ^ j * t) * (2 * C lam * M * B) * (b - a) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hta]
    exact mul_le_mul (mul_le_mul hexpc hdiff (abs_nonneg _) hpos.le)
      (by linarith [ht.2]) hta.le (by positivity)
  have key : Real.exp (ν * κ ^ j * t) * |y j t - z j t| ≤
      Real.exp (ν * κ ^ j * t) * (D₀ + (b - a) * (2 * C lam * M) * B) := by
    rw [e1, hft]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ Real.exp (ν * κ ^ j * t) * D₀ +
          Real.exp (ν * κ ^ j * t) * (2 * C lam * M * B) * (b - a) := add_le_add ha hcb
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hpos

/-- Dependence on a short interval, `(b − a) 2CM ≤ 1/2`: the difference at most doubles. -/
lemma abs_sub_le_step (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hy : SolV lam ν κ a b M y)
    (hz : SolV lam ν κ a b M z) {D₀ : ℝ} (hD₀ : ∀ j, |y j a - z j a| ≤ D₀)
    (hab : (b - a) * (2 * C lam * M) ≤ 1 / 2) :
    ∀ j, ∀ t ∈ Icc a b, |y j t - z j t| ≤ 2 * D₀ := by
  intro j t ht
  have hM : 0 ≤ M := (abs_nonneg _).trans (hy.bound 0 t ht)
  have hD0 : 0 ≤ D₀ := (abs_nonneg _).trans (hD₀ 0)
  have key : ∀ n : ℕ, ∀ i, ∀ s ∈ Icc a b,
      |y i s - z i s| ≤ 2 * D₀ + (1 / 2) ^ n * (2 * M) := by
    intro n
    induction n with
    | zero =>
      intro i s hs
      calc |y i s - z i s| ≤ |y i s| + |z i s| := DyadicExistence.abs_sub_le' _ _
        _ ≤ M + M := add_le_add (hy.bound i s hs) (hz.bound i s hs)
        _ ≤ _ := by rw [pow_zero, one_mul]; linarith
    | succ n ih =>
      intro i s hs
      refine (abs_sub_le_of_solV hν hκ hy hz hD₀ ih i hs).trans ?_
      have hB : 0 ≤ 2 * D₀ + (1 / 2 : ℝ) ^ n * (2 * M) := by positivity
      have := mul_le_mul_of_nonneg_right hab hB
      calc D₀ + (b - a) * (2 * C lam * M) * (2 * D₀ + (1 / 2) ^ n * (2 * M))
          ≤ D₀ + 1 / 2 * (2 * D₀ + (1 / 2) ^ n * (2 * M)) := by linarith
        _ = 2 * D₀ + (1 / 2) ^ (n + 1) * (2 * M) := by ring
  have hlim : Tendsto (fun n : ℕ => 2 * D₀ + (1 / 2 : ℝ) ^ n * (2 * M)) atTop
      (𝓝 (2 * D₀ + 0 * (2 * M))) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _)
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => key n j t ht

/-- **Lipschitz dependence on the data for the viscous dyadic model**: two solutions on `[a, b]`
of size at most `M` satisfy `|y_j(t) − z_j(t)| ≤ 2^n D₀` whenever `|y_i(a) − z_i(a)| ≤ D₀` for
all `i`, with `n = ⌈(b − a)(4CM + 2)⌉` (steps of length `1/(4CM + 2)`). -/
theorem abs_sub_le_solV (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hy : SolV lam ν κ a b M y)
    (hz : SolV lam ν κ a b M z) {D₀ : ℝ} (hD₀ : ∀ j, |y j a - z j a| ≤ D₀) :
    ∀ j, ∀ t ∈ Icc a b, |y j t - z j t| ≤ 2 ^ ⌈(b - a) * (4 * C lam * M + 2)⌉₊ * D₀ := by
  intro j t ht
  have hM : 0 ≤ M := (abs_nonneg _).trans (hy.bound 0 t ht)
  have hD0 : 0 ≤ D₀ := (abs_nonneg _).trans (hD₀ 0)
  have hC := C_nonneg lam
  set L := 2 * C lam * M + 1 with hL_def
  have hL : 0 < L := by positivity
  set h := 1 / (2 * L) with hh_def
  have hh : 0 < h := by positivity
  have hstep : h * (2 * C lam * M) ≤ 1 / 2 := by
    have e : h * L = 1 / 2 := by rw [hh_def]; field_simp
    have : h * (2 * C lam * M) ≤ h * L := mul_le_mul_of_nonneg_left (by linarith) hh.le
    linarith
  have key : ∀ n : ℕ, ∀ i, ∀ s ∈ Icc a b, s ≤ a + n * h → |y i s - z i s| ≤ 2 ^ n * D₀ := by
    intro n
    induction n with
    | zero =>
      intro i s hs hsn
      have : s = a := le_antisymm (by simpa using hsn) hs.1
      rw [this, pow_zero, one_mul]
      exact hD₀ i
    | succ n ih =>
      intro i s hs hsn
      have h2 : 2 ^ n * D₀ ≤ 2 ^ (n + 1) * D₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) n.le_succ) hD0
      rcases le_or_gt s (a + n * h) with hsc | hsc
      · exact (ih i s hs hsc).trans h2
      · set c := a + n * h with hc_def
        have hac : a ≤ c := by
          have : (0 : ℝ) ≤ n * h := by positivity
          linarith
        have hcb : c ≤ b := hsc.le.trans hs.2
        set d := min b (c + h) with hd_def
        have hdb : d ≤ b := min_le_left _ _
        have hlen : (d - c) * (2 * C lam * M) ≤ 1 / 2 := by
          have : d - c ≤ h := by have := min_le_right b (c + h); linarith
          exact (mul_le_mul_of_nonneg_right this (by positivity)).trans hstep
        have e : ((n + 1 : ℕ) : ℝ) * h = n * h + h := by push_cast; ring
        have hsd : s ≤ d := le_min hs.2 (by rw [e] at hsn; linarith)
        have := abs_sub_le_step hν hκ (hy.mono hac hdb) (hz.mono hac hdb)
          (fun k => ih k c ⟨hac, hcb⟩ le_rfl) hlen i s ⟨hsc.le, hsd⟩
        rw [pow_succ]
        linarith
  set n := ⌈(b - a) * (4 * C lam * M + 2)⌉₊ with hn_def
  have hn : (b - a) * (4 * C lam * M + 2) ≤ n := Nat.le_ceil _
  have hnh : b - a ≤ n * h := by
    have e : (b - a) * (4 * C lam * M + 2) * h = b - a := by
      rw [hh_def, hL_def]; field_simp; ring
    have := mul_le_mul_of_nonneg_right hn hh.le
    linarith
  exact key n j t ht (by linarith [ht.2])

/-- **Uniqueness for the viscous dyadic model**: two solutions on `[a, b]` of size at most `M`
that agree at `a` agree on `[a, b]`. -/
theorem eqOn_solV (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hy : SolV lam ν κ a b M y)
    (hz : SolV lam ν κ a b M z) (h0 : ∀ j, y j a = z j a) :
    ∀ j, ∀ t ∈ Icc a b, y j t = z j t := by
  intro j t ht
  have := abs_sub_le_solV hν hκ hy hz (D₀ := 0) (fun i => by rw [h0, sub_self, abs_zero]) j t ht
  rw [mul_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-! ### The maximal time -/

/-- A solution of the viscous model from time `0` on `[0, T)`: modes continuous at `0` from the
right, differentiable on `(0, T)`, bounded on each `[0, T']` with `T' < T`. -/
structure IsSolV (lam ν κ T : ℝ) (y : ℕ → ℝ → ℝ) : Prop where
  cont0 : ∀ j, ContinuousWithinAt (y j) (Ici 0) 0
  deriv : ∀ j, ∀ t ∈ Ioo 0 T, HasDerivAt (y j) (fieldVB lam ν κ (fun i => y i t) j) t
  bdd : ∀ T' < T, ∃ M, ∀ j, ∀ t ∈ Icc 0 T', |y j t| ≤ M

lemma IsSolV.solV {T' : ℝ} (h : IsSolV lam ν κ T y) (hT' : T' < T) :
    ∃ M, SolV lam ν κ 0 T' M y := by
  obtain ⟨M, hM⟩ := h.bdd T' hT'
  refine ⟨M, ⟨fun j t ht => ?_, fun j t ht => h.deriv j t ⟨ht.1, ht.2.trans hT'⟩, hM⟩⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]; exact (h.cont0 j).mono Icc_subset_Ici_self
  · exact (h.deriv j t ⟨h0, ht.2.trans_lt hT'⟩).continuousAt.continuousWithinAt

/-- The times `T > 0` reached by solutions from `b₀`. -/
def ReachV (lam ν κ : ℝ) (b₀ : Seq) : Set ℝ :=
  {T | 0 < T ∧ ∃ y : ℕ → ℝ → ℝ, (∀ j, y j 0 = b₀ j) ∧ IsSolV lam ν κ T y}

/-- **The maximal existence time** of the viscous solution from `b₀`. -/
noncomputable def TmaxV (lam ν κ : ℝ) (b₀ : Seq) : ℝ := sSup (ReachV lam ν κ b₀)

variable {b₀ : Seq}

lemma reachV_mono {T' : ℝ} (h0 : 0 < T') (h : T' ≤ T) (hT : T ∈ ReachV lam ν κ b₀) :
    T' ∈ ReachV lam ν κ b₀ := by
  obtain ⟨-, y, hy0, hy⟩ := hT
  exact ⟨h0, y, hy0, ⟨hy.cont0, fun j t ht => hy.deriv j t ⟨ht.1, ht.2.trans_le h⟩,
    fun T'' hT'' => hy.bdd T'' (hT''.trans_le h)⟩⟩

lemma epsV_mem_reachV (hlam : lam ≠ 0) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hb₀ : ‖b₀‖ ≤ R) : epsV lam R ∈ ReachV lam ν κ b₀ := by
  obtain ⟨y, hy0, hyc, hyb, hyd⟩ := exists_localV (ν := ν) (κ := κ) hlam hν hκ hR hb₀
  exact ⟨epsV_pos hlam hR, y, hy0,
    ⟨fun j => (hyc j).continuousWithinAt, hyd, fun _ _ => ⟨2 * R, fun j t _ => hyb j t⟩⟩⟩

/-- A bounded sequence as a point of `ℕ →ᵇ ℝ`. -/
noncomputable def seqOf (f : ℕ → ℝ) (M : ℝ) (hf : ∀ j, |f j| ≤ M) : Seq :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f M fun j => by
    rw [Real.norm_eq_abs]; exact hf j

lemma norm_seqOf_le {f : ℕ → ℝ} {M : ℝ} (hf : ∀ j, |f j| ≤ M) (hM : 0 ≤ M) :
    ‖seqOf f M hf‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).2 fun j => by rw [Real.norm_eq_abs]; exact hf j

/-- **Continuation**: a solution on `[0, T)` that stays of norm at most `M` extends past `T`, by
`ε_V(M + 1)/2`. Restart at `s ≥ T − ε_V/2` and glue by uniqueness. -/
theorem add_mem_reachV (hlam : lam ≠ 0) (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hy0 : ∀ j, y j 0 = b₀ j) (hy : IsSolV lam ν κ T y)
    (hM : ∀ j, ∀ t ∈ Ico 0 T, |y j t| ≤ M) : T + epsV lam (M + 1) / 2 ∈ ReachV lam ν κ b₀ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 ⟨le_rfl, hT⟩)
  have hR : 0 < M + 1 := by linarith
  set e := epsV lam (M + 1) with he_def
  have he : 0 < e := epsV_pos hlam hR
  set s := max (T / 2) (T - e / 2) with hs_def
  have hs0 : 0 < s := lt_max_of_lt_left (by linarith)
  have hsT : s < T := max_lt (by linarith) (by linarith)
  have hTs : T - e / 2 ≤ s := le_max_right _ _
  have hys : ∀ j, |y j s| ≤ M := fun j => hM j s ⟨hs0.le, hsT⟩
  have hbs : ‖seqOf (fun j => y j s) M hys‖ ≤ M + 1 := (norm_seqOf_le hys hM0).trans (by linarith)
  obtain ⟨z₀, hz0, hzc, hzb, hzd⟩ := exists_localV (ν := ν) (κ := κ) hlam hν hκ hR hbs
  set z : ℕ → ℝ → ℝ := fun j t => z₀ j (t - s) with hz_def
  have hzs : ∀ j, z j s = y j s := fun j => by
    simp only [hz_def, sub_self]; exact hz0 j
  have hzd' : ∀ j, ∀ t ∈ Ioo s (s + e),
      HasDerivAt (z j) (fieldVB lam ν κ (fun i => z i t) j) t := fun j t ht =>
    (hzd j (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_sub_const t s
  set b' := min ((s + T) / 2) (s + e / 2) with hb'_def
  have hsb' : s < b' := lt_min (by linarith) (by linarith)
  have hb'T : b' < T := (min_le_left _ _).trans_lt (by linarith)
  have hb'e : b' < s + e := (min_le_right _ _).trans_lt (by linarith)
  have hsolY : SolV lam ν κ s b' (M + 2 * (M + 1)) y :=
    { cont := fun j t ht =>
        (hy.deriv j t ⟨hs0.trans_le ht.1, ht.2.trans_lt hb'T⟩).continuousAt.continuousWithinAt
      deriv := fun j t ht => hy.deriv j t ⟨hs0.trans ht.1, ht.2.trans hb'T⟩
      bound := fun j t ht =>
        (hM j t ⟨hs0.le.trans ht.1, ht.2.trans_lt hb'T⟩).trans (by linarith) }
  have hsolZ : SolV lam ν κ s b' (M + 2 * (M + 1)) z :=
    { cont := fun j => ((hzc j).comp (continuous_id.sub continuous_const)).continuousOn
      deriv := fun j t ht => hzd' j t ⟨ht.1, ht.2.trans hb'e⟩
      bound := fun j t _ => (hzb j _).trans (by linarith) }
  have hyz := eqOn_solV hν hκ hsolY hsolZ fun j => (hzs j).symm
  set w : ℕ → ℝ → ℝ := fun j t => if t ≤ s then y j t else z j t with hw_def
  have hwy : ∀ j, ∀ t < b', w j t = y j t := by
    intro j t ht
    simp only [hw_def]
    split_ifs with h
    · rfl
    · exact (hyz j t ⟨(not_le.1 h).le, ht.le⟩).symm
  have hwz : ∀ j, ∀ t, s < t → w j t = z j t := by
    intro j t ht
    simp only [hw_def, not_le.2 ht, ite_false]
  refine reachV_mono (T := s + e) (by positivity) (by linarith) ⟨by linarith, w, fun j => ?_, ?_⟩
  · rw [hwy j 0 (hs0.trans hsb'), hy0]
  refine ⟨fun j => ?_, fun j t ht => ?_, fun T' _ => ⟨max M (2 * (M + 1)), fun j t ht => ?_⟩⟩
  · refine (hy.cont0 j).congr_of_eventuallyEq ?_ (hwy j 0 (hs0.trans hsb'))
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hs0.trans hsb'))] with t ht
    exact hwy j t ht
  · rcases lt_or_ge t b' with htb | htb
    · have hev : w j =ᶠ[𝓝 t] y j := by
        filter_upwards [Iio_mem_nhds htb] with x hx
        exact hwy j x hx
      have hfun : (fun i => w i t) = fun i => y i t := funext fun i => hwy i t htb
      rw [hfun]
      exact (hy.deriv j t ⟨ht.1, htb.trans hb'T⟩).congr_of_eventuallyEq hev
    · have hst : s < t := hsb'.trans_le htb
      have hev : w j =ᶠ[𝓝 t] z j := by
        filter_upwards [Ioi_mem_nhds hst] with x hx
        exact hwz j x hx
      have hfun : (fun i => w i t) = fun i => z i t := funext fun i => hwz i t hst
      rw [hfun]
      exact (hzd' j t ⟨hst, ht.2⟩).congr_of_eventuallyEq hev
  · by_cases hts : t ≤ s
    · simp only [hw_def, hts, ite_true]
      exact (hM j t ⟨ht.1, hts.trans_lt hsT⟩).trans (le_max_left _ _)
    · simp only [hw_def, hts, ite_false]
      exact (hzb j _).trans (le_max_right _ _)

/-! ### The lifespan bound and blow-up -/

/-- The moment `H = ∑ q^j a_j` of a rescaled state `b_j = λ^j a_j`. -/
noncomputable def momentF (lam q : ℝ) (b : ℕ → ℝ) : ℝ := ∑' j, q ^ j * (lam⁻¹ ^ j * b j)

lemma field_amp_fun (hlam : lam ≠ 0) (b : ℕ → ℝ) (j : ℕ) :
    field lam (fun i => lam⁻¹ ^ i * b i) j = lam⁻¹ ^ j * phiFun lam b j := by
  rcases j with _ | j
  · simp [field, phiFun]
    ring
  · simp only [field, inflow_succ, phiFun, Nat.add_sub_cancel, add_eq_zero, one_ne_zero,
      and_false, ite_false, inv_pow]
    field_simp
    ring

lemma fieldV_amp (hlam : lam ≠ 0) (b : ℕ → ℝ) (j : ℕ) :
    fieldV lam ν κ (fun i => lam⁻¹ ^ i * b i) j = lam⁻¹ ^ j * fieldVB lam ν κ b j := by
  rw [fieldV, field_amp_fun hlam, fieldVB]; ring

/-- A solution on `[0, T]` of size `M`, shifted by `t₁ ∈ (0, T)`, is a regular solution of the
viscous model on `(−t₁, T − t₁)` in the amplitudes `a_j = λ^{−j} b_j`. -/
lemma regularSolutionV_shift (hlam : 0 < lam) {t₁ : ℝ} (hsol : SolV lam ν κ 0 T M y) :
    RegularSolutionV lam ν κ M lam⁻¹ (-t₁) (T - t₁)
      (fun j t => lam⁻¹ ^ j * y j (t + t₁)) where
  hasDerivAt j t ht := by
    have h := ((hsol.deriv j (t + t₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_add_const
      t t₁).const_mul (lam⁻¹ ^ j)
    show HasDerivAt (fun t => lam⁻¹ ^ j * y j (t + t₁))
      (fieldV lam ν κ (fun i => lam⁻¹ ^ i * y i (t + t₁)) j) t
    rw [fieldV_amp hlam.ne']
    exact h
  decays t ht j := by
    have hp : 0 < lam⁻¹ ^ j := pow_pos (inv_pos.2 hlam) j
    show |lam⁻¹ ^ j * y j (t + t₁)| ≤ M * lam⁻¹ ^ j
    rw [abs_mul, abs_of_pos hp, mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (hsol.bound j _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) hp.le

/-- **`DyadicViscous.lifespan_le_visc` for the solutions of this file.** The viscous model is
not solvable backwards, so the solution is shifted by `t₁ > 0`, and `t₁ → 0⁺` (the moment is
continuous at `0`, uniformly convergent). -/
theorem lifespan_le_solV (hlam : 1 < lam) {q : ℝ} (hq : 1 < q) (hql : q < lam) (hκ : 0 < κ)
    (hvisc : q * κ ^ 2 / lam < 1) (hy : IsSolV lam ν κ T y)
    (hH : 0 < momentF lam q (fun j => y j 0))
    (hlarge : ν ^ 2 / ((q - 1) * (1 - q * κ ^ 2 / lam)) <
      (q - 1) * (1 - q / lam) / 2 * momentF lam q (fun j => y j 0) ^ 2) :
    T ≤ 4 / ((q - 1) * (1 - q / lam) * momentF lam q (fun j => y j 0)) := by
  have hl : 0 < lam := by linarith
  have hw : ViscWeights lam q lam⁻¹ κ := ⟨weights_inv hlam hq hql, hκ, hvisc⟩
  have hc : 0 < (q - 1) * (1 - q / lam) := mul_pos (by linarith) (sub_pos.2 hw.qdivl_lt_one)
  refine le_of_forall_lt_imp_le_of_dense fun T' hT' => ?_
  rcases le_or_gt T' 0 with h | hT'0
  · have : 0 < 4 / ((q - 1) * (1 - q / lam) * momentF lam q (fun j => y j 0)) := by
      positivity
    linarith
  obtain ⟨M, hsol⟩ := hy.solV hT'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hsol.bound 0 0 ⟨le_rfl, hT'0.le⟩)
  have hHc : ContinuousOn (fun t => momentF lam q (fun j => y j t)) (Icc 0 T') := by
    have hqr : q * lam⁻¹ < 1 := by rw [← div_eq_mul_inv]; exact hw.qdivl_lt_one
    show ContinuousOn (fun t => ∑' j, q ^ j * (lam⁻¹ ^ j * y j t)) (Icc 0 T')
    refine continuousOn_tsum (u := fun j => M * (q * lam⁻¹) ^ j) (fun j => ?_)
      ((summable_geometric_of_lt_one (by positivity) hqr).mul_left M) (fun j t ht => ?_)
    · exact continuousOn_const.mul (continuousOn_const.mul (hsol.cont j))
    · have hp : 0 < q ^ j * lam⁻¹ ^ j := by positivity
      rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_pos hp, mul_comm M, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (hsol.bound j t ht) (by positivity)
  have hshift : ∀ t₁ ∈ Ioo 0 T', 0 < momentF lam q (fun j => y j t₁) →
      ν ^ 2 / ((q - 1) * (1 - q * κ ^ 2 / lam)) <
        (q - 1) * (1 - q / lam) / 2 * momentF lam q (fun j => y j t₁) ^ 2 →
      T' - t₁ ≤ 4 / ((q - 1) * (1 - q / lam) * momentF lam q (fun j => y j t₁)) := by
    intro t₁ ht₁ hH₁ hl₁
    have hs := regularSolutionV_shift (t₁ := t₁) hl hsol
    have := lifespan_le_visc hw hs (by linarith [ht₁.1])
      (by simpa only [zero_add, momentF] using hH₁) (by simpa only [zero_add, momentF] using hl₁)
    simpa only [zero_add, momentF] using this
  have := left_nhdsWithin_Ioo_neBot hT'0
  have hHt : Tendsto (fun t => momentF lam q (fun j => y j t)) (𝓝[Ioo 0 T'] 0)
      (𝓝 (momentF lam q (fun j => y j 0))) :=
    ((hHc 0 ⟨le_rfl, hT'0.le⟩).mono Ioo_subset_Icc_self).tendsto
  have hev1 : ∀ᶠ t in 𝓝[Ioo 0 T'] 0, 0 < momentF lam q (fun j => y j t) :=
    hHt.eventually (lt_mem_nhds hH)
  have hev2 : ∀ᶠ t in 𝓝[Ioo 0 T'] 0, ν ^ 2 / ((q - 1) * (1 - q * κ ^ 2 / lam)) <
      (q - 1) * (1 - q / lam) / 2 * momentF lam q (fun j => y j t) ^ 2 :=
    ((hHt.pow 2).const_mul _).eventually (lt_mem_nhds hlarge)
  have hev3 : ∀ᶠ t in 𝓝[Ioo 0 T'] 0,
      T' - t ≤ 4 / ((q - 1) * (1 - q / lam) * momentF lam q (fun j => y j t)) := by
    filter_upwards [hev1, hev2, self_mem_nhdsWithin] with t h1 h2 h3
    exact hshift t h3 h1 h2
  have hlim1 : Tendsto (fun t => T' - t) (𝓝[Ioo 0 T'] 0) (𝓝 (T' - 0)) :=
    ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t => 4 / ((q - 1) * (1 - q / lam) * momentF lam q (fun j => y j t)))
      (𝓝[Ioo 0 T'] 0) (𝓝 (4 / ((q - 1) * (1 - q / lam) * momentF lam q (fun j => y j 0)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hHt) (by positivity)
  have := le_of_tendsto_of_tendsto hlim1 hlim2 hev3
  rwa [sub_zero] at this

/-- **Blow-up for the viscous dyadic model with large data** in the weighted space
`{a : sup_j λ^j |a_j| < ∞}`, in Katz–Pavlović's range `qκ² < λ` (`β + 4α < 1`). Let `ν ≥ 0`,
`κ > 0`, `1 < q < λ`, `H(0) = ∑ q^j a_j(0) > 0` and
`ν²/((q − 1)(1 − qκ²/λ)) < (q − 1)(1 − q/λ) H(0)²/2`. Then the maximal time satisfies
`0 < Tmax ≤ 4/((q − 1)(1 − q/λ) H(0))`; solutions exist on `[0, T)` for every `T < Tmax`; and a
solution on `[0, T)` of norm at most `M` has `T + ε_V(M + 1)/2 ≤ Tmax`: the norm
`sup_j λ^j |a_j(t)|` is unbounded as `t → Tmax`. -/
theorem blowupV (hlam : 1 < lam) {q : ℝ} (hq : 1 < q) (hql : q < lam) (hν : 0 ≤ ν)
    (hκ : 0 < κ) (hvisc : q * κ ^ 2 / lam < 1) (hH : 0 < moment lam q b₀)
    (hlarge : ν ^ 2 / ((q - 1) * (1 - q * κ ^ 2 / lam)) <
      (q - 1) * (1 - q / lam) / 2 * moment lam q b₀ ^ 2) :
    0 < TmaxV lam ν κ b₀ ∧
      TmaxV lam ν κ b₀ ≤ 4 / ((q - 1) * (1 - q / lam) * moment lam q b₀) ∧
      (∀ T, 0 < T → T < TmaxV lam ν κ b₀ →
        ∃ y : ℕ → ℝ → ℝ, (∀ j, y j 0 = b₀ j) ∧ IsSolV lam ν κ T y) ∧
      ∀ T > 0, ∀ y : ℕ → ℝ → ℝ, (∀ j, y j 0 = b₀ j) → IsSolV lam ν κ T y →
        ∀ M, (∀ j, ∀ t ∈ Ico 0 T, |y j t| ≤ M) →
          T + epsV lam (M + 1) / 2 ≤ TmaxV lam ν κ b₀ := by
  have hl0 : lam ≠ 0 := by linarith
  have hR : 0 < ‖b₀‖ + 1 := by positivity
  have hmem := epsV_mem_reachV (ν := ν) (κ := κ) hl0 hν hκ.le hR
    (le_add_of_nonneg_right zero_le_one)
  have hne : (ReachV lam ν κ b₀).Nonempty := ⟨_, hmem⟩
  have hub : ∀ T ∈ ReachV lam ν κ b₀,
      T ≤ 4 / ((q - 1) * (1 - q / lam) * moment lam q b₀) := by
    rintro T ⟨-, y, hy0, hy⟩
    have hm : momentF lam q (fun j => y j 0) = moment lam q b₀ := by
      simp only [momentF, moment, hy0]
    have := lifespan_le_solV hlam hq hql hκ hvisc hy (by rwa [hm]) (by rwa [hm])
    rwa [hm] at this
  have hbdd : BddAbove (ReachV lam ν κ b₀) := ⟨_, hub⟩
  refine ⟨(epsV_pos hl0 hR).trans_le (le_csSup hbdd hmem), csSup_le hne hub,
    fun T hT0 hT => ?_,
    fun T hT y hy0 hy M hM => le_csSup hbdd (add_mem_reachV hl0 hν hκ.le hT hy0 hy hM)⟩
  obtain ⟨T', hT', hTT'⟩ := exists_lt_of_lt_csSup hne hT
  exact (reachV_mono hT0 hTT'.le hT').2

/-- **A witness**: `λ = 4`, `κ = 3/2` (`α = log(3/2)/log 16 ≈ 0.146 < 1/4`), `ν = 1/10`, one
excited shell `a(0) = (1, 0, 0, …)`. With `q = 3/2` the solution blows up before `64/5`. -/
theorem blowupV_unit :
    0 < TmaxV 4 (1 / 10) (3 / 2) (ofAmp 4 1 unitAmp (decays_unitAmp (by norm_num))
      (by norm_num)) ∧
      TmaxV 4 (1 / 10) (3 / 2) (ofAmp 4 1 unitAmp (decays_unitAmp (by norm_num))
        (by norm_num)) ≤ 64 / 5 := by
  have hm : moment 4 (3 / 2) (ofAmp 4 1 unitAmp (decays_unitAmp (by norm_num))
      (by norm_num)) = 1 := by
    unfold moment
    simp only [amp_ofAmp (decays_unitAmp (by norm_num : (0 : ℝ) < 4)) (by norm_num : (0 : ℝ) < 4)]
    rw [tsum_eq_single 0 fun j hj => by simp [unitAmp, hj]]
    simp [unitAmp]
  obtain ⟨h1, h2, -, -⟩ := blowupV (lam := 4) (q := 3 / 2) (ν := 1 / 10) (κ := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hm]; norm_num) (by rw [hm]; norm_num)
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [hm]; norm_num

end TauTrack.S73.DyadicViscousExistence
