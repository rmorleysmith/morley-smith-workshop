import TauTrack.S73.LatticeShells
import TauTrack.S62.LagrangianEpstein
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.Basic

/-!
# The Epstein zeta function of `ℤ³` and the moments of the heat flow (S73 §10, L3)

The Mellin transform turns the theta series of `LatticeHeat` into the Epstein zeta function
`Z(s) = ∑_{k ∈ ℤ³, k ≠ 0} |k|^{−2s} = ∑_{n ≥ 1} r₃(n) n^{−s}`, and the inversion `t ↦ 1/t` into
its functional equation (Riemann's second proof, as in S41 for number-field lattices; here
directly on `θ³`).

* `cubeFEPair`: `Θ(t) = θ(it)³` with itself as a Mathlib `WeakFEPair`: weight `3/2`, root
  number `1`, constant terms `1` (`theta3_inv`, and `Θ − 1 = O(e^{−πt})`).
* `completedZ3_sub`: **`Λ(3/2 − s) = Λ(s)`**, with `Λ` the completed function.
* `tendsto_completedZ3_residue`: the residue of `Λ` at `s = 3/2` is `1 = covol(ℤ³)⁻¹`.
* `summable_normSq_rpow`: `∑_{k ≠ 0} |k|^{−2σ}` converges for `σ > 3/2`, from the corpus's
  `summable_norm_intVec_rpow` (S62, Mathlib's lattice sums).
* `completedZ3_eq`: **`Λ(s) = π^{−s} Γ(s) ∑ r₃(n) n^{−s}`** for `Re s > 3/2`, with Mathlib's
  `LSeries` of `r₃` (`hasSum_mellin_pi_mul₀`, then `hasSum_shells`).
* `heatMoment ν σ τ = ∑_{k ≠ 0} |k|^{2σ} e^{−2ν|k|²τ}`: the `σ`-th moment of the heat flow at time
  `τ`, started from the flat spectrum `|û_k(0)|² = 1` (Gaussian decay, `summable_heatMoment`).
* `mellin_heatMoment`: **`∫₀^∞ τ^{w−1} M_σ(τ) dτ = Γ(w) (2ν)^{−w} ∑ r₃(n) n^{−(w−σ)}`** for
  `Re w > σ + 3/2`. The Mellin transform in time of a moment of the linear flow is the Epstein
  zeta function of `ℤ³`, shifted by `σ`.

Reading: the first pole of `Z(w − σ)`, at `w = σ + 3/2`, is the short-time law
`M_σ(τ) ~ c τ^{−(σ + 3/2)}` (Weyl, as in `LatticeHeat`): white noise has infinite `σ`-moment for
`σ ≥ −3/2`, which is F1's abscissa (`ShellAbscissa`) for the coefficients `r₃(n)`. A singular
profile with a power law and a log-periodic modulation would put poles off the real axis
(S73-PLAN §5 (iii), F1's `cpow_eq_one_iff_poles`).
-/

open Complex hiding normSq
open Filter Topology Asymptotics Set
open scoped Real

namespace TauTrack.S73.LatticeEpstein

open GalerkinEnergy LatticeHeat LatticeShells

/-! ### `Θ` as an FE-pair -/

theorem continuousOn_theta3 : ContinuousOn theta3 (Ioi 0) := fun t ht => by
  unfold theta3
  have hc : Continuous fun t : ℝ => I * (t : ℂ) := by fun_prop
  exact ((ContinuousAt.comp (f := fun t : ℝ => I * (t : ℂ)) (continuousAt_jacobiTheta (im_I_mul ht))
    hc.continuousAt).pow 3).continuousWithinAt

theorem tendsto_I_mul_comap_im :
    Tendsto (fun u : ℝ => I * (u : ℂ)) atTop (comap im atTop) := by
  rw [tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards with u
  simp

theorem isBigO_jacobiTheta_sub_one :
    (fun t : ℝ => jacobiTheta (I * t) - 1) =O[atTop] fun t => Real.exp (-π * t) := by
  have h := isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto tendsto_I_mul_comap_im
  refine h.congr' (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun u => ?_)
  simp

/-- `Θ(t) − 1 = O(e^{−πt})`. -/
theorem isBigO_theta3_sub_one :
    (fun t : ℝ => theta3 t - 1) =O[atTop] fun t => Real.exp (-π * t) := by
  have h2 : (fun t : ℝ => jacobiTheta (I * t) ^ 2 + jacobiTheta (I * t) + 1) =O[atTop]
      (fun _ => (1 : ℝ)) :=
    (((tendsto_jacobiTheta_I_mul.pow 2).add tendsto_jacobiTheta_I_mul).add_const 1).isBigO_one ℝ
  refine (isBigO_jacobiTheta_sub_one.mul h2).congr' (Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => ?_)
  · simp only [theta3]
    ring
  · simp

/-- **`Θ` and itself form an FE-pair of weight `3/2` and root number `1`.** -/
noncomputable def cubeFEPair : WeakFEPair ℂ where
  f := theta3
  g := theta3
  k := 3 / 2
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := continuousOn_theta3.locallyIntegrableOn measurableSet_Ioi
  hg_int := continuousOn_theta3.locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by rw [theta3_inv hx, one_mul, smul_eq_mul]
  hf_top r := isBigO_theta3_sub_one.trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO
  hg_top r := isBigO_theta3_sub_one.trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO

theorem cubeFEPair_symm : cubeFEPair.symm = cubeFEPair := by
  unfold WeakFEPair.symm cubeFEPair
  congr 1
  simp

/-- **The completed Epstein zeta function of `ℤ³`**, `π^{−s} Γ(s) Z(s)` for `Re s > 3/2`. -/
noncomputable def completedZ3 (s : ℂ) : ℂ := cubeFEPair.Λ s

theorem cubeFEPair_k : ((cubeFEPair.k : ℝ) : ℂ) = 3 / 2 := by
  simp only [cubeFEPair]
  push_cast
  rfl

/-- **The functional equation `Λ(3/2 − s) = Λ(s)`.** -/
theorem completedZ3_sub (s : ℂ) : completedZ3 (3 / 2 - s) = completedZ3 s := by
  have h := cubeFEPair.functional_equation s
  rw [cubeFEPair_symm, cubeFEPair_k] at h
  rw [completedZ3, completedZ3, h]
  simp [cubeFEPair]

/-- **The residue of `Λ` at `s = 3/2` is `1`**, the inverse covolume of `ℤ³`. -/
theorem tendsto_completedZ3_residue :
    Tendsto (fun s : ℂ => (s - 3 / 2) * completedZ3 s) (𝓝[≠] (3 / 2 : ℂ)) (𝓝 1) := by
  have h := cubeFEPair.Λ_residue_k
  rw [cubeFEPair_k] at h
  simpa [cubeFEPair, completedZ3] using h

/-! ### The Dirichlet series -/

theorem normSq_eq_zero_iff {k : Wave} : normSq k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext i
    have := natAbs_sq_le_normSq k i
    rw [h] at this
    simpa using this
  · rintro rfl
    simp [normSq]

theorem sq_le_normSq (k : Wave) (i : Fin 3) : ((k i : ℤ) : ℝ) ^ 2 ≤ normSq k := by
  have h := natAbs_sq_le_normSq k i
  have : (((k i).natAbs ^ 2 : ℕ) : ℝ) ≤ normSq k := by exact_mod_cast h
  simpa [Nat.cast_natAbs, sq_abs] using this

/-- **`∑_{k ≠ 0} |k|^{−2σ}` converges for `σ > 3/2`.** -/
theorem summable_normSq_rpow {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun k : Wave => 1 / (normSq k : ℝ) ^ σ := by
  have hs := TauTrack.Siegel.summable_norm_intVec_rpow (ι := Fin 3) (r := -(2 * σ))
    (by simp; linarith)
  have hσ0 : σ ≠ 0 := by positivity
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show normSq 0 = 0 from normSq_eq_zero_iff.mpr rfl]
    simp only [Nat.cast_zero, Real.zero_rpow hσ0, div_zero]
    exact Real.rpow_nonneg (norm_nonneg _) _
  set x : Fin 3 → ℝ := fun i => (k i : ℝ)
  have hN : (0 : ℝ) < normSq k := by
    exact_mod_cast Nat.pos_of_ne_zero (mt normSq_eq_zero_iff.mp hk)
  have hx0 : x ≠ 0 := fun h => hk (funext fun i => by
    have := congrFun h i
    simpa [x] using this)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hxle : ‖x‖ ≤ Real.sqrt ((normSq k : ℕ) : ℝ) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (sq_le_normSq k i)
  have hsq : ‖x‖ ^ 2 ≤ ((normSq k : ℕ) : ℝ) := by
    calc ‖x‖ ^ 2 ≤ Real.sqrt ((normSq k : ℕ) : ℝ) ^ 2 := by gcongr
      _ = ((normSq k : ℕ) : ℝ) := Real.sq_sqrt hN.le
  rw [one_div, ← Real.rpow_neg hN.le, show -(2 * σ) = 2 * -σ by ring,
    Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)

theorem hasSum_theta3_sub_one {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : Wave => if (normSq k : ℝ) = 0 then 0 else
      (1 : ℂ) * ((Real.exp (-π * (normSq k : ℝ) * t) : ℝ) : ℂ)) (theta3 t - 1) := by
  have h := (hasSum_theta3 ht).sub (hasSum_ite_eq (0 : Wave) (1 : ℂ))
  convert h using 1
  funext k
  rcases eq_or_ne k 0 with rfl | hk
  · simp [normSq, ksq]
  · have hN : (normSq k : ℝ) ≠ 0 := by exact_mod_cast mt normSq_eq_zero_iff.mp hk
    simp only [hN, hk, ↓reduceIte, sub_zero, one_mul, ksq_eq_normSq]
    congr 2
    ring

/-- `Λ(s)` as a sum over `ℤ³` (Mellin transform term by term). -/
theorem hasSum_completedZ3 {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun k : Wave => (π : ℂ) ^ (-s) * Gamma s * 1 / ((normSq k : ℝ) : ℂ) ^ s)
      (completedZ3 s) := by
  have hk : cubeFEPair.k < s.re := by simpa [cubeFEPair] using hs
  have hΛ := (cubeFEPair.hasMellin hk).2
  have hM := hasSum_mellin_pi_mul₀ (a := fun _ => (1 : ℂ)) (p := fun k : Wave => (normSq k : ℝ))
    (F := fun t => theta3 t - 1) (s := s) (fun k => Nat.cast_nonneg _) (by linarith)
    (fun t ht => hasSum_theta3_sub_one ht) (by simpa using summable_normSq_rpow hs)
  rw [completedZ3, ← hΛ]
  exact hM

/-- **`Λ(s) = π^{−s} Γ(s) ∑_{n ≥ 1} r₃(n) n^{−s}`** for `Re s > 3/2`. -/
theorem completedZ3_eq {s : ℂ} (hs : 3 / 2 < s.re) :
    completedZ3 s = (π : ℂ) ^ (-s) * Gamma s * LSeries (fun n => (r3 n : ℂ)) s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have h := hasSum_shells (φ := fun n => (π : ℂ) ^ (-s) * Gamma s * 1 / (n : ℂ) ^ s)
    (by simpa using hasSum_completedZ3 hs)
  rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, zero_cpow hs0]
  · simp only [LSeries.term, hn, ↓reduceIte]
    ring

/-! ### Moments of the heat flow -/

/-- The weight `|k|^{2σ}` on `k ≠ 0`, and `0` at `k = 0`. -/
noncomputable def momentWeight (σ : ℝ) (k : Wave) : ℂ :=
  if normSq k = 0 then 0 else (((normSq k : ℝ) ^ σ : ℝ) : ℂ)

/-- **The `σ`-th moment of the heat flow** from the flat spectrum:
`M_σ(τ) = ∑_{k ≠ 0} |k|^{2σ} e^{−2ν|k|²τ}`. -/
noncomputable def heatMoment (ν σ τ : ℝ) : ℂ :=
  ∑' k : Wave, momentWeight σ k * ((Real.exp (-(2 * ν * normSq k) * τ) : ℝ) : ℂ)

theorem tendsto_normSq_cofinite : Tendsto (fun k : Wave => (normSq k : ℝ)) cofinite atTop := by
  refine tendsto_natCast_atTop_atTop.comp ?_
  rw [← Nat.cofinite_eq_atTop]
  refine Tendsto.cofinite_of_finite_preimage_singleton fun n => ?_
  refine (shell n).finite_toSet.subset fun k hk => ?_
  exact Finset.mem_coe.mpr (mem_shell_iff.mpr hk)

theorem summable_heatMoment {ν σ τ : ℝ} (hν : 0 < ν) (hτ : 0 < τ) :
    Summable fun k : Wave =>
      momentWeight σ k * ((Real.exp (-(2 * ν * normSq k) * τ) : ℝ) : ℂ) := by
  have hb : 0 < ν * τ := mul_pos hν hτ
  have hg : Summable fun k : Wave => Real.exp (-π * (ν * τ / π) * ksq k) :=
    Complex.summable_ofReal.mp (hasSum_theta3 (div_pos hb Real.pi_pos)).summable
  have hg' : Summable fun k : Wave => Real.exp (-(ν * τ) * normSq k) := by
    refine hg.congr fun k => ?_
    rw [ksq_eq_normSq]
    congr 1
    field_simp
  have hO : (fun x : ℝ => x ^ σ * Real.exp (-(ν * τ) * x)) =O[atTop] (fun _ => (1 : ℝ)) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero σ _ hb).isBigO_one ℝ
  have hO2 := (hO.mul (isBigO_refl (fun x : ℝ => Real.exp (-(ν * τ) * x)) atTop)).comp_tendsto
    tendsto_normSq_cofinite
  refine summable_of_isBigO hg' (IsBigO.trans ?_ (hO2.congr' (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun k => by simp)))
  refine IsBigO.of_bound 1 (Eventually.of_forall fun k => ?_)
  simp only [momentWeight, Function.comp_apply, one_mul]
  split_ifs with h0
  · rw [zero_mul, norm_zero]
    positivity
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity),
    show ∀ a b : ℝ, a * Real.exp b * Real.exp b = a * Real.exp (b + b) from fun a b => by
      rw [mul_assoc, ← Real.exp_add]]
  apply le_of_eq
  congr 2
  ring

/-- The Mellin transform of `M_σ` as a sum over `ℤ³`. -/
theorem hasSum_mellin_heatMoment {ν σ : ℝ} (hν : 0 < ν) {w : ℂ} (hw : σ + 3 / 2 < w.re)
    (hw0 : 0 < w.re) :
    HasSum (fun k : Wave => Gamma w * momentWeight σ k / ((2 * ν * normSq k : ℝ) : ℂ) ^ w)
      (mellin (heatMoment ν σ) w) := by
  refine hasSum_mellin (fun k => ?_) hw0 (fun τ hτ => (summable_heatMoment hν hτ).hasSum) ?_
  · unfold momentWeight
    split_ifs with h0
    · exact Or.inl rfl
    · exact Or.inr (by positivity)
  · have hs := (summable_normSq_rpow (σ := w.re - σ) (by linarith)).mul_left ((2 * ν) ^ (-w.re))
    refine hs.congr fun k => ?_
    unfold momentWeight
    rcases eq_or_ne (normSq k) 0 with h0 | h0
    · have : w.re - σ ≠ 0 := by linarith
      simp [h0, Real.zero_rpow this]
    · have hN : (0 : ℝ) < normSq k := by exact_mod_cast Nat.pos_of_ne_zero h0
      simp only [h0, ↓reduceIte]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        Real.mul_rpow (by positivity) hN.le, Real.rpow_neg (by positivity),
        Real.rpow_sub hN]
      field_simp

/-- **`∫₀^∞ τ^{w−1} M_σ(τ) dτ = Γ(w) (2ν)^{−w} ∑_{n ≥ 1} r₃(n) n^{−(w−σ)}`** for
`Re w > σ + 3/2`. -/
theorem mellin_heatMoment {ν σ : ℝ} (hν : 0 < ν) {w : ℂ} (hw : σ + 3 / 2 < w.re)
    (hw0 : 0 < w.re) :
    mellin (heatMoment ν σ) w =
      Gamma w * ((2 * ν : ℝ) : ℂ) ^ (-w) * LSeries (fun n => (r3 n : ℂ)) (w - σ) := by
  have hws : w - σ ≠ 0 := fun h => by
    have := congrArg re h
    simp at this
    linarith
  have h := hasSum_shells (φ := fun n => Gamma w * (if n = 0 then 0 else (((n : ℝ) ^ σ : ℝ) : ℂ)) /
    ((2 * ν * n : ℝ) : ℂ) ^ w) (by simpa [momentWeight] using hasSum_mellin_heatMoment hν hw hw0)
  rw [← h.tsum_eq, LSeries, ← tsum_mul_left]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h2ν : (0 : ℝ) ≤ 2 * ν := by positivity
    simp only [LSeries.term, hn, ↓reduceIte]
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow h2ν,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
      Complex.cpow_sub _ _ (by exact_mod_cast hn), Complex.cpow_neg]
    field_simp

end TauTrack.S73.LatticeEpstein
