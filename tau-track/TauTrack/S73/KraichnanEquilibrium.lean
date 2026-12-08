import TauTrack.S73.HelicalBasis
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Kraichnan's absolute equilibria as finite measures (S73 round 15)

On a symmetric set `S` of nonzero modes the inviscid Galerkin flow preserves every Haar measure
`μ` of `V(S)` (Lee 1952; `GalerkinLiouville.measurePreserving_flowMap`) and conserves the energy
`E` and the helicity `H`, so `e^{−αE − βH} dμ` is invariant for all `α, β`
(`GalerkinLiouville.measurePreserving_absEquilibrium`). In the helical coordinates of
`HelicalBasis` (Moses, Lesieur, Kraichnan, Constantin–Majda, Waleffe) the form `αE + βH` is
diagonal, with coefficients `2N_k(α ± β|k|)`, so the equilibrium is a product of Gaussians. This
file computes it, following Kraichnan (1973, *Helical turbulence and absolute equilibrium*).

## Main results

* `isFiniteMeasure_iff`: **Kraichnan's realisability condition**. The measure
  `e^{−αE − βH} dμ` is finite iff `α > |β| |k|` for every `k ∈ S`.
* `Z_toReal`, `Z_mul_prod`, `Z_sq_mul_prod`: the partition function is a product over modes,
  `Z(α, β)² ∏_{k ∈ S} (α² − β²|k|²) = Z(1, 0)²`.
* `integral_modeE`, `integral_modeH`, `integral_sum_modeE`: **Kraichnan's spectra**. Mode by
  mode, `⟨|û_k|²⟩ = α/(α² − β²|k|²)` and `⟨Re(û_k · conj ω̂_k)⟩ = −β|k|²/(α² − β²|k|²)`.
* `Z_ball`, `integral_shell_modeE`: on the lattice ball `S_N = {0 < |k|² ≤ N}` the shell
  `|k|² = n` enters with multiplicity `r₃(n)`, the `n`-th coefficient of `θ³`:
  `Z(α, β)² ∏_{n=1}^N (α² − β² n)^{r₃(n)} = Z(1, 0)²`, and the shell energy has mean
  `r₃(n) α/(α² − β² n)`.
* `Z_ball_hurwitz`: for `N < 32` the exponents are Gauss's class-number counts
  `r₃(n) = 12(H(4n) − 2H(n))` (`LatticeShells.r3_eq_hurwitz`, TauCeti's Hurwitz class
  numbers).
* `levelMeasure_ne_ae`, `map_levelMeasure_ae`, `levelMeasure_withDensity_ae`: for a finite
  measure on a standard Borel space and a conserved measurable `f`, the conditional measures on
  the level sets of `f` (Rokhlin's disintegration; Mathlib's `Measure.condKernel`) are carried
  by the level sets, preserved by the dynamics, and unchanged by densities that are functions
  of `f`, for almost every level.
* `microE_ae`, `microEH_ae`, `microE_eq_ae`, `microEH_eq_ae`: **the microcanonical measures**
  on the energy spheres `{E = e}` and on the joint level sets `{E = e, H = h}`: carried by the
  level set, invariant under the inviscid flow, and independent of the temperatures `(α, β)`,
  for almost every level.
* `measure_E_le_lt_top`: the sublevel sets `{E ≤ e}` have finite volume.

Gauss's theorem for all `n` and Zagier's identity `θ³ = 12(𝓗|U₄ − 2𝓗)` are not formalised here;
S73-PLAN §19 and `docs/STRUCTURES.md` record them as parallels.
-/

open Finset MeasureTheory Real
open scoped ENNReal NNReal

namespace TauTrack.S73.Kraichnan

/-! ### Diagonal Gaussians on `ℝ^ι` -/

section Gauss

variable {ι : Type*} [Fintype ι] (c : ι → ℝ)

/-- The diagonal Gaussian `exp(−∑ cᵢ xᵢ²)`. -/
noncomputable def gauss (x : ι → ℝ) : ℝ := Real.exp (-∑ i, c i * x i ^ 2)

lemma gauss_eq_prod : gauss c = fun x => ∏ i, Real.exp (-(c i) * x i ^ 2) := by
  funext x
  rw [gauss, ← Real.exp_sum, ← sum_neg_distrib]
  simp [neg_mul]

lemma gauss_apply (x : ι → ℝ) : gauss c x = ∏ i, Real.exp (-(c i) * x i ^ 2) := by
  rw [gauss_eq_prod]

lemma gauss_pos (x : ι → ℝ) : 0 < gauss c x := Real.exp_pos _

lemma continuous_gauss : Continuous (gauss c) := by
  unfold gauss; fun_prop

lemma integrable_gauss (hc : ∀ i, 0 < c i) : Integrable (gauss c) := by
  rw [gauss_eq_prod, volume_pi]
  exact Integrable.fintype_prod (f := fun i t => Real.exp (-(c i) * t ^ 2))
    fun i => integrable_exp_neg_mul_sq (hc i)

/-- `∫ exp(−∑ cᵢ xᵢ²) dx = ∏ √(π/cᵢ)`. -/
lemma integral_gauss : ∫ x, gauss c x = ∏ i, √(π / c i) := by
  rw [gauss_eq_prod, volume_pi,
    integral_fintype_prod_eq_prod (f := fun i t => Real.exp (-(c i) * t ^ 2))]
  simp only [integral_gaussian]

lemma lintegral_gauss (hc : ∀ i, 0 < c i) :
    ∫⁻ x, ENNReal.ofReal (gauss c x) = ENNReal.ofReal (∏ i, √(π / c i)) := by
  rw [← integral_gauss c, ofReal_integral_eq_lintegral_ofReal (integrable_gauss c hc)
    (ae_of_all _ fun x => (gauss_pos c x).le)]

/-- If one coefficient is `≤ 0`, the Gaussian has infinite mass: it is bounded below on a slab
`{|xᵢ| ≤ 1 for i ≠ i₀}` of infinite volume. -/
lemma lintegral_gauss_eq_top [DecidableEq ι] {i₀ : ι} (h : c i₀ ≤ 0) :
    ∫⁻ x, ENNReal.ofReal (gauss c x) = ⊤ := by
  set s : ι → Set ℝ := fun i => if i = i₀ then Set.univ else Set.Icc (-1) 1
  set A : Set (ι → ℝ) := Set.pi Set.univ s
  have hA : volume A = ⊤ := by
    rw [volume_pi, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (mem_univ i₀)]
    have h1 : volume (s i₀) = ⊤ := by simp [s]
    have h2 : ∀ i ∈ univ.erase i₀, volume (s i) ≠ 0 := by
      intro i hi
      simp [s, (mem_erase.mp hi).1, Real.volume_Icc]
    rw [h1, ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr h2)]
  have hAm : MeasurableSet A :=
    MeasurableSet.univ_pi fun i => by by_cases hi : i = i₀ <;> simp [s, hi, measurableSet_Icc]
  set C : ℝ := ∑ i, |c i|
  have hlow : ∀ x ∈ A, ENNReal.ofReal (Real.exp (-C)) ≤ ENNReal.ofReal (gauss c x) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply sum_le_sum
    intro i _
    have hxi := hx i (Set.mem_univ i)
    by_cases hi : i = i₀
    · subst hi
      have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x i))
      linarith [abs_nonneg (c i)]
    · simp only [s, hi, ↓reduceIte, Set.mem_Icc] at hxi
      have hx2 : x i ^ 2 ≤ 1 := by nlinarith
      calc c i * x i ^ 2 ≤ |c i| * x i ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ |c i| * 1 := mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
        _ = |c i| := mul_one _
  apply top_unique
  calc ⊤ = ENNReal.ofReal (Real.exp (-C)) * volume A := by
        rw [hA, ENNReal.mul_top (by simpa using Real.exp_pos (-C))]
    _ = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (-C)) := (setLIntegral_const A _).symm
    _ ≤ ∫⁻ x in A, ENNReal.ofReal (gauss c x) := setLIntegral_mono'  hAm hlow
    _ ≤ ∫⁻ x, ENNReal.ofReal (gauss c x) := setLIntegral_le_lintegral _ _

/-- **A diagonal Gaussian has finite mass iff every coefficient is positive.** -/
lemma lintegral_gauss_ne_top_iff : ∫⁻ x, ENNReal.ofReal (gauss c x) ≠ ⊤ ↔ ∀ i, 0 < c i := by
  classical
  constructor
  · intro h i
    by_contra hi
    exact h (lintegral_gauss_eq_top c (not_lt.mp hi))
  · intro hc
    rw [lintegral_gauss c hc]
    exact ENNReal.ofReal_ne_top

/-- The second moment of a one-dimensional Gaussian: `∫ t² e^{−bt²} dt = √(π/b)/(2b)`. -/
lemma integral_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2) = √(π / b) / (2 * b) := by
  have h1 := integral_comp_abs (f := fun t => t ^ 2 * Real.exp (-b * t ^ 2))
  simp only [sq_abs] at h1
  rw [h1]
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp
  rw [h2, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) hb]
  have hG : Real.Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hb32 : b ^ (-(2 + 1) / 2 : ℝ) = (b * √b)⁻¹ := by
    rw [show (-(2 + 1) / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hb.le,
      Real.rpow_add hb, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  rw [hG, hb32, Real.sqrt_div' _ hb.le]
  field_simp

lemma integrable_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable fun t : ℝ => t ^ 2 * Real.exp (-b * t ^ 2) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simpa [Real.rpow_two] using this

/-- The second moments of a diagonal Gaussian: `∫ x_{i₀}² e^{−∑cᵢxᵢ²} = (1/(2c_{i₀})) ∏ √(π/cᵢ)`. -/
lemma integral_sq_mul_gauss [DecidableEq ι] (hc : ∀ i, 0 < c i) (i₀ : ι) :
    ∫ x, x i₀ ^ 2 * gauss c x = 1 / (2 * c i₀) * ∏ i, √(π / c i) := by
  set F : ι → ℝ → ℝ := fun i t =>
    if i = i₀ then t ^ 2 * Real.exp (-(c i) * t ^ 2) else Real.exp (-(c i) * t ^ 2)
  have e : (fun x : ι → ℝ => x i₀ ^ 2 * gauss c x) = fun x => ∏ i, F i (x i) := by
    funext x
    rw [gauss_apply, ← Finset.mul_prod_erase univ (fun i => F i (x i)) (mem_univ i₀),
      ← Finset.mul_prod_erase univ (fun i => Real.exp (-(c i) * x i ^ 2)) (mem_univ i₀)]
    have : ∏ i ∈ univ.erase i₀, F i (x i) = ∏ i ∈ univ.erase i₀, Real.exp (-(c i) * x i ^ 2) :=
      prod_congr rfl fun i hi => by simp only [F, (mem_erase.mp hi).1, ↓reduceIte]
    rw [this]
    simp only [F, ↓reduceIte]
    ring
  rw [e, volume_pi, integral_fintype_prod_eq_prod (f := F),
    ← Finset.mul_prod_erase univ (fun i => ∫ t, F i t) (mem_univ i₀),
    ← Finset.mul_prod_erase univ (fun i => √(π / c i)) (mem_univ i₀)]
  have : ∏ i ∈ univ.erase i₀, ∫ t, F i t = ∏ i ∈ univ.erase i₀, √(π / c i) :=
    prod_congr rfl fun i hi => by simp only [F, (mem_erase.mp hi).1, ↓reduceIte, integral_gaussian]
  rw [this]
  simp only [F, ↓reduceIte]
  rw [integral_sq_mul_gaussian (hc i₀)]
  ring

lemma integrable_sq_mul_gauss [DecidableEq ι] (hc : ∀ i, 0 < c i) (i₀ : ι) :
    Integrable fun x => x i₀ ^ 2 * gauss c x := by
  set F : ι → ℝ → ℝ := fun i t =>
    if i = i₀ then t ^ 2 * Real.exp (-(c i) * t ^ 2) else Real.exp (-(c i) * t ^ 2)
  have e : (fun x : ι → ℝ => x i₀ ^ 2 * gauss c x) = fun x => ∏ i, F i (x i) := by
    funext x
    rw [gauss_apply, ← Finset.mul_prod_erase univ (fun i => F i (x i)) (mem_univ i₀),
      ← Finset.mul_prod_erase univ (fun i => Real.exp (-(c i) * x i ^ 2)) (mem_univ i₀)]
    have : ∏ i ∈ univ.erase i₀, F i (x i) = ∏ i ∈ univ.erase i₀, Real.exp (-(c i) * x i ^ 2) :=
      prod_congr rfl fun i hi => by simp only [F, (mem_erase.mp hi).1, ↓reduceIte]
    rw [this]
    simp only [F, ↓reduceIte]
    ring
  rw [e, volume_pi]
  refine Integrable.fintype_prod (f := F) fun i => ?_
  by_cases hi : i = i₀
  · simp only [F, hi, ↓reduceIte]; exact integrable_sq_mul_gaussian (hc i₀)
  · simp only [F, hi, ↓reduceIte]; exact integrable_exp_neg_mul_sq (hc i)

/-- **The mean of a diagonal quadratic observable**:
`∫ (∑ wᵢxᵢ²) e^{−∑cᵢxᵢ²} = (∑ wᵢ/(2cᵢ)) ∫ e^{−∑cᵢxᵢ²}` (equipartition, coordinate by coordinate). -/
lemma integral_quad_mul_gauss (hc : ∀ i, 0 < c i) (w : ι → ℝ) :
    ∫ x, (∑ i, w i * x i ^ 2) * gauss c x = (∑ i, w i / (2 * c i)) * ∫ x, gauss c x := by
  classical
  simp_rw [sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => (integrable_sq_mul_gauss c hc i).const_mul (w i)]
  simp_rw [integral_const_mul, integral_sq_mul_gauss c hc]
  rw [integral_gauss]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma integrable_quad_mul_gauss (hc : ∀ i, 0 < c i) (w : ι → ℝ) :
    Integrable fun x => (∑ i, w i * x i ^ 2) * gauss c x := by
  classical
  simp_rw [sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ => (integrable_sq_mul_gauss c hc i).const_mul (w i)

end Gauss

/-! ### The Haar measure of `V(S)` in helical coordinates -/

section Transfer

open GalerkinEnergy GalerkinExistence Helical

variable {S : Finset Wave} (hS : NegStable S) (h0 : (0 : Wave) ∉ S)
  (μ : Measure (V S)) [μ.IsAddHaarMeasure]

/-- The helical coordinates as a measurable equivalence. -/
noncomputable def mequiv : (Idx S → ℝ) ≃ᵐ V S :=
  (Helical.equiv hS h0).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

lemma mequiv_apply (x : Idx S → ℝ) : ((mequiv hS h0 x : V S) : St S) = toSt x := rfl

/-- The pulled-back Haar measure. -/
noncomputable def pull : Measure (Idx S → ℝ) := μ.map (mequiv hS h0).symm

instance : (pull hS h0 μ).IsAddHaarMeasure :=
  ContinuousLinearEquiv.isAddHaarMeasure_map
    ((Helical.equiv hS h0).toContinuousLinearEquiv.symm) μ

/-- The scale of the Haar measure `μ` in helical coordinates. -/
noncomputable def scale : ℝ≥0 := Measure.addHaarScalarFactor (pull hS h0 μ) volume

lemma scale_pos : 0 < scale hS h0 μ := by
  have : (pull hS h0 μ) ≠ 0 := NeZero.ne _
  rw [scale]
  refine pos_iff_ne_zero.mpr fun h => this ?_
  rw [Measure.isAddLeftInvariant_eq_smul (pull hS h0 μ) volume, h, zero_smul]

/-- **Change of variables**: `∫ f dμ = s ∫ f(Ψx) dx`. -/
lemma lintegral_eq (f : V S → ℝ≥0∞) :
    ∫⁻ w, f w ∂μ = (scale hS h0 μ : ℝ≥0∞) * ∫⁻ x, f (mequiv hS h0 x) := by
  have h1 : ∫⁻ x, f (mequiv hS h0 x) ∂(pull hS h0 μ) = ∫⁻ w, f w ∂μ := by
    rw [pull, lintegral_map_equiv]; simp
  rw [← h1, Measure.isAddLeftInvariant_eq_smul (pull hS h0 μ) volume, lintegral_smul_measure]
  rfl

/-- **Change of variables** for Bochner integrals. -/
lemma integral_eq (f : V S → ℝ) :
    ∫ w, f w ∂μ = (scale hS h0 μ : ℝ) * ∫ x, f (mequiv hS h0 x) := by
  have h1 : ∫ x, f (mequiv hS h0 x) ∂(pull hS h0 μ) = ∫ w, f w ∂μ := by
    rw [pull, integral_map_equiv]; simp
  rw [← h1, Measure.isAddLeftInvariant_eq_smul (pull hS h0 μ) volume,
    integral_smul_nnreal_measure]
  rfl

lemma integrable_of_comp {f : V S → ℝ} (hf : Integrable fun x => f (mequiv hS h0 x)) :
    Integrable f μ := by
  rw [← MeasurableEquiv.map_map_symm (ν := μ) (mequiv hS h0)]
  change Integrable f ((pull hS h0 μ).map (mequiv hS h0))
  rw [integrable_map_equiv, Measure.isAddLeftInvariant_eq_smul (pull hS h0 μ) volume]
  exact hf.smul_measure_nnreal

end Transfer

/-! ### Kraichnan's absolute equilibria: finiteness and the partition function -/

section Equilibrium

open GalerkinEnergy GalerkinExistence Helical GalerkinLiouville

variable {S : Finset Wave} (hS : NegStable S) (h0 : (0 : Wave) ∉ S)
  (μ : Measure (V S)) [μ.IsAddHaarMeasure]

/-- The Gibbs density `e^{−αE − βH}` of Kraichnan's absolute equilibrium. -/
noncomputable def gibbs (α β : ℝ) (w : V S) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(α * En S w + β * Hel S w)))

/-- The partition function `Z(α, β) = ∫ e^{−αE − βH} dμ`. -/
noncomputable def Z (α β : ℝ) : ℝ≥0∞ := ∫⁻ w, gibbs α β w ∂μ

lemma gibbs_mequiv (α β : ℝ) (x : Idx S → ℝ) :
    gibbs α β (mequiv hS h0 x) = ENNReal.ofReal (gauss (coef (S := S) α β) x) := by
  rw [gibbs, gauss]
  congr 3
  exact quad_toSt hS h0 α β x

lemma Z_eq (α β : ℝ) :
    Z μ α β = (scale hS h0 μ : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (gauss (coef (S := S) α β) x) := by
  rw [Z, lintegral_eq hS h0 μ]
  simp only [gibbs_mequiv]

include h0 in
lemma coef_pos_iff (α β : ℝ) (k : {k // k ∈ half S}) :
    (∀ j, 0 < coef α β (k, j)) ↔ |β| * kap k < α := by
  have hN := nrm_pos (ne_zero_of_mem h0 (mem_half.mp k.2).1)
  have hκ : 0 ≤ kap k := Real.sqrt_nonneg _
  simp only [coef]
  constructor
  · intro h
    have h0' := (pos_iff_pos_of_mul_pos (h 0)).mp (by positivity)
    have h2 := (pos_iff_pos_of_mul_pos (h 2)).mp (by positivity)
    simp [sg] at h0' h2
    rw [← abs_of_nonneg hκ, ← abs_mul]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro h j
    rw [← abs_of_nonneg hκ, ← abs_mul] at h
    have := abs_lt.mp h
    apply mul_pos (by positivity)
    fin_cases j <;> simp [sg] <;> linarith

include hS h0 in
lemma all_coef_pos_iff (α β : ℝ) :
    (∀ i, 0 < coef (S := S) α β i) ↔ ∀ k ∈ S, |β| * kap k < α := by
  constructor
  · intro h k hk
    by_cases hp : Pos k
    · exact (coef_pos_iff h0 α β ⟨k, mem_half.mpr ⟨hk, hp⟩⟩).mp fun j => h _
    · have hm : -k ∈ half S :=
        mem_half.mpr ⟨hS k hk, (pos_neg_iff (ne_zero_of_mem h0 hk)).mpr hp⟩
      have := (coef_pos_iff h0 α β ⟨-k, hm⟩).mp fun j => h _
      rwa [kap_neg] at this
  · rintro h ⟨k, j⟩
    exact (coef_pos_iff h0 α β k).mpr (h k (mem_half.mp k.2).1) j

include hS h0 in
/-- **Kraichnan's realisability condition**: the absolute equilibrium `e^{−αE − βH} dμ` is a
finite measure iff `α > |β| |k|` for every mode `k ∈ S`. -/
theorem isFiniteMeasure_iff (α β : ℝ) :
    IsFiniteMeasure (μ.withDensity (gibbs α β)) ↔ ∀ k ∈ S, |β| * kap k < α := by
  rw [isFiniteMeasure_withDensity_iff, ← all_coef_pos_iff hS h0, ← lintegral_gauss_ne_top_iff]
  change Z μ α β ≠ ⊤ ↔ _
  rw [Z_eq hS h0, ne_eq, ENNReal.mul_eq_top, not_or, not_and_or, not_and_or]
  have hs : (scale hS h0 μ : ℝ≥0∞) ≠ 0 := by exact_mod_cast (scale_pos hS h0 μ).ne'
  simp [hs]

lemma sub_sq_pos {α β κ : ℝ} (hκ : 0 ≤ κ) (h : |β| * κ < α) : 0 < α ^ 2 - β ^ 2 * κ ^ 2 := by
  have h1 : 0 ≤ |β| * κ := mul_nonneg (abs_nonneg _) hκ
  have h2 : (|β| * κ) ^ 2 < α ^ 2 := pow_lt_pow_left₀ h h1 (by norm_num)
  have h3 : (|β| * κ) ^ 2 = β ^ 2 * κ ^ 2 := by rw [mul_pow, sq_abs]
  linarith

lemma ksq_sub_pos {α β : ℝ} {k : Wave} (h : |β| * kap k < α) : 0 < α ^ 2 - β ^ 2 * ksq k := by
  rw [← kap_sq_real]; exact sub_sq_pos (Real.sqrt_nonneg _) h

include hS h0 in
/-- **The partition function as a product over pairs of modes**:
`Z(α, β) = s ∏_{k ∈ half S} π² / (4N_k² (α² − β²|k|²))`, with `s` the scale of `μ`. -/
theorem Z_toReal {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) :
    (Z μ α β).toReal = (scale hS h0 μ : ℝ) *
      ∏ k : {k // k ∈ half S}, π ^ 2 / (4 * nrm k ^ 2 * (α ^ 2 - β ^ 2 * ksq k)) := by
  have hc := (all_coef_pos_iff hS h0 α β).mpr hα
  rw [Z_eq hS h0, lintegral_gauss _ hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (prod_nonneg fun i _ => Real.sqrt_nonneg _), ENNReal.coe_toReal]
  congr 1
  rw [Fintype.prod_prod_type]
  refine Fintype.prod_congr _ _ fun k => ?_
  have hk := (mem_half.mp k.2).1
  have hN := nrm_pos (ne_zero_of_mem h0 hk)
  have hab := abs_lt.mp (show |β * kap k| < α by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ kap k from Real.sqrt_nonneg _)]; exact hα k hk)
  have hp : 0 < α + β * kap k := by linarith [hab.1]
  have hm : 0 < α - β * kap k := by linarith [hab.2]
  have e1 : √(π / (2 * nrm k * (α + β * kap k))) * √(π / (2 * nrm k * (α + β * kap k))) =
      π / (2 * nrm k * (α + β * kap k)) := Real.mul_self_sqrt (by positivity)
  have e2 : √(π / (2 * nrm k * (α - β * kap k))) * √(π / (2 * nrm k * (α - β * kap k))) =
      π / (2 * nrm k * (α - β * kap k)) := Real.mul_self_sqrt (by positivity)
  simp only [Fin.prod_univ_four, coef, sg_zero, sg_one, sg_two, sg_three, one_mul, neg_mul,
    ← sub_eq_add_neg]
  calc √(π / (2 * nrm k * (α + β * kap k))) * √(π / (2 * nrm k * (α + β * kap k))) *
        √(π / (2 * nrm k * (α - β * kap k))) * √(π / (2 * nrm k * (α - β * kap k)))
      = (√(π / (2 * nrm k * (α + β * kap k))) * √(π / (2 * nrm k * (α + β * kap k)))) *
        (√(π / (2 * nrm k * (α - β * kap k))) * √(π / (2 * nrm k * (α - β * kap k)))) := by
        ring
    _ = (π / (2 * nrm k * (α + β * kap k))) * (π / (2 * nrm k * (α - β * kap k))) := by
        rw [e1, e2]
    _ = π ^ 2 / (4 * nrm k ^ 2 * (α ^ 2 - β ^ 2 * ksq k)) := by
        have hd := sub_sq_pos (Real.sqrt_nonneg _) (hα k hk)
        have h1 : 0 < 2 * nrm k * (α + β * kap k) * (2 * nrm k * (α - β * kap k)) :=
          mul_pos (mul_pos (by positivity) hp) (mul_pos (by positivity) hm)
        have h2 : 0 < 4 * nrm k ^ 2 * (α ^ 2 - β ^ 2 * kap k ^ 2) := mul_pos (by positivity) hd
        rw [← kap_sq_real, div_mul_div_comm, div_eq_div_iff h1.ne' h2.ne']
        ring

include hS h0 in
/-- **`Z(α, β) ∏_{k ∈ half S} (α² − β²|k|²) = Z(1, 0)`**: the dependence of the partition
function on the inverse temperatures is a product over the modes, independent of the
normalisation of `μ`. -/
theorem Z_mul_prod {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) :
    (Z μ α β).toReal * ∏ k ∈ half S, (α ^ 2 - β ^ 2 * ksq k) = (Z μ 1 0).toReal := by
  have h10 : ∀ k ∈ S, |(0 : ℝ)| * kap k < 1 := by simp
  rw [Z_toReal hS h0 μ hα, Z_toReal hS h0 μ h10, ← prod_coe_sort (half S), mul_assoc,
    ← prod_mul_distrib]
  congr 1
  refine Fintype.prod_congr _ _ fun k => ?_
  have hd := ksq_sub_pos (hα k (mem_half.mp k.2).1)
  have hN := nrm_pos (ne_zero_of_mem h0 (mem_half.mp k.2).1)
  field_simp
  ring

include hS h0 in
/-- **The symmetric form**: `Z(α, β)² ∏_{k ∈ S} (α² − β²|k|²) = Z(1, 0)²`. -/
theorem Z_sq_mul_prod {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) :
    (Z μ α β).toReal ^ 2 * ∏ k ∈ S, (α ^ 2 - β ^ 2 * ksq k) = (Z μ 1 0).toReal ^ 2 := by
  rw [prod_split hS h0, ← Z_mul_prod hS h0 μ hα]
  simp only [GalerkinExistence.ksq_neg, ← sq, prod_pow]
  ring

end Equilibrium

/-! ### Kraichnan's spectra, mode by mode -/

section Spectrum

open GalerkinEnergy GalerkinExistence GalerkinHelicity Helical GalerkinLiouville

variable {S : Finset Wave} (hS : NegStable S) (h0 : (0 : Wave) ∉ S)
  (μ : Measure (V S)) [μ.IsAddHaarMeasure]

/-- The real Gibbs weight `e^{−αE − βH}`. -/
noncomputable def gR (α β : ℝ) (w : V S) : ℝ := Real.exp (-(α * En S w + β * Hel S w))

/-- The energy `|û_k|²` of the mode `k`. -/
noncomputable def modeE (k : Wave) (w : V S) : ℝ := ∑ i, ‖extZ (w : St S) k i‖ ^ 2

/-- The helicity `Re(û_k · conj ω̂_k)` of the mode `k`. -/
noncomputable def modeH (k : Wave) (w : V S) : ℝ :=
  (dot (extZ (w : St S) k) (star (vort k (extZ (w : St S) k)))).re

lemma gR_mequiv (α β : ℝ) (x : Idx S → ℝ) :
    gR α β (mequiv hS h0 x) = gauss (coef (S := S) α β) x := by
  rw [gR, gauss]
  congr 2
  exact quad_toSt hS h0 α β x

lemma modeE_neg (w : V S) (k : Wave) : modeE (-k) w = modeE k w := by
  rw [modeE, modeE, (mem_V.mp w.2).real k]
  simp

lemma modeH_neg (w : V S) (k : Wave) : modeH (-k) w = modeH k w := by
  rw [modeH, modeH, (mem_V.mp w.2).real k, star_vort, neg_neg, star_star,
    dot_comm (star _) (vort k _), re_dot_star_comm (vort k _) _]

/-- The weights of `|û_K|²` in helical coordinates. -/
noncomputable def wE (K : {k // k ∈ half S}) (i : Idx S) : ℝ := if i.1 = K then nrm K else 0

/-- The weights of the helicity of `K` in helical coordinates. -/
noncomputable def wH (K : {k // k ∈ half S}) (i : Idx S) : ℝ :=
  if i.1 = K then nrm K * kap K * sg i.2 else 0

lemma sum_w_mul (K : {k // k ∈ half S}) (a : Fin 4 → ℝ) (x : Idx S → ℝ) :
    ∑ i : Idx S, (if i.1 = K then a i.2 else 0) * x i ^ 2 = ∑ j, a j * x (K, j) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

lemma sum_w_div (K : {k // k ∈ half S}) (a : Fin 4 → ℝ) (c : Idx S → ℝ) :
    ∑ i : Idx S, (if i.1 = K then a i.2 else 0) / c i = ∑ j, a j / c (K, j) := by
  rw [Fintype.sum_prod_type]
  simp only [ite_div, zero_div]
  rw [Finset.sum_comm]
  simp

include h0 in
lemma modeE_mequiv (K : {k // k ∈ half S}) (x : Idx S → ℝ) :
    modeE K (mequiv hS h0 x) = ∑ i, wE K i * x i ^ 2 := by
  have hK := (mem_half.mp K.2).1
  rw [modeE, mequiv_apply, extZ_toSt x hK, field_coe, ← re_dot_star, amp_dot_star]
  simp only [wE]
  rw [sum_w_mul K (fun _ => nrm K) x, Fin.sum_univ_four]
  simp [zp, zm, Complex.normSq_mk]
  ring

include h0 in
lemma modeH_mequiv (K : {k // k ∈ half S}) (x : Idx S → ℝ) :
    modeH K (mequiv hS h0 x) = ∑ i, wH K i * x i ^ 2 := by
  have hK := (mem_half.mp K.2).1
  rw [modeH, mequiv_apply, extZ_toSt x hK, field_coe, amp_dot_star_vort]
  simp only [wH]
  rw [sum_w_mul K (fun j => nrm K * kap K * sg j) x, Fin.sum_univ_four]
  simp [zp, zm, Complex.normSq_mk]
  ring

lemma integral_gR (α β : ℝ) :
    ∫ w, gR α β w ∂μ = (scale hS h0 μ : ℝ) * ∫ x, gauss (coef (S := S) α β) x := by
  rw [integral_eq hS h0 μ]
  simp only [gR_mequiv]

include hS h0 in
/-- The mean of a diagonal quadratic observable under the absolute equilibrium. -/
lemma integral_quad_mul_gR {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) (F : V S → ℝ)
    (w : Idx S → ℝ) (hF : ∀ x, F (mequiv hS h0 x) = ∑ i, w i * x i ^ 2) :
    ∫ v, F v * gR α β v ∂μ = (∑ i, w i / (2 * coef α β i)) * ∫ v, gR α β v ∂μ := by
  have hc := (all_coef_pos_iff hS h0 α β).mpr hα
  rw [integral_eq hS h0 μ, integral_gR hS h0 μ]
  simp only [hF, gR_mequiv]
  rw [integral_quad_mul_gauss _ hc]
  ring

include hS h0 in
lemma integrable_quad_mul_gR {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) (F : V S → ℝ)
    (w : Idx S → ℝ) (hF : ∀ x, F (mequiv hS h0 x) = ∑ i, w i * x i ^ 2) :
    Integrable (fun v => F v * gR α β v) μ := by
  have hc := (all_coef_pos_iff hS h0 α β).mpr hα
  refine integrable_of_comp hS h0 μ ?_
  simp only [hF, gR_mequiv]
  exact integrable_quad_mul_gauss _ hc w

lemma half_or_neg {k : Wave} (hk : k ∈ S) (h0 : (0 : Wave) ∉ S) (hS : NegStable S) :
    k ∈ half S ∨ -k ∈ half S := by
  by_cases hp : Pos k
  · exact Or.inl (mem_half.mpr ⟨hk, hp⟩)
  · exact Or.inr (mem_half.mpr ⟨hS k hk, (pos_neg_iff (ne_zero_of_mem h0 hk)).mpr hp⟩)

include hS h0 in
/-- **Kraichnan's energy spectrum, mode by mode**: under the absolute equilibrium, the mean
energy of the mode `k` is `⟨|û_k|²⟩ = α/(α² − β²|k|²)`. -/
theorem integral_modeE {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) {k : Wave} (hk : k ∈ S) :
    ∫ v, modeE k v * gR α β v ∂μ = α / (α ^ 2 - β ^ 2 * ksq k) * ∫ v, gR α β v ∂μ := by
  have key : ∀ K : {k // k ∈ half S}, ∫ v, modeE K v * gR α β v ∂μ =
      α / (α ^ 2 - β ^ 2 * ksq K) * ∫ v, gR α β v ∂μ := by
    intro K
    rw [integral_quad_mul_gR hS h0 μ hα _ (wE K) (modeE_mequiv hS h0 K)]
    congr 1
    simp only [wE]
    rw [sum_w_div K (fun _ => nrm K), Fin.sum_univ_four]
    have hK := (mem_half.mp K.2).1
    have hN := nrm_pos (ne_zero_of_mem h0 hK)
    have hab := abs_lt.mp (show |β * kap K| < α by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ kap K from Real.sqrt_nonneg _)]; exact hα K hK)
    have hp : 0 < α + β * kap K := by linarith [hab.1]
    have hm : 0 < α - β * kap K := by linarith [hab.2]
    simp only [coef, sg_zero, sg_one, sg_two, sg_three, one_mul, neg_mul, ← sub_eq_add_neg]
    have hd := (sub_sq_pos (κ := kap K) (Real.sqrt_nonneg _) (hα K hK)).ne'
    have hp' := hp.ne'
    have hm' := hm.ne'
    rw [← kap_sq_real, eq_div_iff hd]
    field_simp
    ring
  rcases half_or_neg hk h0 hS with h | h
  · exact key ⟨k, h⟩
  · have := key ⟨-k, h⟩
    simp only [modeE_neg, GalerkinExistence.ksq_neg] at this
    exact this

lemma helicity_alg {N κ α β : ℝ} (hN : N ≠ 0) (hp : α + β * κ ≠ 0) (hm : α - β * κ ≠ 0) :
    N * κ / (2 * (2 * N * (α + β * κ))) + N * κ / (2 * (2 * N * (α + β * κ))) +
      -(N * κ) / (2 * (2 * N * (α - β * κ))) + -(N * κ) / (2 * (2 * N * (α - β * κ))) =
      -(β * κ ^ 2) / (α ^ 2 - β ^ 2 * κ ^ 2) := by
  have h1 : 2 * (2 * N * (α + β * κ)) ≠ 0 := by simp [hN, hp]
  have h2 : 2 * (2 * N * (α - β * κ)) ≠ 0 := by simp [hN, hm]
  rw [show α ^ 2 - β ^ 2 * κ ^ 2 = (α + β * κ) * (α - β * κ) by ring,
    div_add_div _ _ h1 h1, div_add_div _ _ (mul_ne_zero h1 h1) h2,
    div_add_div _ _ (mul_ne_zero (mul_ne_zero h1 h1) h2) h2,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h1) h2) h2) (mul_ne_zero hp hm)]
  ring

include hS h0 in
/-- **Kraichnan's helicity spectrum, mode by mode**:
`⟨Re(û_k · conj ω̂_k)⟩ = −β|k|²/(α² − β²|k|²)`. -/
theorem integral_modeH {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) {k : Wave} (hk : k ∈ S) :
    ∫ v, modeH k v * gR α β v ∂μ =
      -(β * ksq k) / (α ^ 2 - β ^ 2 * ksq k) * ∫ v, gR α β v ∂μ := by
  have key : ∀ K : {k // k ∈ half S}, ∫ v, modeH K v * gR α β v ∂μ =
      -(β * ksq K) / (α ^ 2 - β ^ 2 * ksq K) * ∫ v, gR α β v ∂μ := by
    intro K
    rw [integral_quad_mul_gR hS h0 μ hα _ (wH K) (modeH_mequiv hS h0 K)]
    congr 1
    simp only [wH]
    rw [sum_w_div K (fun j => nrm K * kap K * sg j), Fin.sum_univ_four]
    have hK := (mem_half.mp K.2).1
    have hN := nrm_pos (ne_zero_of_mem h0 hK)
    have hab := abs_lt.mp (show |β * kap K| < α by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ kap K from Real.sqrt_nonneg _)]; exact hα K hK)
    have hp : 0 < α + β * kap K := by linarith [hab.1]
    have hm : 0 < α - β * kap K := by linarith [hab.2]
    simp only [coef, sg_zero, sg_one, sg_two, sg_three, one_mul, neg_mul, ← sub_eq_add_neg,
      mul_one, mul_neg]
    rw [← kap_sq_real]
    exact helicity_alg hN.ne' hp.ne' hm.ne'
  rcases half_or_neg hk h0 hS with h | h
  · exact key ⟨k, h⟩
  · have := key ⟨-k, h⟩
    simp only [modeH_neg, GalerkinExistence.ksq_neg] at this
    exact this

include hS h0 in
lemma integrable_modeE {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) {k : Wave} (hk : k ∈ S) :
    Integrable (fun v => modeE k v * gR α β v) μ := by
  rcases half_or_neg hk h0 hS with h | h
  · exact integrable_quad_mul_gR hS h0 μ hα _ _ (modeE_mequiv hS h0 ⟨k, h⟩)
  · have := integrable_quad_mul_gR hS h0 μ hα _ _ (modeE_mequiv hS h0 ⟨-k, h⟩)
    simpa only [modeE_neg] using this

include hS h0 in
/-- **The energy spectrum of a set of modes**: `⟨∑_{k ∈ T} |û_k|²⟩ = ∑_{k ∈ T} α/(α² − β²|k|²)`. -/
theorem integral_sum_modeE {α β : ℝ} (hα : ∀ k ∈ S, |β| * kap k < α) {T : Finset Wave}
    (hT : T ⊆ S) :
    ∫ v, (∑ k ∈ T, modeE k v) * gR α β v ∂μ =
      (∑ k ∈ T, α / (α ^ 2 - β ^ 2 * ksq k)) * ∫ v, gR α β v ∂μ := by
  simp_rw [sum_mul]
  rw [integral_finsetSum _ fun k hk => integrable_modeE hS h0 μ hα (hT hk)]
  exact sum_congr rfl fun k hk => integral_modeE hS h0 μ hα (hT hk)

end Spectrum

/-! ### Lattice balls: the shells of `ℤ³` weighted by `r₃(n)` -/

section Ball

open GalerkinEnergy GalerkinExistence Helical LatticeShells LatticeGalerkin

/-- A product over the lattice ball of a function of `|k|²` is a product over shells with
exponents `r₃(n)`. -/
theorem prod_ball_eq (N : ℕ) (f : ℕ → ℝ) :
    ∏ k ∈ ball N, f (normSq k) = ∏ n ∈ Icc 1 N, f n ^ r3 n := by
  rw [← prod_fiberwise_of_maps_to (g := normSq) (t := Icc 1 N) fun k hk => mapsTo_ball N k hk]
  refine prod_congr rfl fun n hn => ?_
  have e : (ball N).filter (fun k => normSq k = n) = shell n := by
    ext k
    simp only [mem_filter, mem_ball, mem_shell_iff]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨mem_Icc.mp hn, rfl⟩
  rw [prod_congr rfl fun k hk => by rw [(mem_filter.mp hk).2], prod_const, e, r3]

variable {N : ℕ} (μ : Measure (V (ball N))) [μ.IsAddHaarMeasure]

lemma kap_le_of_mem_ball {k : Wave} (hk : k ∈ ball N) : kap k ≤ Real.sqrt N := by
  apply Real.sqrt_le_sqrt
  rw [ksq_eq_normSq]
  exact_mod_cast (mem_ball.mp hk).2

/-- **Kraichnan's partition function on the lattice ball `S_N`**: for `α > |β|√N`,

  `Z(α, β)² ∏_{n=1}^N (α² − β² n)^{r₃(n)} = Z(1, 0)²`,

so the shell `|k|² = n` enters with the multiplicity `r₃(n)`, the `n`-th coefficient of `θ³`
(`LatticeShells.hasSum_r3`). -/
theorem Z_ball {α β : ℝ} (hα : |β| * Real.sqrt N < α) :
    (Kraichnan.Z μ α β).toReal ^ 2 * ∏ n ∈ Icc 1 N, (α ^ 2 - β ^ 2 * n) ^ r3 n =
      (Kraichnan.Z μ 1 0).toReal ^ 2 := by
  have hk : ∀ k ∈ ball N, |β| * kap k < α := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (kap_le_of_mem_ball hk) (abs_nonneg _)) hα
  rw [← Z_sq_mul_prod (negStable_ball N) (zero_notMem_ball N) μ hk,
    ← prod_ball_eq N (fun n => α ^ 2 - β ^ 2 * n)]
  simp only [ksq_eq_normSq]

/-- **The shell exponents are class numbers for `N < 32`**: with Gauss's formula
`r₃(n) = 12(H(4n) − 2H(n))` (`LatticeShells.r3_eq_hurwitz`, TauCeti's Hurwitz class numbers),

  `Z(α, β)² ∏_{n=1}^N (α² − β² n)^{12(H(4n) − 2H(n))} = Z(1, 0)²`. -/
theorem Z_ball_hurwitz (hN : N < 32) {α β : ℝ} (hα : |β| * Real.sqrt N < α) :
    (Kraichnan.Z μ α β).toReal ^ 2 * ∏ n ∈ Icc 1 N, (α ^ 2 - β ^ 2 * n) ^
      ((12 * (TauCeti.hurwitzClassNumber (4 * n) - 2 * TauCeti.hurwitzClassNumber n) : ℚ) : ℝ) =
      (Kraichnan.Z μ 1 0).toReal ^ 2 := by
  rw [← Z_ball μ hα]
  congr 1
  refine prod_congr rfl fun n hn => ?_
  have hn' : n < 32 := lt_of_le_of_lt (mem_Icc.mp hn).2 hN
  rw [← r3_eq_hurwitz hn']
  push_cast
  exact Real.rpow_natCast _ _

/-- **Kraichnan's shell spectrum on `S_N`**: for `1 ≤ n ≤ N` and `α > |β|√N`, the energy of the
shell `|k|² = n` has Gibbs mean `r₃(n) · α/(α² − β² n)`:

  `∫ (∑_{|k|² = n} |û_k|²) e^{−αE − βH} dμ = r₃(n) · α/(α² − β² n) · ∫ e^{−αE − βH} dμ`.

At `β = 0` the shell spectrum is `r₃(n)/α`, the `n`-th coefficient of `(θ³ − 1)/α`. -/
theorem integral_shell_modeE {α β : ℝ} (hα : |β| * Real.sqrt N < α) {n : ℕ}
    (hn : n ∈ Icc 1 N) :
    ∫ v, (∑ k ∈ shell n, modeE k v) * gR α β v ∂μ =
      (r3 n * (α / (α ^ 2 - β ^ 2 * n))) * ∫ v, gR α β v ∂μ := by
  have hk : ∀ k ∈ ball N, |β| * kap k < α := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (kap_le_of_mem_ball hk) (abs_nonneg _)) hα
  have hT : shell n ⊆ ball N := fun k hk => by
    have h1 := (mem_Icc.mp hn).1
    rw [mem_ball, mem_shell_iff.mp hk]
    exact ⟨by omega, (mem_Icc.mp hn).2⟩
  rw [integral_sum_modeE (negStable_ball N) (zero_notMem_ball N) μ hk hT,
    sum_congr rfl fun k hk => by rw [ksq_eq_normSq, mem_shell_iff.mp hk], sum_const,
    nsmul_eq_mul, r3]

end Ball

/-! ### Conditional measures on the level sets of a conserved quantity -/

section Disintegration

open ProbabilityTheory

variable {Ω A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace A] (ν : Measure Ω) [IsFiniteMeasure ν] (f : Ω → A)

/-- The joint law of `(f, id)` under `ν`. -/
noncomputable def graphLaw : Measure (A × Ω) := ν.map fun w => (f w, w)

instance : IsFiniteMeasure (graphLaw ν f) := by unfold graphLaw; infer_instance

/-- **The conditional measures of `ν` on the level sets of `f`**: the disintegration kernel
(`Measure.condKernel`) of the joint law of `(f, id)`. -/
noncomputable def levelMeasure : Kernel A Ω := (graphLaw ν f).condKernel

instance : IsMarkovKernel (levelMeasure ν f) := by unfold levelMeasure; infer_instance

variable {ν f}

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure ν] in
lemma fst_graphLaw (hf : Measurable f) : (graphLaw ν f).fst = ν.map f :=
  Measure.fst_map_prodMk hf measurable_id

lemma levelMeasure_compProd (hf : Measurable f) :
    ν.map f ⊗ₘ levelMeasure ν f = graphLaw ν f := by
  rw [← fst_graphLaw hf, levelMeasure]
  exact Measure.disintegrate _ _

/-- The conditional measures are carried by the level sets: for `ν.map f`-almost every `a`,
`levelMeasure ν f a` is a probability measure on `{f = a}`. -/
theorem levelMeasure_ne_ae [MeasurableEq A] (hf : Measurable f) :
    ∀ᵐ a ∂(ν.map f), levelMeasure ν f a {w | f w ≠ a} = 0 := by
  have hs : MeasurableSet {p : A × Ω | f p.2 ≠ p.1} :=
    (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst).compl
  have hg : Measurable fun w : Ω => (f w, w) := hf.prodMk measurable_id
  have h1 : graphLaw ν f {p : A × Ω | f p.2 ≠ p.1} = 0 := by
    rw [graphLaw, Measure.map_apply hg hs]
    convert measure_empty (μ := ν)
    ext w
    simp
  rw [← levelMeasure_compProd hf, Measure.compProd_apply hs,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)] at h1
  filter_upwards [h1] with a ha using ha

/-- **The conditional measures are invariant**: if `φ` preserves `ν` and `f ∘ φ = f`, then `φ`
preserves `levelMeasure ν f a` for `ν.map f`-almost every `a` (uniqueness of disintegration). -/
theorem map_levelMeasure_ae (hf : Measurable f) {φ : Ω → Ω} (hφ : MeasurePreserving φ ν ν)
    (hinv : ∀ w, f (φ w) = f w) :
    ∀ᵐ a ∂(ν.map f), (levelMeasure ν f a).map φ = levelMeasure ν f a := by
  have hg : Measurable fun w => (f w, w) := hf.prodMk measurable_id
  have hm : Measurable (Prod.map id φ : A × Ω → A × Ω) := measurable_id.prodMap hφ.measurable
  have hρ : (graphLaw ν f).map (Prod.map id φ) = graphLaw ν f := by
    have e : (Prod.map id φ ∘ fun w => (f w, w)) = (fun w => (f w, w)) ∘ φ := by
      funext w
      simp [hinv]
    rw [graphLaw, Measure.map_map hm hg, e, ← Measure.map_map hg hφ.measurable, hφ.map_eq]
  have hκ : graphLaw ν f = (graphLaw ν f).fst ⊗ₘ (levelMeasure ν f).map φ := by
    ext s hs
    rw [Measure.compProd_apply hs]
    conv_lhs => rw [← hρ, Measure.map_apply hm hs, ← levelMeasure_compProd hf,
      Measure.compProd_apply (hm hs)]
    rw [fst_graphLaw hf]
    refine lintegral_congr fun a => ?_
    rw [Kernel.map_apply' _ hφ.measurable _ (measurable_prodMk_left hs)]
    rfl
  have h := eq_condKernel_of_measure_eq_compProd _ hκ
  rw [fst_graphLaw hf] at h
  filter_upwards [h] with a ha
  rw [← Kernel.map_apply _ hφ.measurable]
  exact ha

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure ν] in
lemma map_withDensity_comp (hf : Measurable f) {g : A → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity (g ∘ f)).map f = (ν.map f).withDensity g := by
  ext t ht
  rw [Measure.map_apply hf ht, withDensity_apply _ (hf ht), withDensity_apply _ ht,
    setLIntegral_map ht hg hf]
  rfl

/-- **A density that is a function of `f` does not change the conditional measures**: if
`ν' = g(f) ν`, then `levelMeasure ν' f a = levelMeasure ν f a` for `ν'.map f`-almost every `a`.
-/
theorem levelMeasure_withDensity_ae (hf : Measurable f) {g : A → ℝ≥0∞} (hg : Measurable g)
    {ν' : Measure Ω} [IsFiniteMeasure ν'] (hν' : ν' = ν.withDensity (g ∘ f)) :
    ∀ᵐ a ∂(ν'.map f), levelMeasure ν' f a = levelMeasure ν f a := by
  subst hν'
  have hφ : Measurable fun w : Ω => (f w, w) := hf.prodMk measurable_id
  have hκ : graphLaw (ν.withDensity (g ∘ f)) f =
      (graphLaw (ν.withDensity (g ∘ f)) f).fst ⊗ₘ levelMeasure ν f := by
    ext s hs
    have hgs : Measurable (s.indicator fun p : A × Ω => g p.1) :=
      (hg.comp measurable_fst).indicator hs
    have e1 : graphLaw (ν.withDensity (g ∘ f)) f s = ∫⁻ p in s, g p.1 ∂(graphLaw ν f) := by
      unfold graphLaw
      rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs),
        setLIntegral_map (f := fun p : A × Ω => g p.1) hs (hg.comp measurable_fst) hφ]
      rfl
    rw [e1, ← lintegral_indicator hs, ← levelMeasure_compProd (ν := ν) hf,
      Measure.lintegral_compProd hgs, Measure.compProd_apply hs, fst_graphLaw hf,
      map_withDensity_comp hf hg,
      lintegral_withDensity_eq_lintegral_mul _ hg (Kernel.measurable_kernel_prodMk_left hs)]
    refine lintegral_congr fun a => ?_
    rw [Pi.mul_apply, ← lintegral_indicator_const (measurable_prodMk_left hs)]
    rfl
  have h := eq_condKernel_of_measure_eq_compProd _ hκ
  rw [fst_graphLaw hf] at h
  filter_upwards [h] with a ha
  exact ha.symm

end Disintegration

/-! ### Kraichnan's microcanonical measures -/

section Microcanonical

open GalerkinEnergy GalerkinExistence GalerkinFlow GalerkinLiouville ProbabilityTheory

variable {S : Finset Wave} (hS : NegStable S) (h0 : (0 : Wave) ∉ S)
  (μ : Measure (V S)) [μ.IsAddHaarMeasure]

/-- The energy on the state space. -/
noncomputable def E (w : V S) : ℝ := En S w

/-- Energy and helicity together. -/
noncomputable def EH (w : V S) : ℝ × ℝ := (En S w, Hel S w)

lemma continuous_E : Continuous (E (S := S)) :=
  (contDiff_En (S := S)).continuous.comp continuous_subtypeVal

lemma continuous_EH : Continuous (EH (S := S)) :=
  continuous_E.prodMk ((continuous_Hel (S := S)).comp continuous_subtypeVal)

/-- **The microcanonical measures on the energy spheres** `{E = e}`: the conditional measures of
the Gibbs measure `e^{−αE} dμ` on the level sets of the energy. -/
noncomputable def microE (α : ℝ) [IsFiniteMeasure (μ.withDensity (gibbs α 0))] :
    Kernel ℝ (V S) :=
  levelMeasure (μ.withDensity (gibbs α 0)) E

/-- **Kraichnan's microcanonical measures** on the joint level sets `{E = e, H = h}`: the
conditional measures of the absolute equilibrium `e^{−αE − βH} dμ`. -/
noncomputable def microEH (α β : ℝ) [IsFiniteMeasure (μ.withDensity (gibbs α β))] :
    Kernel (ℝ × ℝ) (V S) :=
  levelMeasure (μ.withDensity (gibbs α β)) EH

include hS h0 in
/-- **The microcanonical measure on almost every energy sphere is carried by the sphere and
preserved by the inviscid flow**. -/
theorem microE_ae (α : ℝ) [IsFiniteMeasure (μ.withDensity (gibbs α 0))] (t : ℝ) :
    ∀ᵐ e ∂((μ.withDensity (gibbs α 0)).map E),
      microE μ α e {w | E w ≠ e} = 0 ∧ (microE μ α e).map (flowMap hS 0 t) = microE μ α e := by
  have hm := continuous_E (S := S).measurable
  filter_upwards [levelMeasure_ne_ae hm, map_levelMeasure_ae hm
    (measurePreserving_absEquilibrium hS h0 μ α 0 t) fun w => En_flowMap_inviscid hS w t]
    with e h1 h2
  exact ⟨h1, h2⟩

include hS h0 in
/-- **Kraichnan's microcanonical measures are carried by the joint level sets and preserved by
the inviscid flow**, for almost every `(e, h)`. -/
theorem microEH_ae (α β : ℝ) [IsFiniteMeasure (μ.withDensity (gibbs α β))] (t : ℝ) :
    ∀ᵐ p ∂((μ.withDensity (gibbs α β)).map EH),
      microEH μ α β p {w | EH w ≠ p} = 0 ∧
        (microEH μ α β p).map (flowMap hS 0 t) = microEH μ α β p := by
  have hm := continuous_EH (S := S).measurable
  filter_upwards [levelMeasure_ne_ae hm, map_levelMeasure_ae hm
    (measurePreserving_absEquilibrium hS h0 μ α β t)
    fun w => by simp only [EH, En_flowMap_inviscid, Hel_flowMap_inviscid]]
    with p h1 h2
  exact ⟨h1, h2⟩

lemma measurable_gibbs (α β : ℝ) : Measurable (gibbs (S := S) α β) := by
  have hc : Continuous fun w : V S => -(α * E w + β * (EH w).2) :=
    ((continuous_E.const_mul α).add ((continuous_snd.comp continuous_EH).const_mul β)).neg
  exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hc).measurable

/-- The relative density `e^{−(α − 1)e − βh}` of two absolute equilibria. -/
noncomputable def relD (α β : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((α - 1) * p.1 + β * p.2)))

lemma measurable_relD (α β : ℝ) : Measurable (relD α β) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
    (((continuous_fst.const_mul (α - 1)).add (continuous_snd.const_mul β)).neg)).measurable

lemma gibbs_eq_mul (α β : ℝ) : gibbs (S := S) α β = gibbs 1 0 * (relD α β ∘ EH) := by
  funext w
  simp only [Pi.mul_apply, Function.comp, gibbs, relD, EH]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

omit [μ.IsAddHaarMeasure] in
/-- **The microcanonical measures do not depend on the temperatures**: conditioning
`e^{−αE − βH} dμ` and `e^{−E} dμ` on the level sets of `(E, H)` gives the same measures for
almost every level. -/
theorem microEH_eq_ae (α β : ℝ) [IsFiniteMeasure (μ.withDensity (gibbs α β))]
    [IsFiniteMeasure (μ.withDensity (gibbs 1 0))] :
    ∀ᵐ p ∂((μ.withDensity (gibbs α β)).map EH), microEH μ α β p = microEH μ 1 0 p := by
  refine levelMeasure_withDensity_ae continuous_EH.measurable (measurable_relD α β) ?_
  rw [← withDensity_mul _ (measurable_gibbs 1 0)
    ((measurable_relD α β).comp continuous_EH.measurable), ← gibbs_eq_mul]

lemma gibbs_eq_mul_E (α : ℝ) :
    gibbs (S := S) α 0 = gibbs 1 0 * ((fun e => relD α 0 (e, 0)) ∘ E) := by
  funext w
  simp only [Pi.mul_apply, Function.comp, gibbs, relD, E]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

omit [μ.IsAddHaarMeasure] in
/-- **The microcanonical measure on an energy sphere does not depend on the temperature**. -/
theorem microE_eq_ae (α : ℝ) [IsFiniteMeasure (μ.withDensity (gibbs α 0))]
    [IsFiniteMeasure (μ.withDensity (gibbs 1 0))] :
    ∀ᵐ e ∂((μ.withDensity (gibbs α 0)).map E), microE μ α e = microE μ 1 e := by
  have hm : Measurable fun e : ℝ => relD α 0 (e, 0) :=
    (measurable_relD α 0).comp (measurable_id.prodMk measurable_const)
  refine levelMeasure_withDensity_ae continuous_E.measurable hm ?_
  rw [← withDensity_mul _ (measurable_gibbs 1 0) (hm.comp continuous_E.measurable),
    ← gibbs_eq_mul_E]

include hS h0 in
/-- **The sublevel sets of the energy have finite volume**: `μ{E ≤ e} ≤ e^e Z(1, 0) < ∞`. -/
theorem measure_E_le_lt_top (e : ℝ) : μ {w | E w ≤ e} < ⊤ := by
  have hZ : Z μ 1 0 ≠ ⊤ := by
    have := (isFiniteMeasure_iff hS h0 μ 1 0).2 fun k _ => by simp
    rw [isFiniteMeasure_withDensity_iff] at this
    exact this
  have hs : MeasurableSet {w : V S | E w ≤ e} :=
    measurableSet_le continuous_E.measurable measurable_const
  calc μ {w | E w ≤ e} = ∫⁻ w in {w | E w ≤ e}, 1 ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ w in {w | E w ≤ e}, ENNReal.ofReal (Real.exp e) * gibbs 1 0 w ∂μ := by
        refine setLIntegral_mono' hs fun w hw => ?_
        rw [gibbs, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.one_le_ofReal.mpr
        apply Real.one_le_exp
        simp only [Set.mem_ofPred_eq, E] at hw
        linarith
    _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp e) * gibbs 1 0 w ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp e) * Z μ 1 0 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Z]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZ.lt_top

end Microcanonical

end TauTrack.S73.Kraichnan
