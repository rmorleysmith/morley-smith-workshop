import TauTrack.YangMills.Partition
import TauTrack.S73.LatticeHeat

/-!
# Two-dimensional `SU(2)` Yang–Mills on the torus: theta and its inversion (S77, 7 Dec 2026)

A toy model, continuing `Partition`. On the torus (`g = 1`) every weight `n^{2−2g}` is `1`, and
the partition function is a theta series. With `θ(τ) = ∑_{n ∈ ℤ} e^{πin²τ}` (Mathlib's
`jacobiTheta`) and `t > 0` the area parameter of `Partition`:

* `hasSum_int_exp_sq`: `∑_{n ∈ ℤ} e^{−tn²} = 2 F_1(t) + 1`, folding `±n` (`F_1 = heatSum 1`).
* `jacobiTheta_eq_heatSum`: `θ(it/π) = 2 F_1(t) + 1`.
* `partitionFn_one_eq_jacobiTheta`: **`Z_1(t) = e^t (θ(it/π) − 1)/2`**.
* `tsum_int_exp_sq_inversion`: **`∑_{n ∈ ℤ} e^{−tn²} = √(π/t) ∑_{m ∈ ℤ} e^{−π²m²/t}`**, the
  inversion `t ↦ π²/t`: Mathlib's `jacobiTheta_S_smul` (Poisson summation), through the corpus's
  `TauTrack.S73.LatticeHeat.jacobiTheta_I_inv`.
* `partitionFn_one_instanton`: **`Z_1(t) = e^t (√(π/t) ∑_{m ∈ ℤ} e^{−π²m²/t} − 1)/2`**.
* `tendsto_sqrt_mul_partitionFn_one`: **`√t Z_1(t) → √π/2` as `t → 0⁺`**.

Reading: the left side of the inversion is the sum over representations (strong coupling: it
converges fast for large `t`); the right side is a sum over `m ∈ ℤ` with Boltzmann weights
`e^{−π²m²/t}`, the classical-solution (instanton) expansion of 2D Yang–Mills, which converges
fast for small `t`. This strong/weak duality on the torus is the Jacobi inversion of
`θ`; the general-genus instanton expansion is Witten's (1992, *Two-dimensional gauge theories
revisited*) [memory] and is not formalised here. At weak coupling `Z_1(t) ~ ½√(π/t)` diverges,
while for `g ≥ 2` the limit is the finite `ζ(2g − 2)` of `Partition`. Classical: Jacobi
(1829) [memory]; Migdal (1975), Witten (1991) [memory].
-/

open Complex Filter Topology
open scoped Real

namespace TauTrack.YangMills

open TauTrack.S73.LatticeHeat

theorem heatTerm_one (t : ℝ) (n : ℕ) :
    heatTerm 1 t (n + 1) = Real.exp (-t * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) := by
  simp only [heatTerm, dimWeight, Nat.cast_one, mul_one, sub_self, zpow_zero, one_mul]
  push_cast
  rfl

/-- **`∑_{n ∈ ℤ} e^{−tn²} = 2 F_1(t) + 1`.** -/
theorem hasSum_int_exp_sq {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2)) (2 * heatSum 1 t + 1) := by
  have h1 : HasSum (fun n : ℕ => Real.exp (-t * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2)) (heatSum 1 t) :=
    (summable_heatTerm 1 ht).hasSum.congr_fun fun n => (heatTerm_one t n).symm
  have h2 : HasSum (fun n : ℕ => Real.exp (-t * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2))
      (heatSum 1 t) := by
    refine h1.congr_fun fun n => ?_
    push_cast
    ring_nf
  have h := HasSum.of_add_one_of_neg_add_one
    (f := fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2)) h1 h2
  convert h using 1
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero]
  ring

/-- `θ(iu)` as the real sum `∑_{n ∈ ℤ} e^{−πun²}`. -/
theorem ofReal_tsum_eq_jacobiTheta {u : ℝ} (hu : 0 < u) :
    ((∑' n : ℤ, Real.exp (-π * u * (n : ℝ) ^ 2) : ℝ) : ℂ) = jacobiTheta (I * u) := by
  rw [Complex.ofReal_tsum, (hasSum_theta hu).tsum_eq]

/-- **`θ(it/π) = 2 F_1(t) + 1`.** -/
theorem jacobiTheta_eq_heatSum {t : ℝ} (ht : 0 < t) :
    jacobiTheta (I * t / π) = 2 * heatSum 1 t + 1 := by
  have h := hasSum_theta (div_pos ht Real.pi_pos)
  have e : I * ((t / π : ℝ) : ℂ) = I * t / π := by
    push_cast
    ring
  rw [e] at h
  have h' := Complex.hasSum_ofReal.mpr (hasSum_int_exp_sq ht)
  refine h.unique (h'.congr_fun fun n => ?_) |>.trans (by push_cast; ring)
  congr 2
  field_simp

/-- **The torus partition function is a theta function: `Z_1(t) = e^t (θ(it/π) − 1)/2`.** -/
theorem partitionFn_one_eq_jacobiTheta {t : ℝ} (ht : 0 < t) :
    (partitionFn 1 t : ℂ) = Real.exp t * (jacobiTheta (I * t / π) - 1) / 2 := by
  rw [jacobiTheta_eq_heatSum ht, partitionFn_eq]
  push_cast
  ring

/-- The instanton sum `∑_{m ∈ ℤ} e^{−π²m²/t}` is `θ(iπ/t)`. -/
theorem ofReal_tsum_instanton {t : ℝ} (ht : 0 < t) :
    ((∑' m : ℤ, Real.exp (-π ^ 2 * (m : ℝ) ^ 2 / t) : ℝ) : ℂ) =
      jacobiTheta (I * ((π / t : ℝ) : ℂ)) := by
  rw [← ofReal_tsum_eq_jacobiTheta (div_pos Real.pi_pos ht)]
  congr 3
  funext m
  congr 1
  field_simp

/-- **Inversion `t ↦ π²/t`: `∑_{n ∈ ℤ} e^{−tn²} = √(π/t) ∑_{m ∈ ℤ} e^{−π²m²/t}`.** -/
theorem tsum_int_exp_sq_inversion {t : ℝ} (ht : 0 < t) :
    ∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) =
      √(π / t) * ∑' m : ℤ, Real.exp (-π ^ 2 * (m : ℝ) ^ 2 / t) := by
  have hu : 0 < π / t := div_pos Real.pi_pos ht
  have hinv := jacobiTheta_I_inv hu
  rw [one_div_div] at hinv
  have e1 : ((∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) : ℝ) : ℂ) =
      jacobiTheta (I * ((t / π : ℝ) : ℂ)) := by
    rw [← ofReal_tsum_eq_jacobiTheta (div_pos ht Real.pi_pos)]
    congr 3
    funext n
    congr 1
    field_simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, e1, ofReal_tsum_instanton ht, hinv, Real.sqrt_eq_rpow]

/-- **The instanton representation of the torus partition function**:
`Z_1(t) = e^t (√(π/t) ∑_{m ∈ ℤ} e^{−π²m²/t} − 1)/2`. -/
theorem partitionFn_one_instanton {t : ℝ} (ht : 0 < t) :
    partitionFn 1 t =
      Real.exp t * (√(π / t) * ∑' m : ℤ, Real.exp (-π ^ 2 * (m : ℝ) ^ 2 / t) - 1) / 2 := by
  rw [← tsum_int_exp_sq_inversion ht, (hasSum_int_exp_sq ht).tsum_eq, partitionFn_eq]
  ring

/-- The instanton sum tends to `1` (only `m = 0` survives) as `t → 0⁺`. -/
theorem tendsto_tsum_instanton :
    Tendsto (fun t : ℝ => ∑' m : ℤ, Real.exp (-π ^ 2 * (m : ℝ) ^ 2 / t)) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun t : ℝ => π / t) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop Real.pi_pos
  have h := (Complex.continuous_re.tendsto 1).comp (tendsto_jacobiTheta_I_mul.comp hlim)
  rw [Complex.one_re] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply]
  rw [← ofReal_tsum_instanton ht, Complex.ofReal_re]

/-- **Weak coupling on the torus: `√t Z_1(t) → √π/2` as `t → 0⁺`.** -/
theorem tendsto_sqrt_mul_partitionFn_one :
    Tendsto (fun t => √t * partitionFn 1 t) (𝓝[>] 0) (𝓝 (√π / 2)) := by
  have hexp : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := (hexp.mul ((tendsto_tsum_instanton.const_mul √π).sub hsqrt)).div_const 2
  rw [mul_one, sub_zero, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  have hs : √t * √(π / t) = √π := by
    rw [← Real.sqrt_mul ht.le]
    congr 1
    field_simp
  rw [partitionFn_one_instanton ht]
  linear_combination
    (-(Real.exp t * ∑' m : ℤ, Real.exp (-π ^ 2 * (m : ℝ) ^ 2 / t)) / 2) * hs

end TauTrack.YangMills
