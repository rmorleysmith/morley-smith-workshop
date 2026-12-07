import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Two-dimensional `SU(2)` Yang–Mills: the partition function (S77, 7 Dec 2026)

A toy model. Two-dimensional Yang–Mills theory with gauge group `SU(2)` on a closed oriented
surface `Σ_g` of genus `g` and area `A` is exactly solvable: by Migdal's lattice construction
(1975) and Witten's analysis (*On quantum gauge theories in two dimensions*, 1991) [memory], the
partition function is a sum over the irreducible representations `R` of the group,
`Z = ∑_R (dim R)^{2−2g} e^{−(e²A/2) C₂(R)}`. For `SU(2)` the irreducibles are the spin-`j`
representations, of dimension `n = 2j + 1` and Casimir `C₂ = j(j+1) = (n² − 1)/4`.

**Normalisation.** We write `t = e²A/8`, so that `(e²A/2) C₂ = t (n² − 1)` and
`Z_g(t) = ∑_{n ≥ 1} n^{2−2g} e^{−t(n²−1)}` (`partitionFn`). The shift `−1` puts the trivial
representation at energy `0`; without it one has the heat sum
`F_g(t) = ∑_{n ≥ 1} n^{2−2g} e^{−t n²}` (`heatSum`), and `Z_g(t) = e^t F_g(t)`
(`partitionFn_eq`). Sums run over `n : ℕ` with the dimension `n + 1`.

* `summable_ymTerm`: the series for `Z_g(t)` converges for every `g` and every `t > 0`.
* `summable_ymTerm_of_two_le`: for `g ≥ 2` it also converges at `t ≥ 0`, including `t = 0`,
  where it is `∑ n^{2−2g}`.
* `tendsto_partitionFn_zeta`: **weak coupling.** For `g ≥ 2`, `Z_g(t) → ζ(2g − 2)` as
  `t → 0⁺` (Mathlib's `riemannZeta` at the natural number `2g − 2`), by Tannery's theorem.
* `tendsto_partitionFn_bernoulli`: the limit is
  `(−1)^g 2^{2g−3} π^{2g−2} B_{2g−2}/(2g−2)!`, a rational multiple of `π^{2g−2}` (Euler).
* `tendsto_partitionFn_two`, `tendsto_partitionFn_three`: `Z_2(t) → π²/6`, `Z_3(t) → π⁴/90`.

Reading: Witten's theorem [memory] identifies the weak-coupling limit `t → 0` with the
symplectic volume of the moduli space `M_g` of flat `SU(2)` connections on `Σ_g`, up to a
normalisation (in his conventions `Vol(M_g) = 2 ζ(2g−2)/(2π²)^{g−1}`). That identification is
cited here, not formalised. For `g = 0, 1` the limit is infinite (`Torus` treats `g = 1`).
The formulas are classical; the file fixes them in Lean as a model to compare with.
-/

open Filter Topology
open scoped Real

namespace TauTrack.YangMills

/-- The weight `d^{2−2g}` of the irreducible representation of dimension `d` on a closed surface
of genus `g`. -/
noncomputable def dimWeight (g d : ℕ) : ℝ := (d : ℝ) ^ (2 - 2 * (g : ℤ))

/-- The term of the representation of dimension `d`: `d^{2−2g} e^{−t(d²−1)}`. -/
noncomputable def ymTerm (g : ℕ) (t : ℝ) (d : ℕ) : ℝ :=
  dimWeight g d * Real.exp (-t * ((d : ℝ) ^ 2 - 1))

/-- The unshifted heat term `d^{2−2g} e^{−t d²}`. -/
noncomputable def heatTerm (g : ℕ) (t : ℝ) (d : ℕ) : ℝ :=
  dimWeight g d * Real.exp (-t * (d : ℝ) ^ 2)

/-- **The partition function** of `SU(2)` Yang–Mills on a surface of genus `g`:
`Z_g(t) = ∑_{n ≥ 1} n^{2−2g} e^{−t(n²−1)}`. -/
noncomputable def partitionFn (g : ℕ) (t : ℝ) : ℝ := ∑' n : ℕ, ymTerm g t (n + 1)

/-- The heat sum `F_g(t) = ∑_{n ≥ 1} n^{2−2g} e^{−t n²}`. -/
noncomputable def heatSum (g : ℕ) (t : ℝ) : ℝ := ∑' n : ℕ, heatTerm g t (n + 1)

/-! ### The weights -/

theorem dimWeight_nonneg (g d : ℕ) : 0 ≤ dimWeight g d := zpow_nonneg (Nat.cast_nonneg _) _

theorem one_le_natCast {d : ℕ} (hd : d ≠ 0) : (1 : ℝ) ≤ d := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd

theorem dimWeight_le_sq (g : ℕ) {d : ℕ} (hd : d ≠ 0) : dimWeight g d ≤ (d : ℝ) ^ 2 := by
  calc dimWeight g d ≤ (d : ℝ) ^ (2 : ℤ) := zpow_le_zpow_right₀ (one_le_natCast hd) (by omega)
    _ = (d : ℝ) ^ 2 := zpow_ofNat _ 2

/-- For `g ≥ 1`, `d^{2−2g} = 1/d^{2g−2}`. -/
theorem dimWeight_eq_one_div {g : ℕ} (hg : 1 ≤ g) (d : ℕ) :
    dimWeight g d = 1 / (d : ℝ) ^ (2 * g - 2) := by
  unfold dimWeight
  rw [show (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]

/-- For `g ≥ 2`, `∑_{n ≥ 1} n^{2−2g}` converges. -/
theorem summable_dimWeight {g : ℕ} (hg : 2 ≤ g) :
    Summable fun n : ℕ => dimWeight g (n + 1) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * g - 2))
  refine h.congr fun n => ?_
  rw [dimWeight_eq_one_div (by omega)]

/-! ### Summability -/

theorem summable_pow_mul_exp_sq (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul k ht)
  refine h.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := one_le_natCast (Nat.succ_ne_zero n)
  nlinarith [mul_nonneg ht.le (mul_nonneg (zero_le_one.trans h1) (sub_nonneg.mpr h1))]

theorem summable_heatTerm (g : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => heatTerm g t (n + 1) := by
  refine (summable_pow_mul_exp_sq 2 ht).of_nonneg_of_le
    (fun n => mul_nonneg (dimWeight_nonneg _ _) (Real.exp_pos _).le) fun n => ?_
  exact mul_le_mul_of_nonneg_right (dimWeight_le_sq g (Nat.succ_ne_zero n)) (Real.exp_pos _).le

theorem ymTerm_eq (g : ℕ) (t : ℝ) (d : ℕ) : ymTerm g t d = Real.exp t * heatTerm g t d := by
  unfold ymTerm heatTerm
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- **`Z_g(t) = e^t F_g(t)`.** -/
theorem partitionFn_eq (g : ℕ) (t : ℝ) : partitionFn g t = Real.exp t * heatSum g t := by
  simp only [partitionFn, heatSum, ymTerm_eq, tsum_mul_left]

/-- **The series for `Z_g(t)` converges for every genus and every `t > 0`.** -/
theorem summable_ymTerm (g : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => ymTerm g t (n + 1) := by
  simpa only [ymTerm_eq] using (summable_heatTerm g ht).mul_left (Real.exp t)

theorem ymTerm_nonneg (g : ℕ) (t : ℝ) (d : ℕ) : 0 ≤ ymTerm g t d :=
  mul_nonneg (dimWeight_nonneg _ _) (Real.exp_pos _).le

theorem ymTerm_le (g : ℕ) {t : ℝ} (ht : 0 ≤ t) {d : ℕ} (hd : d ≠ 0) :
    ymTerm g t d ≤ dimWeight g d := by
  have h1 := one_le_natCast hd
  have hd2 : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
  have he : Real.exp (-t * ((d : ℝ) ^ 2 - 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ht hd2])
  calc ymTerm g t d ≤ dimWeight g d * 1 := mul_le_mul_of_nonneg_left he (dimWeight_nonneg _ _)
    _ = dimWeight g d := mul_one _

/-- **For `g ≥ 2` the series for `Z_g(t)` converges for every `t ≥ 0`.** -/
theorem summable_ymTerm_of_two_le {g : ℕ} (hg : 2 ≤ g) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun n : ℕ => ymTerm g t (n + 1) :=
  (summable_dimWeight hg).of_nonneg_of_le (fun _ => ymTerm_nonneg _ _ _)
    fun n => ymTerm_le g ht (Nat.succ_ne_zero n)

/-! ### Weak coupling -/

/-- `Z_g(t) → ∑_{n ≥ 1} n^{2−2g}` as `t → 0⁺`, for `g ≥ 2` (Tannery's theorem). -/
theorem tendsto_partitionFn {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (partitionFn g) (𝓝[>] 0) (𝓝 (∑' n : ℕ, dimWeight g (n + 1))) := by
  show Tendsto (fun t => ∑' n : ℕ, ymTerm g t (n + 1)) _ _
  refine tendsto_tsum_of_dominated_convergence (f := fun t n => ymTerm g t (n + 1))
    (summable_dimWeight hg) (fun n => ?_) ?_
  · have hc : Continuous fun t : ℝ => ymTerm g t (n + 1) := by
      unfold ymTerm
      fun_prop
    have h := hc.tendsto 0
    simp only [ymTerm, neg_zero, zero_mul, Real.exp_zero, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht k
    rw [Real.norm_of_nonneg (ymTerm_nonneg _ _ _)]
    exact ymTerm_le g (le_of_lt ht) (Nat.succ_ne_zero k)

/-- `∑_{n ≥ 1} n^{2−2g} = ζ(2g − 2)` for `g ≥ 2`. -/
theorem tsum_dimWeight_eq_zeta {g : ℕ} (hg : 2 ≤ g) :
    ((∑' n : ℕ, dimWeight g (n + 1) : ℝ) : ℂ) = riemannZeta (2 * g - 2 : ℕ) := by
  have h1 : 1 < ((2 * g - 2 : ℕ) : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < 2 * g - 2)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1, Complex.ofReal_tsum]
  congr 1
  funext n
  rw [dimWeight_eq_one_div (by omega), Complex.cpow_natCast]
  push_cast
  rfl

/-- **Weak coupling: `Z_g(t) → ζ(2g − 2)` as `t → 0⁺`, for `g ≥ 2`.** -/
theorem tendsto_partitionFn_zeta {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun t => (partitionFn g t : ℂ)) (𝓝[>] 0) (𝓝 (riemannZeta (2 * g - 2 : ℕ))) := by
  rw [← tsum_dimWeight_eq_zeta hg]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_partitionFn hg)

/-- **The weak-coupling limit as a Bernoulli number**: for `g = k + 1 ≥ 2`,
`Z_g(t) → (−1)^{k+1} 2^{2k−1} π^{2k} B_{2k} / (2k)!`. -/
theorem tendsto_partitionFn_bernoulli {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun t => (partitionFn (k + 1) t : ℂ)) (𝓝[>] 0)
      (𝓝 ((-1) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (π : ℂ) ^ (2 * k) * bernoulli (2 * k) /
        (2 * k).factorial)) := by
  have h := tendsto_partitionFn_zeta (g := k + 1) (by omega)
  rwa [show 2 * (k + 1) - 2 = 2 * k by omega, Nat.cast_mul, Nat.cast_two,
    riemannZeta_two_mul_nat hk] at h

theorem tsum_dimWeight_two : ∑' n : ℕ, dimWeight 2 (n + 1) = π ^ 2 / 6 := by
  apply Complex.ofReal_injective
  rw [tsum_dimWeight_eq_zeta le_rfl]
  push_cast
  norm_num [riemannZeta_two]

theorem tsum_dimWeight_three : ∑' n : ℕ, dimWeight 3 (n + 1) = π ^ 4 / 90 := by
  apply Complex.ofReal_injective
  rw [tsum_dimWeight_eq_zeta (by norm_num)]
  push_cast
  norm_num [riemannZeta_four]

/-- **Genus two: `Z_2(t) → π²/6` as `t → 0⁺`.** -/
theorem tendsto_partitionFn_two : Tendsto (partitionFn 2) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
  simpa only [tsum_dimWeight_two] using tendsto_partitionFn (le_refl 2)

/-- **Genus three: `Z_3(t) → π⁴/90` as `t → 0⁺`.** -/
theorem tendsto_partitionFn_three : Tendsto (partitionFn 3) (𝓝[>] 0) (𝓝 (π ^ 4 / 90)) := by
  simpa only [tsum_dimWeight_three] using tendsto_partitionFn (by norm_num : 2 ≤ 3)

end TauTrack.YangMills
