import TauTrack.S73.LatticeEpstein
import TauTrack.S73.LogPeriodic
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The dyadic self-similarity of `ℤ³` and where its poles go (S73 §10.5, L5)

On `ℤ³` the only dilations that keep the lattice are `k ↦ mk`, `m ∈ ℤ`; the shell `n = |k|²`
goes to `m²n`. The shell counts are exactly self-similar under `m = 2`: `r₃(4n) = r₃(n)`
(`LatticeShells.r3_four_mul`). This file follows that symmetry into the Epstein zeta function.

* `LSeries_r3_dyadic`: **`(1 − 4^{−s}) ∑ r₃(n) n^{−s} = ∑_{4 ∤ m} r₃(m) m^{−s}`** for
  `Re s > 3/2`, an Euler-type factor at the dilation `2`.
* `Z3`: the Epstein zeta function of `ℤ³` written with `1/Γ` and Mathlib's entire `Λ₀`, so that
  it is defined and differentiable at every `s ≠ 3/2` (`differentiableAt_Z3`), equal to
  `∑ r₃(n) n^{−s}` for `Re s > 3/2` (`Z3_eq_LSeries`), with `Z3_zero : Z(0) = −1` and
  `tendsto_Z3_residue`: residue `2π` at `s = 3/2`.
* `primZ_line`: the continuation `(1 − 4^{−s}) Z(s)` of the primitive series vanishes on the
  whole line `s ∈ (2πi / log 4) ℤ = (πi / log 2) ℤ`, `s = 0` included. The lattice's own dyadic
  self-similarity puts no poles on that line: `Z` has none to cancel the zeros.
* `dssShell`: a dyadic self-similar spectrum on the full lattice, energy per mode
  `n^{−α} p(log₄ n)` with `p` a trigonometric polynomial, shell energy `E(n) = r₃(n) e(n)`;
  `dssShell_four_mul`: `E(4n) = 4^{−α} E(n)`.
* `LSeries_dssShell`: `∑ E(n) n^{−s} = ∑_j c_j Z(s + α − iθ_j)`, `θ_j = 2πj / log 4`.
* `differentiableAt_dssCont_dyadic`: the continuation is **regular on the dyadic line**
  `s = −α + iθ_k`, where the factor `(1 − 4^{−(s+α)})⁻¹` alone would put poles;
  `tendsto_dssCont_residue`: its poles sit on the **Weyl-shifted line** `s = 3/2 − α + iθ_k`, with
  residues `2π c_k`.

So on the full lattice the log-periodic pole line of a dyadic self-similar spectrum is the
abscissa `3/2 − α` (shifted by the Weyl dimension `3/2`) plus `iθ_k`, carried by `Z`'s single
pole. The dyadic factor's own line survives only when the spectrum lives on finitely many dyadic
rays `{4^a m}`, a shell model inside `ℤ³` (F1's `LSeries_fixedPoint`, one ray).
-/

open Complex hiding normSq
open Filter Topology Set LSeries
open scoped Real

namespace TauTrack.S73.LatticeDyadic

open LatticeShells LatticeEpstein

/-! ### Summability -/

lemma pi_cpow_ne_zero (s : ℂ) : (π : ℂ) ^ s ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff]
  simp [Real.pi_ne_zero]

theorem LSeriesSummable_r3 {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n => (r3 n : ℂ)) s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have h := hasSum_shells (φ := fun n => (π : ℂ) ^ (-s) * Gamma s * 1 / (n : ℂ) ^ s)
    (by simpa using hasSum_completedZ3 hs)
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  refine (h.summable.mul_left ((π : ℂ) ^ (-s) * Gamma s)⁻¹).congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, zero_cpow hs0]
  · simp only [LSeries.term, hn, ↓reduceIte]
    field_simp

/-! ### The dyadic factor -/

/-- `r₃` on the multiples of `4`. -/
noncomputable def r3Div4 (n : ℕ) : ℂ := if 4 ∣ n then (r3 n : ℂ) else 0

/-- `r₃` on the primitive shells `4 ∤ m`. -/
noncomputable def r3Prim (n : ℕ) : ℂ := if 4 ∣ n then 0 else (r3 n : ℂ)

lemma term_r3Div4 (s : ℂ) :
    term r3Div4 s = {n | 4 ∣ n}.indicator (term (fun n => (r3 n : ℂ)) s) := by
  funext n
  by_cases h : 4 ∣ n <;> by_cases h0 : n = 0 <;> simp [LSeries.term, r3Div4, h, h0]

lemma LSeriesSummable_r3Div4 {s : ℂ} (hs : 3 / 2 < s.re) : LSeriesSummable r3Div4 s := by
  unfold LSeriesSummable
  rw [term_r3Div4]
  exact (LSeriesSummable_r3 hs).indicator _

lemma r3Prim_eq : r3Prim = (fun n => (r3 n : ℂ)) - r3Div4 := by
  funext n
  by_cases h : 4 ∣ n <;> simp [r3Prim, r3Div4, h]

/-- `∑_{4 ∣ n} r₃(n) n^{−s} = 4^{−s} ∑ r₃(m) m^{−s}`, from `r₃(4m) = r₃(m)`. -/
theorem LSeries_r3Div4 (s : ℂ) :
    LSeries r3Div4 s = (4 : ℂ) ^ (-s) * LSeries (fun n => (r3 n : ℂ)) s := by
  have hinj : Function.Injective (fun m : ℕ => 4 * m) := fun a b h => by simpa using h
  rw [LSeries, ← hinj.tsum_eq, LSeries, ← tsum_mul_left]
  · refine tsum_congr fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term]
    · have h4m : 4 * m ≠ 0 := by omega
      simp only [LSeries.term, h4m, hm, ↓reduceIte, r3Div4, dvd_mul_right, r3_four_mul]
      rw [Nat.cast_mul, natCast_mul_cpow, cpow_neg]
      push_cast
      field_simp
  · intro n hn
    by_contra h
    refine hn ?_
    simp only [LSeries.term, r3Div4]
    split_ifs with h0 h4
    · rfl
    · exact absurd ⟨n / 4, Nat.mul_div_cancel' h4⟩ h
    · simp

/-- **The dyadic factor.** `(1 − 4^{−s}) ∑ r₃(n) n^{−s} = ∑_{4 ∤ m} r₃(m) m^{−s}`. -/
theorem LSeries_r3_dyadic {s : ℂ} (hs : 3 / 2 < s.re) :
    (1 - (4 : ℂ) ^ (-s)) * LSeries (fun n => (r3 n : ℂ)) s = LSeries r3Prim s := by
  rw [r3Prim_eq, LSeries_sub (LSeriesSummable_r3 hs) (LSeriesSummable_r3Div4 hs),
    LSeries_r3Div4]
  ring

/-! ### `Z` off `s = 3/2` -/

/-- The Epstein zeta function of `ℤ³`, written with `1/Γ` (entire) and `Λ₀` (entire). -/
noncomputable def Z3 (s : ℂ) : ℂ :=
  (π : ℂ) ^ s * ((Gamma s)⁻¹ * cubeFEPair.Λ₀ s - (Gamma (s + 1))⁻¹ - (Gamma s)⁻¹ / (3 / 2 - s))

theorem completedZ3_eq_Λ₀ (s : ℂ) :
    completedZ3 s = cubeFEPair.Λ₀ s - 1 / s - 1 / (3 / 2 - s) := by
  simp only [completedZ3, WeakFEPair.Λ, cubeFEPair_k]
  simp [cubeFEPair]

theorem Z3_eq_completed {s : ℂ} (hs : s ≠ 0) :
    Z3 s = (π : ℂ) ^ s * (Gamma s)⁻¹ * completedZ3 s := by
  rw [Z3, completedZ3_eq_Λ₀, Gamma_add_one s hs, mul_inv]
  ring

theorem Z3_eq_LSeries {s : ℂ} (hs : 3 / 2 < s.re) :
    Z3 s = LSeries (fun n => (r3 n : ℂ)) s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  rw [Z3_eq_completed hs0, completedZ3_eq hs, cpow_neg]
  field_simp [pi_cpow_ne_zero s]

theorem Z3_zero : Z3 0 = -1 := by
  simp [Z3, Gamma_zero, Gamma_one]

theorem differentiableAt_Z3 {s : ℂ} (hs : s ≠ 3 / 2) : DifferentiableAt ℂ Z3 s := by
  have hΓ : Differentiable ℂ fun s : ℂ => (Gamma s)⁻¹ := differentiable_one_div_Gamma
  have hπ : DifferentiableAt ℂ (fun s : ℂ => (π : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
  have h32 : (3 / 2 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  unfold Z3
  refine hπ.mul (((hΓ s).mul (cubeFEPair.differentiable_Λ₀ s)).sub
    ((hΓ.comp (differentiable_id.add_const 1)) s) |>.sub ((hΓ s).div ?_ h32))
  exact (differentiableAt_const _).sub differentiableAt_id

lemma Gamma_three_halves : Gamma (3 / 2) = (π : ℂ) ^ (1 / 2 : ℂ) / 2 := by
  rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Gamma_add_one _ (by norm_num),
    Gamma_one_half_eq]
  ring

/-- **The residue of `Z` at `s = 3/2` is `2π`** (`= π^{3/2}/Γ(3/2)`, the volume of the unit
ball over `3/2`). -/
theorem tendsto_Z3_residue :
    Tendsto (fun s : ℂ => (s - 3 / 2) * Z3 s) (𝓝[≠] (3 / 2 : ℂ)) (𝓝 (2 * π)) := by
  have hc : ContinuousAt (fun s : ℂ => (π : ℂ) ^ s * (Gamma s)⁻¹) (3 / 2) :=
    ((differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))).mul
      (differentiable_one_div_Gamma (3 / 2))).continuousAt
  have h := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_completedZ3_residue
  have hval : (π : ℂ) ^ (3 / 2 : ℂ) * (Gamma (3 / 2))⁻¹ * 1 = 2 * π := by
    have hp : (π : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := pi_cpow_ne_zero _
    rw [Gamma_three_halves, show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num,
      cpow_add _ _ (ofReal_ne_zero.2 Real.pi_ne_zero), cpow_one]
    field_simp
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_nhdsWithin (show (3 / 2 : ℂ) ≠ 0 by norm_num)] with s hs
  rw [Z3_eq_completed hs]
  ring

/-! ### The primitive series vanishes on the dyadic line -/

/-- The continuation of `∑_{4 ∤ m} r₃(m) m^{−s}`. -/
noncomputable def primZ (s : ℂ) : ℂ := (1 - (4 : ℂ) ^ (-s)) * Z3 s

theorem primZ_eq {s : ℂ} (hs : 3 / 2 < s.re) : primZ s = LSeries r3Prim s := by
  rw [primZ, Z3_eq_LSeries hs, LSeries_r3_dyadic hs]

theorem differentiableAt_primZ {s : ℂ} (hs : s ≠ 3 / 2) : DifferentiableAt ℂ primZ s :=
  ((differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow
    (Or.inl (by norm_num)))).mul (differentiableAt_Z3 hs)

/-- The dyadic frequencies: `iθ_j = 2πij / log 4 = πij / log 2`. -/
noncomputable def freq (j : ℤ) : ℂ := 2 * π * I * j / Real.log 4

lemma four_cpow_neg_freq (j : ℤ) : (4 : ℂ) ^ (-freq j) = 1 := by
  have h := (LogPeriodic.cpow_eq_one_iff (ρ := 4) (by norm_num) (-freq j)).2
    ⟨-j, by simp only [freq]; push_cast; ring⟩
  simpa using h

lemma four_cpow_freq (j : ℤ) : (4 : ℂ) ^ (freq j) = 1 := by
  have h := four_cpow_neg_freq (-j)
  rwa [show -freq (-j) = freq j by simp only [freq]; push_cast; ring] at h

/-- **The primitive series vanishes on the whole dyadic line** `s ∈ (πi / log 2) ℤ`. -/
theorem primZ_line (k : ℤ) : primZ (freq k) = 0 := by
  rw [primZ, four_cpow_neg_freq]
  ring

/-! ### A dyadic self-similar spectrum on the full lattice -/

/-- Shell energy `E(n) = r₃(n) n^{−α} ∑_{j ∈ J} c_j n^{iθ_j}`: energy per mode
`n^{−α} p(log₄ n)`, `p(x) = ∑ c_j e^{2πijx}`. -/
noncomputable def dssShell (α : ℂ) (J : Finset ℤ) (c : ℤ → ℂ) (n : ℕ) : ℂ :=
  (r3 n : ℂ) * ∑ j ∈ J, c j * (n : ℂ) ^ (-(α - freq j))

/-- **Discrete self-similarity**: `E(4n) = 4^{−α} E(n)`. -/
theorem dssShell_four_mul (α : ℂ) (J : Finset ℤ) (c : ℤ → ℂ) (n : ℕ) :
    dssShell α J c (4 * n) = (4 : ℂ) ^ (-α) * dssShell α J c n := by
  unfold dssShell
  rw [r3_four_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul, natCast_mul_cpow, show ((4 : ℕ) : ℂ) = 4 by norm_num, neg_sub,
    sub_eq_add_neg, cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0), four_cpow_freq]
  ring

lemma term_dssPiece (α : ℂ) (j : ℤ) (c : ℂ) (s : ℂ) (n : ℕ) :
    term (fun n => c * (r3 n : ℂ) * (n : ℂ) ^ (-(α - freq j))) s n =
      c * term (fun n => (r3 n : ℂ)) (s + α - freq j) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [LSeries.term, hn, ↓reduceIte]
    rw [show s + α - freq j = s + -(-(α - freq j)) by ring, cpow_add _ _ hn', cpow_neg]
    field_simp

lemma freq_re (j : ℤ) : (freq j).re = 0 := by
  rw [freq, div_ofReal_re]
  simp

/-- **The Dirichlet series of a self-similar spectrum** is a sum of shifted `Z`'s:
`∑ E(n) n^{−s} = ∑_j c_j ∑ r₃(n) n^{−(s + α − iθ_j)}`, for `Re(s + α) > 3/2`. -/
theorem LSeries_dssShell (α : ℂ) (J : Finset ℤ) (c : ℤ → ℂ) {s : ℂ}
    (hs : 3 / 2 < (s + α).re) :
    LSeries (dssShell α J c) s = ∑ j ∈ J, c j * Z3 (s + α - freq j) := by
  have hre : ∀ j, 3 / 2 < (s + α - freq j).re := fun j => by
    rw [sub_re, freq_re]; simpa using hs
  have hfun : dssShell α J c =
      ∑ j ∈ J, fun n => c j * (r3 n : ℂ) * (n : ℂ) ^ (-(α - freq j)) := by
    funext n
    simp only [dssShell, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∀ j ∈ J,
      LSeriesSummable (fun n => c j * (r3 n : ℂ) * (n : ℂ) ^ (-(α - freq j))) s := by
    intro j _
    unfold LSeriesSummable
    rw [funext (term_dssPiece α j (c j) s)]
    exact (LSeriesSummable_r3 (hre j)).mul_left _
  rw [hfun, LSeries_sum hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Z3_eq_LSeries (hre j), LSeries, LSeries, ← tsum_mul_left]
  exact tsum_congr fun n => term_dssPiece α j (c j) s n

/-- The continuation `∑_j c_j Z(s + α − iθ_j)`. -/
noncomputable def dssCont (α : ℂ) (J : Finset ℤ) (c : ℤ → ℂ) (s : ℂ) : ℂ :=
  ∑ j ∈ J, c j * Z3 (s + α - freq j)

lemma differentiableAt_dssTerm (α a : ℂ) (j : ℤ) {s : ℂ} (hs : s + α - freq j ≠ 3 / 2) :
    DifferentiableAt ℂ (fun s => a * Z3 (s + α - freq j)) s := by
  refine (differentiableAt_const _).mul ?_
  exact (differentiableAt_Z3 hs).comp s ((differentiableAt_id.add_const α).sub_const (freq j))

lemma differentiableAt_dssCont (α : ℂ) (J : Finset ℤ) (c : ℤ → ℂ) {s : ℂ}
    (hs : ∀ j ∈ J, s + α - freq j ≠ 3 / 2) : DifferentiableAt ℂ (dssCont α J c) s := by
  unfold dssCont
  have : (fun s => ∑ j ∈ J, c j * Z3 (s + α - freq j)) =
      ∑ j ∈ J, fun s => c j * Z3 (s + α - freq j) := by
    funext s; simp [Finset.sum_apply]
  rw [this]
  refine DifferentiableAt.sum fun j hj => ?_
  refine (differentiableAt_const _).mul ?_
  exact (differentiableAt_Z3 (hs j hj)).comp s
    ((differentiableAt_id.add_const α).sub_const (freq j))

/-- **No poles on the dyadic line.** The continuation is differentiable at `s = −α + iθ_k`,
where the factor `(1 − 4^{−(s+α)})⁻¹` of the dyadic split alone would have poles. -/
theorem differentiableAt_dssCont_dyadic (α : ℂ) (J : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    DifferentiableAt ℂ (dssCont α J c) (-α + freq k) := by
  refine differentiableAt_dssCont α J c fun j _ h => ?_
  have := congrArg Complex.re h
  simp only [sub_re, add_re, neg_re, freq_re] at this
  norm_num at this

lemma freq_injective : Function.Injective freq := by
  intro a b h
  have hlog : (Real.log 4 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_pos (by norm_num)).ne'
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  unfold freq at h
  rw [div_left_inj₀ hlog, mul_right_inj' h2] at h
  exact_mod_cast h

/-- **The pole line is the Weyl-shifted abscissa.** At `s = 3/2 − α + iθ_k` (`k ∈ J`) the
continuation has residue `2π c_k`. -/
theorem tendsto_dssCont_residue (α : ℂ) (J : Finset ℤ) (c : ℤ → ℂ) {k : ℤ} (hk : k ∈ J) :
    Tendsto (fun s => (s - (3 / 2 - α + freq k)) * dssCont α J c s)
      (𝓝[≠] (3 / 2 - α + freq k)) (𝓝 (2 * π * c k)) := by
  set s₀ := 3 / 2 - α + freq k
  -- the `k`-th term
  have hmap : Tendsto (fun s => s + α - freq k) (𝓝[≠] s₀) (𝓝[≠] (3 / 2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun s : ℂ => s + α - freq k := by fun_prop
      have : Tendsto (fun s => s + α - freq k) (𝓝 s₀) (𝓝 (s₀ + α - freq k)) := hc.tendsto s₀
      rw [show s₀ + α - freq k = 3 / 2 by simp only [s₀]; ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro h
      rw [mem_singleton_iff] at h
      exact hs (by rw [mem_singleton_iff]; simp only [s₀]; linear_combination h)
  have hk_term : Tendsto (fun s => c k * ((s + α - freq k - 3 / 2) * Z3 (s + α - freq k)))
      (𝓝[≠] s₀) (𝓝 (c k * (2 * π))) :=
    (tendsto_Z3_residue.comp hmap).const_mul _
  -- the other terms are regular at `s₀`
  have hrest : Tendsto (fun s => (s - s₀) * ∑ j ∈ J.erase k, c j * Z3 (s + α - freq j))
      (𝓝[≠] s₀) (𝓝 (0 * ∑ j ∈ J.erase k, c j * Z3 (s₀ + α - freq j))) := by
    refine Tendsto.mul ?_ ?_
    · have : Tendsto (fun s => s - s₀) (𝓝 s₀) (𝓝 (s₀ - s₀)) :=
        (continuous_sub_right s₀).tendsto s₀
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · refine ((ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds)
      have : (fun s => ∑ j ∈ J.erase k, c j * Z3 (s + α - freq j)) =
          ∑ j ∈ J.erase k, fun s => c j * Z3 (s + α - freq j) := by
        funext s; simp [Finset.sum_apply]
      rw [this]
      refine (DifferentiableAt.sum (𝕜 := ℂ) fun j hj => ?_).continuousAt
      refine differentiableAt_dssTerm α (c j) j fun h => ?_
      refine (Finset.ne_of_mem_erase hj) (freq_injective ?_)
      simp only [s₀] at h
      linear_combination -h
  rw [zero_mul] at hrest
  have := hk_term.add hrest
  rw [add_zero, mul_comm (c k)] at this
  refine this.congr' (Eventually.of_forall fun s => ?_)
  simp only [dssCont, ← Finset.add_sum_erase J _ hk]
  have : s + α - freq k - 3 / 2 = s - s₀ := by simp only [s₀]; ring
  rw [this]
  ring

end TauTrack.S73.LatticeDyadic
