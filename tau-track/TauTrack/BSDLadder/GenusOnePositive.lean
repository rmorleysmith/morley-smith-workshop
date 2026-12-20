module

public import TauTrack.BSDLadder.NewformHalfDiff
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import Mathlib.Analysis.MellinTransform

/-!
# `L(f, 1) > 0` for the theta newform of a prime level of genus one

Let `N` be a prime, `D : HalfDiffData N` with newform `f = (θ_a − θ_b)/2 = q + ⋯` of Fricke sign
`−1` (`NewformHalfDiff.lean`), and `φ(t) = f(it)`. Under the finite conditions `HalfDiffPositive`
(the diagonal of `N·G⁻¹` is below `2N` for both lattices, the table reaches `q⁴⁰`,
`Σ_{m=2}^{40} |aₘ|(46/125)^{m−1} ≤ 1/2`, and `N ≤ 39 < 4π²`):

* `phi_inv`: `φ(1/(Nt)) = N t²·φ(t)` (from `f ∣₂ W_N = −f`).
* `representationNumber_le`: **the box bound** `r_L(2n) ≤ (2n + 1)⁴` for a lattice `L` of level
  `N` whose `A = N·G⁻¹` has diagonal entries below `2N`.
* `hasSum_phi`: `φ(t) = Σ aₘ e^{−2πmt}` with real `aₘ`, `|aₘ| ≤ (2m + 1)⁴`.
* `pos_of_hasSum`: for `0 < q ≤ e^{−1}`, `Σ aₘ qᵐ ≥ q·(1 − 1/2 − 10⁻³) > 0`.
* `phi_pos`: **`f(it) > 0` for every `t > 0`**: by the series for `t ≥ 1/(2π)`, and by
  `t ↦ 1/(Nt)` below it, since `4π² > N`.
* `L_one_eq_two_pi_integral`, `L_one_eq_re`, `L_one_re_pos`: **`L(f, 1) = 2π∫₀^∞ f(it) dt` is
  real and positive**; `L_one_ne_zero`.

No named inputs. Template: `Rank37bValue.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real MeasureTheory Set Filter Topology
open TauCeti HeckeRing.GL2 CongruenceSubgroup PowerSeries
open scoped ModularForm

noncomputable section

namespace TauTrack.BSDLadder

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.GenusOne

/-- **The box bound**: `r_L(2n) ≤ (2n + 1)⁴` for an even quaternary lattice of level `N` whose
`A = N·G⁻¹` has diagonal entries below `2N` (the box `|xᵢ| ≤ n` contains the shell `Q = 2n`). -/
theorem _root_.TauTrack.Siegel.EvenQuatGram.representationNumber_le {N : ℕ} [NeZero N] (c : EvenQuatGram N)
    (hA : ∀ i, c.A i i < 2 * N) (n : ℕ) :
    c.lattice.representationNumber (2 * n) ≤ (2 * n + 1) ^ 4 := by
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hb : ∀ i, ((2 * n : ℕ) : ℤ) * c.A i i < N * ((n : ℤ) + 1) ^ 2 := fun i ↦ by
    have h := hA i
    push_cast
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hN
    · have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
      have h1 : 2 * (n : ℤ) * c.A i i ≤ 2 * n * (2 * N - 1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      nlinarith [sq_nonneg ((n : ℤ) - 1)]
  have h := c.representationNumber_eq_shellCount (2 * n) n n n n (hb 0) (hb 1) (hb 2) (hb 3)
  push_cast at h
  rw [h]
  refine (shellCount_le c.G n n n n _).trans (le_of_eq ?_)
  ring

/-- The finite conditions for the positivity of `f(it)`. -/
structure HalfDiffPositive {N : ℕ} [NeZero N] (D : HalfDiffData N) : Prop where
  diag_a : ∀ i, D.a.A i i < 2 * N
  diag_b : ∀ i, D.b.A i i < 2 * N
  forty_le : 40 ≤ D.K
  level_le : N ≤ 39
  finBound : ∑ i ∈ Finset.range 39, ((D.an.getD (i + 1 + 1) 0).natAbs : ℚ) *
    (46 / 125 : ℚ) ^ (i + 1) ≤ 1 / 2

namespace HalfDiffData

variable {N : ℕ} [NeZero N] (D : HalfDiffData N)

/-! ### The Fricke relation on the axis -/

/-- `φ(t) = f(it)`. -/
def phi (t : ℝ) : ℂ := resToImagAxis (⇑D.cusp) t

/-- **`φ(1/(Nt)) = N t²·φ(t)`** for `t > 0`. -/
theorem phi_inv {t : ℝ} (ht : 0 < t) : D.phi (1 / (N * t)) = N * (t : ℂ) ^ 2 * D.phi t := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 0 < Real.sqrt (N : ℕ) := Real.sqrt_pos.2 hN
  have h := UpperHalfPlane.resToImagAxis_slash_frickeGL (N := N) (k := 2)
    (⇑D.cusp) (t := t * Real.sqrt (N : ℕ))
  rw [D.slash_fricke_cusp] at h
  have e1 : t * Real.sqrt (N : ℕ) / Real.sqrt (N : ℕ) = t := by field_simp
  have e2 : 1 / (t * Real.sqrt (N : ℕ)) / Real.sqrt (N : ℕ) = 1 / (N * t) := by
    have hsq : Real.sqrt (N : ℕ) * Real.sqrt (N : ℕ) = N := Real.mul_self_sqrt hN.le
    rw [div_div, mul_assoc, hsq, mul_comm]
  rw [e1, e2] at h
  have hneg : resToImagAxis (-⇑D.cusp) t = -D.phi t := by
    rw [phi, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht]
    rfl
  rw [hneg, sub_self, zpow_zero, one_mul, zpow_neg, zpow_neg, zpow_two, zpow_two,
    Complex.I_mul_I] at h
  have hsc : ((Real.sqrt (N : ℕ) : ℝ) : ℂ) ^ 2 = N := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hN.le]
    norm_cast
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsc0 : ((Real.sqrt (N : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  change resToImagAxis (⇑D.cusp) (1 / (N * t)) = N * (t : ℂ) ^ 2 * D.phi t
  push_cast at h
  field_simp at h
  linear_combination h + D.phi t * (t : ℂ) ^ 2 * hsc

/-! ### The `q`-series on the axis -/

/-- The real coefficients `aₘ = (r_a(2m) − r_b(2m))/2` of `f`. -/
def cR (m : ℕ) : ℝ := ((D.a.lattice.representationNumber (2 * m) : ℝ) -
  D.b.lattice.representationNumber (2 * m)) / 2

theorem coeff_eq_cR (m : ℕ) : (qExpansion 1 D.cusp).coeff m = (D.cR m : ℂ) := by
  rw [D.qExpansion_cusp_coeff, cR]
  push_cast
  rfl

theorem cR_eq (m : ℕ) (hm : m ≤ D.K) : D.cR m = (D.an.getD m 0 : ℤ) := by
  have h := D.qExpansion_cusp_coeff_eq m hm
  rw [coeff_eq_cR] at h
  exact_mod_cast h

theorem cR_zero : D.cR 0 = 0 := by
  have h := D.ac_zero
  rw [ac, coeff_eq_cR] at h
  exact_mod_cast h

theorem cR_one : D.cR 1 = 1 := by
  rw [D.cR_eq 1 (le_trans (by norm_num) D.nine_le), D.an_one]
  simp

/-- `q = e^{−2πt}` at `τ = it`. -/
theorem qParam_pow_eq (t : ℝ) (m : ℕ) :
    Function.Periodic.qParam 1 (Complex.I * (t : ℂ)) ^ m =
      ((Real.exp (-(2 * π * t)) ^ m : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_pow, Complex.ofReal_exp]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`φ(t) = Σ aₘ e^{−2πmt}`** for `t > 0`. -/
theorem hasSum_phi {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ ((D.cR m * Real.exp (-(2 * π * t)) ^ m : ℝ) : ℂ)) (D.phi t) := by
  have h := ModularForm.hasSum_qExpansion (f := D.cusp) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map N) ⟨Complex.I * (t : ℂ), by simpa using ht⟩
  rw [phi, resToImagAxis_of_pos _ ht]
  convert h using 1
  funext m
  rw [coeff_eq_cR, UpperHalfPlane.coe_mk, qParam_pow_eq t m]
  push_cast
  ring

theorem exp_neg_one_le : Real.exp (-1) ≤ 46 / 125 :=
  Real.exp_neg_one_lt_d9.le.trans (by norm_num)

theorem exp_neg_three_quarters_le : Real.exp (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h ⊢
  linarith

variable {D} (H : HalfDiffPositive D)
include H

/-- **The box bound** `|aₘ| ≤ (2m + 1)⁴`. -/
theorem abs_cR_le (m : ℕ) : |D.cR m| ≤ (2 * m + 1) ^ 4 := by
  have hA : (D.a.lattice.representationNumber (2 * m) : ℝ) ≤ (2 * m + 1) ^ 4 := by
    exact_mod_cast D.a.representationNumber_le H.diag_a m
  have hB : (D.b.lattice.representationNumber (2 * m) : ℝ) ≤ (2 * m + 1) ^ 4 := by
    exact_mod_cast D.b.representationNumber_le H.diag_b m
  have hA0 : (0 : ℝ) ≤ D.a.lattice.representationNumber (2 * m) := by positivity
  have hB0 : (0 : ℝ) ≤ D.b.lattice.representationNumber (2 * m) := by positivity
  rw [cR, abs_le]
  constructor <;> linarith

/-- **The tail terms**: `|aₘ| qᵐ ≤ q·1492992·2^{−m}` for `m ≥ 1` and `0 < q ≤ e^{−1}`, from
`|aₘ| ≤ 81m⁴` and `m⁴ ≤ 6144·e^{m/4}`. -/
theorem abs_cR_mul_pow_le {q : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-1)) (n : ℕ) :
    |D.cR (n + 1)| * q ^ (n + 1) ≤ q * (1492992 * (1 / 2 : ℝ) ^ (n + 1)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : |D.cR (n + 1)| ≤ 81 * ((n : ℝ) + 1) ^ 4 := by
    refine (abs_cR_le H (n + 1)).trans ?_
    push_cast
    have h3 : 2 * ((n : ℝ) + 1) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
    calc (2 * ((n : ℝ) + 1) + 1) ^ 4 ≤ (3 * ((n : ℝ) + 1)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h3 4
      _ = 81 * ((n : ℝ) + 1) ^ 4 := by ring
  have h4 : ((n : ℝ) + 1) ^ 4 ≤ 6144 * Real.exp (((n : ℝ) + 1) / 4) := by
    have h := Real.pow_div_factorial_le_exp (((n : ℝ) + 1) / 4) (by positivity) 4
    norm_num [Nat.factorial] at h
    have e : (((n : ℝ) + 1) / 4) ^ 4 = ((n : ℝ) + 1) ^ 4 / 256 := by ring
    rw [e] at h
    linarith
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hqn : q ^ n ≤ 3 * Real.exp (-((n : ℝ) + 1)) := by
    calc q ^ n ≤ Real.exp (-1) ^ n := pow_le_pow_left₀ hq0.le hq n
      _ = Real.exp 1 * Real.exp (-((n : ℝ) + 1)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ 3 * Real.exp (-((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
  have he : Real.exp (((n : ℝ) + 1) / 4) * Real.exp (-((n : ℝ) + 1)) =
      Real.exp (-(3 / 4 : ℝ)) ^ (n + 1) := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hc' : |D.cR (n + 1)| ≤ 81 * (6144 * Real.exp (((n : ℝ) + 1) / 4)) := by linarith
  calc |D.cR (n + 1)| * q ^ (n + 1) = q * (|D.cR (n + 1)| * q ^ n) := by ring
    _ ≤ q * (81 * (6144 * Real.exp (((n : ℝ) + 1) / 4)) * (3 * Real.exp (-((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hc' hqn (by positivity) (by positivity)) hq0.le
    _ = q * (1492992 * (Real.exp (((n : ℝ) + 1) / 4) * Real.exp (-((n : ℝ) + 1)))) := by ring
    _ = q * (1492992 * Real.exp (-(3 / 4 : ℝ)) ^ (n + 1)) := by rw [he]
    _ ≤ q * (1492992 * (1 / 2 : ℝ) ^ (n + 1)) := by
        gcongr
        exact exp_neg_three_quarters_le

theorem finBoundR : ∑ i ∈ Finset.range 39, ((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) *
    (46 / 125 : ℝ) ^ (i + 1) ≤ 1 / 2 := by
  have h := (Rat.cast_le (K := ℝ)).2 H.finBound
  push_cast at h
  exact h

theorem finite_part_ge {q : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-1)) :
    -(q * (1 / 2)) ≤ ∑ i ∈ Finset.range 39, D.cR (i + 1 + 1) * q ^ (i + 1 + 1) := by
  have hq' : q ≤ 46 / 125 := hq.trans exp_neg_one_le
  have hterm : ∀ i ∈ Finset.range 39, -(q * (((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) *
      (46 / 125 : ℝ) ^ (i + 1))) ≤ D.cR (i + 1 + 1) * q ^ (i + 1 + 1) := fun i hi ↦ by
    have hi' : i + 1 + 1 ≤ D.K := by
      rw [Finset.mem_range] at hi
      have := H.forty_le
      omega
    have hc : |D.cR (i + 1 + 1)| = ((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) := by
      rw [D.cR_eq _ hi', Nat.cast_natAbs, Int.cast_abs]
    have hp : q ^ (i + 1) ≤ (46 / 125 : ℝ) ^ (i + 1) := pow_le_pow_left₀ hq0.le hq' _
    have h := neg_abs_le (D.cR (i + 1 + 1) * q ^ (i + 1 + 1))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0.le _), hc] at h
    have h2 : ((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) * q ^ (i + 1 + 1) ≤
        q * (((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) * (46 / 125 : ℝ) ^ (i + 1)) := by
      rw [pow_succ q (i + 1)]
      have := mul_le_mul_of_nonneg_left hp
        (mul_nonneg hq0.le (by positivity : (0 : ℝ) ≤ ((D.an.getD (i + 1 + 1) 0).natAbs : ℝ)))
      linarith
    linarith
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (finBoundR H) hq0.le

theorem tail_ge {q : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-1))
    (hs : Summable fun m : ℕ ↦ D.cR m * q ^ m) :
    -(q * (1492992 * (1 / 2 : ℝ) ^ 40)) ≤ ∑' i : ℕ, D.cR (i + 41) * q ^ (i + 41) := by
  have hgeom : Summable fun i : ℕ ↦ (q * (1492992 * (1 / 2 : ℝ) ^ 41)) * (1 / 2 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have e : (fun i : ℕ ↦ q * (1492992 * (1 / 2 : ℝ) ^ (i + 41))) =
      fun i : ℕ ↦ (q * (1492992 * (1 / 2 : ℝ) ^ 41)) * (1 / 2 : ℝ) ^ i := by
    funext i
    ring
  have hg : Summable fun i : ℕ ↦ q * (1492992 * (1 / 2 : ℝ) ^ (i + 41)) := by
    rw [e]
    exact hgeom
  have hb : Summable fun i : ℕ ↦ D.cR (i + 41) * q ^ (i + 41) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ D.cR m * q ^ m) 41).2 hs
  have hle : ∀ i : ℕ, -(q * (1492992 * (1 / 2 : ℝ) ^ (i + 41))) ≤
      D.cR (i + 41) * q ^ (i + 41) := fun i ↦ by
    have h1 := abs_cR_mul_pow_le H hq0 hq (i + 40)
    have h2 := neg_abs_le (D.cR (i + 41) * q ^ (i + 41))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0.le _)] at h2
    exact (neg_le_neg h1).trans h2
  have hsum : ∑' i : ℕ, q * (1492992 * (1 / 2 : ℝ) ^ (i + 41)) =
      q * (1492992 * (1 / 2 : ℝ) ^ 40) := by
    rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
    ring
  calc -(q * (1492992 * (1 / 2 : ℝ) ^ 40)) =
        ∑' i : ℕ, -(q * (1492992 * (1 / 2 : ℝ) ^ (i + 41))) := by rw [tsum_neg, hsum]
    _ ≤ _ := hg.neg.tsum_le_tsum hle hb

/-- **`Σ aₘ qᵐ > 0` for `0 < q ≤ e^{−1}`**: the term `q` against `q/2` for `2 ≤ m ≤ 40` and
`10⁻³·q` for the tail. -/
theorem pos_of_hasSum {q : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-1)) {S : ℝ}
    (h : HasSum (fun m : ℕ ↦ D.cR m * q ^ m) S) : 0 < S := by
  have hs := h.summable
  rw [← h.tsum_eq, ← hs.sum_add_tsum_nat_add 41, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : D.cR 0 * q ^ 0 = 0 := by rw [cR_zero, zero_mul]
  have h1 : D.cR (0 + 1) * q ^ (0 + 1) = q := by rw [zero_add, cR_one, one_mul, pow_one]
  rw [h0, h1]
  have hf := finite_part_ge H hq0 hq
  have ht := tail_ge H hq0 hq hs
  have hnum : (1492992 : ℝ) * (1 / 2) ^ 40 < 1 / 1000 := by norm_num
  have hq1 : q * (1492992 * (1 / 2 : ℝ) ^ 40) < q * (1 / 1000) := mul_lt_mul_of_pos_left hnum hq0
  generalize q * (1492992 * (1 / 2 : ℝ) ^ 40) = K at ht hq1
  generalize ∑ i ∈ Finset.range 39, D.cR (i + 1 + 1) * q ^ (i + 1 + 1) = A at hf ⊢
  generalize ∑' i : ℕ, D.cR (i + 41) * q ^ (i + 41) = B at ht ⊢
  linarith

/-! ### Positivity on the imaginary axis -/

/-- `f(it)` is real and positive for `t ≥ 1/(2π)`. -/
theorem phi_pos_of_le {t : ℝ} (ht : 1 / (2 * π) ≤ t) : ∃ r : ℝ, 0 < r ∧ D.phi t = r := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h := D.hasSum_phi ht0
  have hq : Real.exp (-(2 * π * t)) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * π)
    rw [mul_one_div_cancel (by positivity)] at h1
    linarith
  obtain ⟨hre, him⟩ := (Complex.hasSum_iff _ _).1 h
  simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
  have him0 : (D.phi t).im = 0 := him.unique hasSum_zero
  exact ⟨(D.phi t).re, pos_of_hasSum H (Real.exp_pos _) hq hre,
    Complex.ext rfl (by simp [him0])⟩

/-- **`f(it)` is real and positive for every `t > 0`**: by the series for `t ≥ 1/(2π)`, and by
`φ(1/(Nt)) = N t²φ(t)` below it (`4π² > 39 ≥ N`). -/
theorem phi_pos {t : ℝ} (ht : 0 < t) : ∃ r : ℝ, 0 < r ∧ D.phi t = r := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hN39 : (N : ℝ) ≤ 39 := by exact_mod_cast H.level_le
  rcases le_or_gt (1 / (2 * π)) t with h | h
  · exact phi_pos_of_le H h
  · have hpi := Real.pi_gt_d2
    have h1 : t * (2 * π) < 1 := by rwa [lt_div_iff₀ (by positivity)] at h
    have h39 : (39 : ℝ) < 2 * π * (2 * π) := by nlinarith
    have hNt : N * t * (2 * π) < 2 * π * (2 * π) := by
      have : N * t * (2 * π) = N * (t * (2 * π)) := by ring
      nlinarith
    have hNt' : N * t < 2 * π := lt_of_mul_lt_mul_right hNt (by positivity)
    have h2 : 1 / (2 * π) ≤ 1 / (N * t) :=
      one_div_le_one_div_of_le (by positivity) hNt'.le
    obtain ⟨r, hr, e⟩ := phi_pos_of_le H h2
    have hinv := D.phi_inv ht
    rw [e] at hinv
    refine ⟨r / (N * t ^ 2), by positivity, ?_⟩
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
    linear_combination -hinv

theorem phi_eq_re {t : ℝ} (ht : 0 < t) : D.phi t = (((D.phi t).re : ℝ) : ℂ) := by
  obtain ⟨r, -, e⟩ := phi_pos H ht
  rw [e, Complex.ofReal_re]

theorem phi_re_pos {t : ℝ} (ht : 0 < t) : 0 < (D.phi t).re := by
  obtain ⟨r, hr, e⟩ := phi_pos H ht
  rwa [e, Complex.ofReal_re]

/-! ### The central value -/

theorem cusp_ofComplex_I_mul {t : ℝ} (ht : 0 < t) :
    D.cusp (ofComplex (Complex.I * t)) = (((D.phi t).re : ℝ) : ℂ) := by
  rw [← phi_eq_re H ht, phi, resToImagAxis_of_pos _ ht,
    ofComplex_apply_of_im_pos (by simpa using ht)]

/-- **`L(f, 1) = 2π ∫₀^∞ f(it) dt`.** -/
theorem L_one_eq_two_pi_integral :
    ModularForm.L two_pos D.cusp 1 =
      ((2 * π * ∫ t in Set.Ioi (0 : ℝ), (D.phi t).re : ℝ) : ℂ) := by
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, Complex.Gammaℂ_one,
    mellin, sub_self]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (0 : ℂ) •
        D.cusp (ofComplex (Complex.I * t)) =
      ∫ t in Set.Ioi (0 : ℝ), (((D.phi t).re : ℝ) : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Complex.cpow_zero, one_smul, cusp_ofComplex_I_mul H ht]
  rw [hcongr, integral_complex_ofReal]
  push_cast
  field_simp

omit H in
theorem integrableOn_phi : MeasureTheory.IntegrableOn D.phi (Set.Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair two_pos D.cusp).hasMellin 1).1
  rw [MellinConvergent] at h
  refine h.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  simp only [ModularForm.weakFEPair_f, sub_self, Complex.cpow_zero, one_smul]
  rw [phi, resToImagAxis_of_pos _ ht, ofComplex_apply_of_im_pos (by simpa using ht)]

/-- **`L(f, 1)` is real.** -/
theorem L_one_eq_re :
    ModularForm.L two_pos D.cusp 1 = (((ModularForm.L two_pos D.cusp 1).re : ℝ) : ℂ) := by
  rw [L_one_eq_two_pi_integral H, Complex.ofReal_re]

/-- **`L(f, 1) > 0`.** -/
theorem L_one_re_pos : 0 < (ModularForm.L two_pos D.cusp 1).re := by
  rw [L_one_eq_two_pi_integral H, Complex.ofReal_re]
  have hint := D.integrableOn_phi
  have hpos : 0 < ∫ t in Set.Ioi (0 : ℝ), (D.phi t).re := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        (phi_re_pos H ht).le) hint.re]
    refine lt_of_lt_of_le (by simp)
      (MeasureTheory.measure_mono (s := Set.Ioi (0 : ℝ)) fun t (ht : 0 < t) ↦
        ⟨(phi_re_pos H ht).ne', ht⟩)
  positivity

/-- **`L(f, 1) ≠ 0`.** -/
theorem L_one_ne_zero : ModularForm.L two_pos D.cusp 1 ≠ 0 := fun h ↦ by
  have := L_one_re_pos H
  rw [h] at this
  simp at this

end HalfDiffData

end TauTrack.BSDLadder
