module

public import TauTrack.BSDLadder.EichlerShimura37b
public import TauTrack.BSDLadder.Newform37Shells
public import TauCeti.NumberTheory.ModularForms.LFunction.Sign
public import Mathlib.Analysis.MellinTransform
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.BSDLadder.X0ThirtySevenCurve
import all TauTrack.S52.Cusp37
import all TauTrack.S52.Shells37
import all TauTrack.S54.Gauss32
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.Siegel.PlusSpaceLevelFour
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import all TauTrack.GrossZagier.GrossProjections

/-!
# `L(f_b, 1) > 0` for the newform of 37b1

Let `f_b = cusp37b = q + q³ − 2q⁴ − ⋯` be the newform of level 37 of the curve 37b1 and
`φ(t) = f_b(it)` its restriction to the imaginary axis.

* `frickeSign_newform37b`: **the Fricke sign of `f_b` is `−1`** (TauCeti's `a_p = −ε_p` at
  `p = 37`, with `a₃₇(f_b) = 1`), so `f_b ∣₂ W₃₇ = −f_b` and `φ(1/(37t)) = 37t²·φ(t)`
  (`phi_inv`).
* `hasSum_phi`: `φ(t) = Σ aₘ e^{−2πmt}` with real coefficients `aₘ = (r_A(2m) − r_B(2m))/2`,
  `|aₘ| ≤ (2m + 1)⁴` (the box bound of `Newform37Shells.lean`).
* `pos_of_hasSum`: for `0 < q ≤ e^{−1}`, `Σ aₘ qᵐ ≥ q·(1 − 3/10 − 10⁻³) > 0`: the terms
  `2 ≤ m ≤ 40` (coefficients from the theta series, exact rational arithmetic) and a geometric
  tail.
* `phi_pos`: **`φ(t) > 0` for every `t > 0`**: for `t ≥ 1/(2π)` by the series, and for
  `t < 1/(2π)` by `t ↦ 1/(37t)`, since `4π² > 37`.
* `L_cusp37b_one_eq_two_pi_integral`, `L_cusp37b_one_eq_re`, `L_cusp37b_one_re_pos`:
  **`L(f_b, 1) = 2π ∫₀^∞ f_b(it) dt` is real and positive.**

The value is `L(f_b, 1) = 0.7256810619…` (not asserted). Template: `Rank37Derivative.lean` and
the level-32 positivity in `GrossZagier/SiegelMetaplecticBSD.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real MeasureTheory Set Filter Topology
open TauCeti HeckeRing.GL2 CongruenceSubgroup PowerSeries
open scoped ModularForm

noncomputable section

namespace TauTrack.BSDLadder.Rank37b

open TauTrack.S52 TauTrack.BSDLadder.Newform37 TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.X0ThirtySevenB TauTrack.BSDLadder.EichlerShimura37b
open TauTrack.GrossZagier.GrossProjections TauTrack.Heegner.Level37

/-! ### The Fricke sign -/

theorem newform37b_χ : newform37b.χ = 1 := by rfl

theorem coe_newform37b : ⇑newform37b.toCuspForm = ⇑cusp37b := by rfl

/-- **The Fricke sign of `cusp37b` is `−1`**: `a₃₇ = −ε₃₇·(√37)⁰` and `a₃₇ = 1`. -/
theorem frickeSign_newform37b : newform37b.frickeSign newform37b_χ = -1 := by
  have hpsq : ¬ 37 ^ 2 ∣ 37 := by norm_num
  have h := newform37b.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform37b_χ
    (by norm_num : Nat.Prime 37) dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform37b.atkinLehnerSign_self newform37b_χ, coe_newform37b,
    show (qExpansion 1 cusp37b).coeff 37 = ab 37 from rfl, ab_thirtyseven] at h
  linear_combination h

/-- With Fricke sign `−1`, `f_b ∣₂ W₃₇ = −f_b`. -/
theorem slash_fricke_cusp37b :
    (⇑cusp37b ∣[(2 : ℤ)] frickeGL ℝ 37) = -⇑cusp37b := by
  have h := coe_normalizedFrickeOperatorCusp (N := 37) 2 newform37b.toCuspForm
  rw [newform37b.normalizedFrickeOperatorCusp_eq_frickeSign_smul newform37b_χ,
    frickeSign_newform37b, atkinLehnerNormalizer_def, sub_self, zpow_zero,
    one_smul] at h
  rw [← coe_newform37b, ← h]
  ext τ
  simp

/-- `φ(t) = f_b(it)`. -/
def phi (t : ℝ) : ℂ := resToImagAxis (⇑cusp37b) t

theorem sqrt37_pos : 0 < Real.sqrt (37 : ℕ) := Real.sqrt_pos.2 (by norm_num)

/-- **`φ(1/(37t)) = 37t²·φ(t)`** for `t > 0`. -/
theorem phi_inv {t : ℝ} (ht : 0 < t) : phi (1 / (37 * t)) = 37 * (t : ℂ) ^ 2 * phi t := by
  have hs := sqrt37_pos
  have h := UpperHalfPlane.resToImagAxis_slash_frickeGL (N := 37) (k := 2)
    (⇑cusp37b) (t := t * Real.sqrt (37 : ℕ))
  rw [slash_fricke_cusp37b] at h
  have e1 : t * Real.sqrt (37 : ℕ) / Real.sqrt (37 : ℕ) = t := by field_simp
  have e2 : 1 / (t * Real.sqrt (37 : ℕ)) / Real.sqrt (37 : ℕ) = 1 / (37 * t) := by
    have hsq : Real.sqrt (37 : ℕ) * Real.sqrt (37 : ℕ) = 37 := by
      rw [Real.mul_self_sqrt (by positivity)]
      norm_num
    rw [div_div, mul_assoc, hsq, mul_comm]
  rw [e1, e2] at h
  have hneg : resToImagAxis (-⇑cusp37b) t = -phi t := by
    rw [phi, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht]
    rfl
  rw [hneg, sub_self, zpow_zero, one_mul, zpow_neg, zpow_neg, zpow_two, zpow_two,
    Complex.I_mul_I] at h
  have hsc : ((Real.sqrt 37 : ℝ) : ℂ) ^ 2 = 37 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsc0 : ((Real.sqrt 37 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 37)).ne'
  change resToImagAxis (⇑cusp37b) (1 / (37 * t)) = 37 * (t : ℂ) ^ 2 * phi t
  push_cast at h
  field_simp at h
  linear_combination h + phi t * (t : ℂ) ^ 2 * hsc

/-! ### The `q`-series on the axis -/

/-- The real coefficients `aₘ = (r_A(2m) − r_B(2m))/2` of `f_b`. -/
def cR (m : ℕ) : ℝ := (cb m : ℝ) / 2

theorem coeff_eq_cR (m : ℕ) : (qExpansion 1 cusp37b).coeff m = (cR m : ℂ) := by
  have h := cb_eq m
  rw [cR]
  push_cast
  linear_combination -h / 2

theorem cb_eq_rep (m : ℕ) : cb m = (gramA.lattice.representationNumber (2 * m) : ℤ) -
    gramB.lattice.representationNumber (2 * m) := by
  rw [cb, phib2, tA, tB, map_sub, thetaZ, thetaZ, coeff_mk, coeff_mk]

/-- **The box bound** `|aₘ| ≤ (2m + 1)⁴`. -/
theorem abs_cR_le (m : ℕ) : |cR m| ≤ (2 * m + 1) ^ 4 := by
  have hA : (gramA.lattice.representationNumber (2 * m) : ℝ) ≤ (2 * m + 1) ^ 4 := by
    exact_mod_cast representationNumber_le gramA (fun i ↦ by fin_cases i <;> decide) m
  have hB : (gramB.lattice.representationNumber (2 * m) : ℝ) ≤ (2 * m + 1) ^ 4 := by
    exact_mod_cast representationNumber_le gramB (fun i ↦ by fin_cases i <;> decide) m
  have hA0 : (0 : ℝ) ≤ gramA.lattice.representationNumber (2 * m) := by positivity
  have hB0 : (0 : ℝ) ≤ gramB.lattice.representationNumber (2 * m) := by positivity
  rw [cR, cb_eq_rep]
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- The table of `2aₘ = r_A(2m) − r_B(2m)` for `m ≤ 63`. -/
def cbTab (m : ℕ) : ℤ := (sh63A.getD m 0 : ℤ) - sh63B.getD m 0

theorem cb_eq_cbTab (m : ℕ) (hm : m ≤ 63) : cb m = cbTab m := by
  rw [cb, phib2_eq, map_sub, agree63 0 m hm, agree63 1 m hm]
  rfl

theorem cR_zero : cR 0 = 0 := by
  rw [cR, cb, coeff_zero_phib2]
  simp

theorem cR_one : cR 1 = 1 := by
  rw [cR, cb, coeff_one_phib2]
  norm_num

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
    HasSum (fun m : ℕ ↦ ((cR m * Real.exp (-(2 * π * t)) ^ m : ℝ) : ℂ)) (phi t) := by
  have h := ModularForm.hasSum_qExpansion (f := cusp37b) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 37) ⟨Complex.I * (t : ℂ), by simpa using ht⟩
  rw [phi, resToImagAxis_of_pos _ ht]
  convert h using 1
  funext m
  rw [coeff_eq_cR, UpperHalfPlane.coe_mk, qParam_pow_eq t m]
  push_cast
  ring

/-! ### Positivity of the series for `q ≤ e^{−1}` -/

theorem exp_neg_one_le : Real.exp (-1) ≤ 46 / 125 :=
  Real.exp_neg_one_lt_d9.le.trans (by norm_num)

theorem exp_neg_three_quarters_le : Real.exp (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h ⊢
  linarith

/-- **The tail terms**: `|aₘ| qᵐ ≤ q·1492992·2^{−m}` for `m ≥ 1` and `0 < q ≤ e^{−1}`, from
`|aₘ| ≤ 81m⁴` and `m⁴ ≤ 6144·e^{m/4}`. -/
theorem abs_cR_mul_pow_le {q : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-1)) (n : ℕ) :
    |cR (n + 1)| * q ^ (n + 1) ≤ q * (1492992 * (1 / 2 : ℝ) ^ (n + 1)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : |cR (n + 1)| ≤ 81 * ((n : ℝ) + 1) ^ 4 := by
    refine (abs_cR_le (n + 1)).trans ?_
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
  have hc' : |cR (n + 1)| ≤ 81 * (6144 * Real.exp (((n : ℝ) + 1) / 4)) := by linarith
  calc |cR (n + 1)| * q ^ (n + 1) = q * (|cR (n + 1)| * q ^ n) := by ring
    _ ≤ q * (81 * (6144 * Real.exp (((n : ℝ) + 1) / 4)) * (3 * Real.exp (-((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hc' hqn (by positivity) (by positivity)) hq0.le
    _ = q * (1492992 * (Real.exp (((n : ℝ) + 1) / 4) * Real.exp (-((n : ℝ) + 1)))) := by ring
    _ = q * (1492992 * Real.exp (-(3 / 4 : ℝ)) ^ (n + 1)) := by rw [he]
    _ ≤ q * (1492992 * (1 / 2 : ℝ) ^ (n + 1)) := by
        gcongr
        exact exp_neg_three_quarters_le

/-- The coefficients `a₀, …, a₄₀` of the newform of 37b1. -/
def coeffs37b : List ℤ := [0, 1, 0, 1, -2, 0, 0, -1, 0, -2, 0, 3, -2, -4, 0, 0, 4, 6, 0, 2, 0,
  -1, 0, 6, 0, -5, 0, -5, 2, -6, 0, -4, 0, 3, 0, 0, 4, 1, 0, -4, 0]

theorem cbTab_eq : ∀ m : ℕ, m < 41 → cbTab m = 2 * coeffs37b.getD m 0 := by decide +kernel

/-- **The `q`-expansion of `cusp37b` up to `q⁴⁰`.** -/
theorem cR_eq (m : ℕ) (hm : m < 41) : cR m = (coeffs37b.getD m 0 : ℤ) := by
  rw [cR, cb_eq_cbTab m (by omega), cbTab_eq m hm]
  push_cast
  ring

/-- The finite sum `Σ_{m=2}^{40} |aₘ| (0.368)^{m−1} ≤ 0.3`, in exact rational arithmetic. -/
theorem finBoundQ : ∑ i ∈ Finset.range 39, ((coeffs37b.getD (i + 1 + 1) 0).natAbs : ℚ) *
    (46 / 125 : ℚ) ^ (i + 1) ≤ 3 / 10 := by
  decide +kernel

theorem finBoundR : ∑ i ∈ Finset.range 39, ((coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ) *
    (46 / 125 : ℝ) ^ (i + 1) ≤ 3 / 10 := by
  have h := (Rat.cast_le (K := ℝ)).2 finBoundQ
  push_cast at h
  exact h

theorem finite_part_ge {q : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-1)) :
    -(q * (3 / 10)) ≤ ∑ i ∈ Finset.range 39, cR (i + 1 + 1) * q ^ (i + 1 + 1) := by
  have hq' : q ≤ 46 / 125 := hq.trans exp_neg_one_le
  have hterm : ∀ i ∈ Finset.range 39, -(q * (((coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ) *
      (46 / 125 : ℝ) ^ (i + 1))) ≤ cR (i + 1 + 1) * q ^ (i + 1 + 1) := fun i hi ↦ by
    have hi' : i + 1 + 1 < 41 := by
      rw [Finset.mem_range] at hi
      omega
    have hc : |cR (i + 1 + 1)| = ((coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ) := by
      rw [cR_eq _ hi', Nat.cast_natAbs, Int.cast_abs]
    have hp : q ^ (i + 1) ≤ (46 / 125 : ℝ) ^ (i + 1) := pow_le_pow_left₀ hq0.le hq' _
    have h := neg_abs_le (cR (i + 1 + 1) * q ^ (i + 1 + 1))
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0.le _), hc] at h
    have h2 : ((coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ) * q ^ (i + 1 + 1) ≤
        q * (((coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ) * (46 / 125 : ℝ) ^ (i + 1)) := by
      rw [pow_succ q (i + 1)]
      have := mul_le_mul_of_nonneg_left hp
        (mul_nonneg hq0.le (by positivity : (0 : ℝ) ≤ ((coeffs37b.getD (i + 1 + 1) 0).natAbs : ℝ)))
      linarith
    linarith
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left finBoundR hq0.le

theorem tail_ge {q : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-1))
    (hs : Summable fun m : ℕ ↦ cR m * q ^ m) :
    -(q * (1492992 * (1 / 2 : ℝ) ^ 40)) ≤ ∑' i : ℕ, cR (i + 41) * q ^ (i + 41) := by
  have hgeom : Summable fun i : ℕ ↦ (q * (1492992 * (1 / 2 : ℝ) ^ 41)) * (1 / 2 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have e : (fun i : ℕ ↦ q * (1492992 * (1 / 2 : ℝ) ^ (i + 41))) =
      fun i : ℕ ↦ (q * (1492992 * (1 / 2 : ℝ) ^ 41)) * (1 / 2 : ℝ) ^ i := by
    funext i
    ring
  have hg : Summable fun i : ℕ ↦ q * (1492992 * (1 / 2 : ℝ) ^ (i + 41)) := by
    rw [e]
    exact hgeom
  have hb : Summable fun i : ℕ ↦ cR (i + 41) * q ^ (i + 41) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ cR m * q ^ m) 41).2 hs
  have hle : ∀ i : ℕ, -(q * (1492992 * (1 / 2 : ℝ) ^ (i + 41))) ≤
      cR (i + 41) * q ^ (i + 41) := fun i ↦ by
    have h1 := abs_cR_mul_pow_le hq0 hq (i + 40)
    have h2 := neg_abs_le (cR (i + 41) * q ^ (i + 41))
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

/-- **`Σ aₘ qᵐ > 0` for `0 < q ≤ e^{−1}`**: the term `q` against `0.3·q` for `2 ≤ m ≤ 40` and
`10⁻³·q` for the tail. -/
theorem pos_of_hasSum {q : ℝ} (hq0 : 0 < q) (hq : q ≤ Real.exp (-1)) {S : ℝ}
    (h : HasSum (fun m : ℕ ↦ cR m * q ^ m) S) : 0 < S := by
  have hs := h.summable
  rw [← h.tsum_eq, ← hs.sum_add_tsum_nat_add 41, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : cR 0 * q ^ 0 = 0 := by rw [cR_zero, zero_mul]
  have h1 : cR (0 + 1) * q ^ (0 + 1) = q := by rw [zero_add, cR_one, one_mul, pow_one]
  rw [h0, h1]
  have hf := finite_part_ge hq0 hq
  have ht := tail_ge hq0 hq hs
  have hnum : (1492992 : ℝ) * (1 / 2) ^ 40 < 1 / 1000 := by norm_num
  have hq1 : q * (1492992 * (1 / 2 : ℝ) ^ 40) < q * (1 / 1000) := mul_lt_mul_of_pos_left hnum hq0
  generalize q * (1492992 * (1 / 2 : ℝ) ^ 40) = K at ht hq1
  generalize ∑ i ∈ Finset.range 39, cR (i + 1 + 1) * q ^ (i + 1 + 1) = A at hf ⊢
  generalize ∑' i : ℕ, cR (i + 41) * q ^ (i + 41) = B at ht ⊢
  linarith

/-! ### Positivity on the imaginary axis -/

/-- `f_b(it)` is real and positive for `t ≥ 1/(2π)`. -/
theorem phi_pos_of_le {t : ℝ} (ht : 1 / (2 * π) ≤ t) : ∃ r : ℝ, 0 < r ∧ phi t = r := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h := hasSum_phi ht0
  have hq : Real.exp (-(2 * π * t)) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * π)
    rw [mul_one_div_cancel (by positivity)] at h1
    linarith
  obtain ⟨hre, him⟩ := (Complex.hasSum_iff _ _).1 h
  simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
  have him0 : (phi t).im = 0 := him.unique hasSum_zero
  exact ⟨(phi t).re, pos_of_hasSum (Real.exp_pos _) hq hre, Complex.ext rfl (by simp [him0])⟩

/-- **`f_b(it)` is real and positive for every `t > 0`**: by the series for `t ≥ 1/(2π)`, and
by `φ(1/(37t)) = 37t²φ(t)` below it (`4π² > 37`). -/
theorem phi_pos {t : ℝ} (ht : 0 < t) : ∃ r : ℝ, 0 < r ∧ phi t = r := by
  rcases le_or_gt (1 / (2 * π)) t with h | h
  · exact phi_pos_of_le h
  · have hpi := Real.pi_gt_d2
    have h1 : t * (2 * π) < 1 := by rwa [lt_div_iff₀ (by positivity)] at h
    have h37 : 37 * t * (2 * π) < 2 * π * (2 * π) := by nlinarith
    have h37' : 37 * t < 2 * π := lt_of_mul_lt_mul_right h37 (by positivity)
    have h2 : 1 / (2 * π) ≤ 1 / (37 * t) :=
      one_div_le_one_div_of_le (by positivity) h37'.le
    obtain ⟨r, hr, e⟩ := phi_pos_of_le h2
    have hinv := phi_inv ht
    rw [e] at hinv
    refine ⟨r / (37 * t ^ 2), by positivity, ?_⟩
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    linear_combination -hinv

theorem phi_eq_re {t : ℝ} (ht : 0 < t) : phi t = (((phi t).re : ℝ) : ℂ) := by
  obtain ⟨r, -, e⟩ := phi_pos ht
  rw [e, Complex.ofReal_re]

theorem phi_re_pos {t : ℝ} (ht : 0 < t) : 0 < (phi t).re := by
  obtain ⟨r, hr, e⟩ := phi_pos ht
  rwa [e, Complex.ofReal_re]

/-! ### The central value -/

theorem cusp37b_ofComplex_I_mul {t : ℝ} (ht : 0 < t) :
    cusp37b (ofComplex (Complex.I * t)) = (((phi t).re : ℝ) : ℂ) := by
  rw [← phi_eq_re ht, phi, resToImagAxis_of_pos _ ht,
    ofComplex_apply_of_im_pos (by simpa using ht)]

/-- **`L(f_b, 1) = 2π ∫₀^∞ f_b(it) dt`.** -/
theorem L_cusp37b_one_eq_two_pi_integral :
    ModularForm.L two_pos cusp37b 1 =
      ((2 * π * ∫ t in Set.Ioi (0 : ℝ), (phi t).re : ℝ) : ℂ) := by
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, Complex.Gammaℂ_one,
    mellin, sub_self]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (0 : ℂ) •
        cusp37b (ofComplex (Complex.I * t)) =
      ∫ t in Set.Ioi (0 : ℝ), (((phi t).re : ℝ) : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Complex.cpow_zero, one_smul, cusp37b_ofComplex_I_mul ht]
  rw [hcongr, integral_complex_ofReal]
  push_cast
  field_simp

theorem integrableOn_phi : MeasureTheory.IntegrableOn phi (Set.Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair two_pos cusp37b).hasMellin 1).1
  rw [MellinConvergent] at h
  refine h.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  simp only [ModularForm.weakFEPair_f, sub_self, Complex.cpow_zero, one_smul]
  rw [phi, resToImagAxis_of_pos _ ht, ofComplex_apply_of_im_pos (by simpa using ht)]

/-- **`L(f_b, 1)` is real.** -/
theorem L_cusp37b_one_eq_re :
    ModularForm.L two_pos cusp37b 1 = (((ModularForm.L two_pos cusp37b 1).re : ℝ) : ℂ) := by
  rw [L_cusp37b_one_eq_two_pi_integral, Complex.ofReal_re]

/-- **`L(f_b, 1) > 0`.** -/
theorem L_cusp37b_one_re_pos : 0 < (ModularForm.L two_pos cusp37b 1).re := by
  rw [L_cusp37b_one_eq_two_pi_integral, Complex.ofReal_re]
  have hint := integrableOn_phi
  have hpos : 0 < ∫ t in Set.Ioi (0 : ℝ), (phi t).re := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        (phi_re_pos ht).le) hint.re]
    refine lt_of_lt_of_le (by simp)
      (MeasureTheory.measure_mono (s := Set.Ioi (0 : ℝ)) fun t (ht : 0 < t) ↦
        ⟨(phi_re_pos ht).ne', ht⟩)
  positivity

end TauTrack.BSDLadder.Rank37b
