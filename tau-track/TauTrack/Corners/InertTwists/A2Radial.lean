/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.A2Coset

/-! Gaussian bounds for radial shells and the norm-weighted cubic series. -/
open Complex Finset TauTrack.S56
open scoped ComplexConjugate Real
noncomputable section
namespace TauTrack.Corners.InertTwists.Angular

open Filter Topology
open UpperHalfPlane hiding I
open ModularForm

/-- Termwise differentiation, by locally uniform convergence on an open set. -/
theorem jets {α : Type} {f : α → ℂ → ℂ} {U : Set ℂ} {u : α → ℝ}
    (hu : Summable u) (ho : IsOpen U) (hd : ∀ i, Differentiable ℂ (f i))
    (hb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ u i) {z : ℂ} (hz : z ∈ U) (k : ℕ) :
    HasSum (fun i => iteratedDeriv k (f i) z) (iteratedDeriv k (fun y => ∑' i, f i y) z) := by
  have diff (s : Finset α) (r : ℕ) :
      DifferentiableOn ℂ (iteratedDeriv r (fun y => ∑ i ∈ s, f i y)) U := by
    induction r with
    | zero => rw [iteratedDeriv_zero]; exact DifferentiableOn.fun_sum fun i _ => (hd i).differentiableOn
    | succ r ih => rw [iteratedDeriv_succ]; exact ih.deriv ho
  have tend (r : ℕ) : TendstoLocallyUniformlyOn
      (fun s : Finset α => iteratedDeriv r (fun y => ∑ i ∈ s, f i y))
      (iteratedDeriv r (fun y => ∑' i, f i y)) atTop U := by
    induction r with
    | zero => simpa using (tendstoUniformlyOn_tsum hu hb).tendstoLocallyUniformlyOn
    | succ r ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Eventually.of_forall fun s => diff s r) ho
  refine (tend k).tendsto_at hz |>.congr (fun s => ?_)
  exact iteratedDeriv_fun_sum (f := f) (fun i _ => ((hd i).contDiff.contDiffAt))

def Q (m : ℕ) (t : ℂ) := exp (c * m * t)
def wave (m : ℕ) (t : ℂ) := R 3 m * Q m t

set_option maxHeartbeats 650000 in
theorem cubicSeries (t : ℂ) (ht : 0 < t.im) :
    HasSum (fun m => wave m t) (3 * ModularForm.eta t ^ 8) := by
  let z : ℍ := ⟨t / 3, by simpa using ht⟩
  have h := (ModularForm.hasSum_qExpansion eta9Form one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 9) z).mul_left (3 : ℂ)
  have he : 3 * (z : ℂ) = t := by change 3 * (t/3) = t; ring
  rw [eta9Form_apply, he] at h
  refine h.congr_fun fun m => ?_
  unfold wave Q
  have hq : Function.Periodic.qParam 1 (z : ℂ) ^ m = exp (c * m * t) := by
    rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    change (m : ℂ) * (2 * π * I * (t/3) / ((1 : ℝ) : ℂ)) = _
    unfold c
    push_cast
    ring
  rw [cubic, hq, mul_assoc]

lemma normQ (m : ℕ) (t : ℂ) : ‖Q m t‖ = Real.exp (-(2 * π / 3) * m * t.im) := by
  rw [Q, norm_exp]
  congr 1
  simp [c, mul_re, mul_im]

set_option maxHeartbeats 650000 in
theorem weighted (t : ℍ) :
    HasSum (fun m : ℕ => (m : ℂ) * wave m t) (3 * (EisensteinSeries.E2 t * ModularForm.eta t ^ 8)) := by
  let U := {z : ℂ | t.im / 2 < z.im}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_im
  have ht : (t : ℂ) ∈ U := half_lt_self t.im_pos
  let b : ℂ := (t : ℂ) / 2
  have hb : b.im = t.im / 2 := by simp [b]
  have hs := (cubicSeries b (by rw [hb]; exact half_pos t.im_pos)).summable.norm
  have hu (m : ℕ) (z : ℂ) (hz : z ∈ U) : ‖wave m z‖ ≤ ‖wave m b‖ := by
    simp only [wave, norm_mul, normQ, hb]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_of_lt hz) (by apply mul_nonpos_of_nonpos_of_nonneg <;> first | positivity | exact neg_nonpos.mpr (by positivity)))) (norm_nonneg _)
  have h := jets hs ho (fun m => by unfold wave Q; fun_prop) hu ht 1
  simp only [iteratedDeriv_one] at h
  have eq : (fun z => ∑' m, wave m z) =ᶠ[𝓝 (t : ℂ)] fun z => 3 * ModularForm.eta z ^ 8 :=
    by filter_upwards [ho.mem_nhds ht] with z hz using (cubicSeries z ((half_pos t.im_pos).trans hz)).tsum_eq
  rw [eq.deriv_eq] at h
  have he := differentiableAt_eta_of_mem_upperHalfPlaneSet t.coe_im_pos
  have hn : c ≠ 0 := by
    unfold c
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) (by norm_num)
  have hlog := logDeriv_eta_eq_E2 t
  rw [logDeriv_apply, div_eq_iff (eta_ne_zero t.coe_im_pos)] at hlog
  have h' := h.mul_left c⁻¹
  have etad : HasDerivAt (fun z => 3 * ModularForm.eta z ^ 8)
      (3 * ((8 : ℕ) * ModularForm.eta t ^ (8-1) * deriv ModularForm.eta t)) (t : ℂ) :=
    (he.hasDerivAt.pow 8).const_mul 3
  rw [etad.deriv, hlog] at h'
  have valEq : c⁻¹ * (3 * ((8 : ℕ) * ModularForm.eta t ^ (8-1) *
      (π * I / 12 * EisensteinSeries.E2 t * ModularForm.eta t))) =
      3 * (EisensteinSeries.E2 t * ModularForm.eta t ^ 8) := by
    apply mul_right_injective₀ hn
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    unfold c
    norm_num
    ring
  rw [valEq] at h'
  refine h'.congr_fun fun m => ?_
  unfold wave Q
  rw [((((hasDerivAt_id' (t : ℂ)).const_mul (c * m)).cexp).const_mul (R 3 m)).deriv]
  field_simp

end TauTrack.Corners.InertTwists.Angular
