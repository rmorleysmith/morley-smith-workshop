/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Bridge37b.CentralValue

/-!
# `T₀ = (8, 18)`

The Fricke relation of `X₀(37) → 37b1` reads `param(w₃₇τ) = −param(τ) + T₀` with
`T₀ = exp_W(L(f_b, 1))` and `T₀ = ±(8, 18)` (`CentralValue.lean`). The sign is fixed by the sign of
`℘′` on the real line.

* `re_derivWeierstrassP_neg`: for a lattice with real invariants whose real points are `ℤω`,
  **`℘′(t) < 0` on `(0, ω/2)`.** By the mean value theorem on `[t, ω/2]` and
  `℘(ω/2) < ℘(t)` (`Szpiro/RealPeriodPositive.lean`) there is `ξ ∈ (t, ω/2)` with `℘′(ξ) < 0`;
  `℘′` has no zero on `(0, ω/2)` (its zeros are the points of order two), so by the intermediate
  value theorem `℘′(t) < 0`.
* `T₀37b_eq_P8`: **`T₀ = (8, 18)`.** `L(f_b, 1) = Ω/3 = 2ω/3`, so
  `℘′(L(f_b, 1)) = −℘′(ω/3) > 0`, while `(8, −19)` would need `℘′ = 2·(−19) + 1 = −37`.
* `fricke37b_T₀_eq`: the Fricke relation with `T₀ = (8, 18)`.
-/

open Complex Real Set Filter Topology TauCeti WeierstrassCurve
open scoped PeriodPair

noncomputable section

namespace TauTrack.Bridge37b

open TauTrack.BSDLadder.EichlerShimura37b TauTrack.HeegnerBridge.Instances TauTrack.HeegnerBridge
open TauTrack.PeriodBridge TauTrack.Szpiro.RealPeriod

section Sign

variable (L : PeriodPair) {ω : ℝ} (hω : 0 < ω)
  (hreal : ∀ z ∈ L.lattice, z.im = 0 → ∃ n : ℤ, z = n * ω)
  (hωL : (ω : ℂ) ∈ L.lattice) {G₂ G₃ : ℝ} (h₂ : L.g₂ = G₂) (h₃ : L.g₃ = G₃)
include hω hreal hωL h₂ h₃

/-- **`℘′(t) < 0` on `(0, ω/2)`.** -/
theorem re_derivWeierstrassP_neg {t : ℝ} (ht : t ∈ Ioo 0 (ω / 2)) : (℘'[L] t).re < 0 := by
  have hnot : ∀ s : ℝ, 0 < s → s < ω → (s : ℂ) ∉ L.lattice := fun s h0 h1 ↦
    ofReal_notMem L hω hreal h0 h1
  have hcont : ContinuousOn (reP L) (Icc t (ω / 2)) := fun s hs ↦
    (hasDerivAt_reP L (hnot s (by linarith [ht.1, hs.1]) (by linarith [hs.2]))).continuousAt
      |>.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (reP L) (fun s ↦ (℘'[L] s).re) ht.2 hcont
    fun s hs ↦ hasDerivAt_reP L (hnot s (by linarith [ht.1, hs.1]) (by linarith [hs.2]))
  have hlt := reP_half_lt_reP L hω hreal hωL h₂ h₃ ht
  have hξneg : (℘'[L] ξ).re < 0 := by
    rw [hξeq]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith [ht.2])
  have hne : ∀ s : ℝ, 0 < s → s < ω / 2 → (℘'[L] s).re ≠ 0 := by
    intro s hs0 hs1 h0
    have hz : ℘'[L] s = 0 := by
      rw [derivWeierstrassP_ofReal L h₂ h₃ s, h0, ofReal_zero]
    rw [derivWeierstrassP_eq_zero_iff L (hnot s hs0 (by linarith))] at hz
    exact hnot (2 * s) (by linarith) (by linarith) (by push_cast; exact hz)
  by_contra hge
  rw [not_lt] at hge
  have hpos : 0 < (℘'[L] t).re := lt_of_le_of_ne hge (hne t ht.1 ht.2).symm
  have hgcont : ContinuousOn (fun s : ℝ ↦ (℘'[L] s).re) (Icc t ξ) := by
    intro s hs
    have hs' : (s : ℂ) ∉ L.lattice := hnot s (by linarith [ht.1, hs.1]) (by linarith [hs.2, hξ.2])
    have hd : ContinuousAt ℘'[L] (s : ℂ) :=
      (L.differentiableOn_derivWeierstrassP.differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hs')).continuousAt
    exact (continuous_re.continuousAt.comp (hd.comp continuous_ofReal.continuousAt))
      |>.continuousWithinAt
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hξ.1.le hgcont ⟨hξneg.le, hpos.le⟩
  exact hne s (by linarith [ht.1, hs.1]) (by linarith [hs.2, hξ.2]) hs0

end Sign

/-- `L(f_b, 1) = 2ω/3`. -/
theorem L37b_eq_two_omega_div_three : L37b = ((2 * ω37b / 3 : ℝ) : ℂ) := by
  rw [L_cusp37b_one_eq_period_div_three, minimalRealPeriod_E37bQ_eq]

/-- **`℘′(L(f_b, 1)) > 0`.** -/
theorem re_derivWeierstrassP_L37b_pos : 0 < (℘'[periodPair E37bQ] L37b).re := by
  have hω := isRealPeriod_ω37b
  set L := periodPair E37bQ
  have hωL : (ω37b : ℂ) ∈ L.lattice := hωL37b hω
  have hshift : ℘'[L] L37b = -℘'[L] ((ω37b / 3 : ℝ) : ℂ) := by
    have h := L.derivWeierstrassP_sub_coe L37b ⟨_, hωL⟩
    rw [← h, ← L.derivWeierstrassP_neg, L37b_eq_two_omega_div_three]
    congr 1
    push_cast
    ring
  rw [hshift, neg_re, neg_pos]
  exact re_derivWeierstrassP_neg L hω.1 (hreal37b hω) hωL g₂_E37bQ g₃_E37bQ
    ⟨by linarith [hω.1], by linarith [hω.1]⟩

theorem nonsingular_eight_neg_C :
    (E37bQ.baseChange ℂ).toAffine.Nonsingular ((8 : ℚ) : ℂ) ((-19 : ℚ) : ℂ) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
  norm_num

/-- **`T₀ = (8, 18)`.** -/
theorem T₀37b_eq_P8 : T₀37b = P8 := by
  refine T₀37b_eq.resolve_right fun h ↦ ?_
  have hP := expCurve_L_one
  rw [h, neg_P8, ← ratPointC_some nonsingular_eight_neg nonsingular_eight_neg_C rfl rfl] at hP
  obtain ⟨-, -, hp'⟩ := (expCurve_eq_some_iff E37bQ _).mp hP
  have ha₁ : ((E37bQ.a₁ : ℚ) : ℂ) = 0 := by
    simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
  have ha₃ : ((E37bQ.a₃ : ℚ) : ℂ) = 1 := by
    simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
  rw [ha₁, ha₃] at hp'
  have hre := congrArg Complex.re hp'
  have hpos := re_derivWeierstrassP_L37b_pos
  rw [hre] at hpos
  norm_num at hpos

/-- **The Fricke relation of `X₀(37) → 37b1` with `T₀ = (8, 18)`.** -/
theorem fricke37b_T₀_eq : fricke37b.T₀ = P8 := T₀37b_eq_P8

end TauTrack.Bridge37b
