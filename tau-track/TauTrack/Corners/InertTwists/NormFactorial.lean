/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormPartial

/-!
# What ordinary differentiation and the first boundary term lose
-/

noncomputable section

namespace TauTrack.Corners.InertTwists

open Polynomial Finset TauCeti TauTrack.Kolyvagin
open WeierstrassCurve

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N M : ℕ}

set_option maxHeartbeats 1200000


variable (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)

/-- Ordinary differentiation at zero multiplies the leading point by
the support factorial. Coefficient extraction is integral throughout. -/
theorem normPoint_factorial :
    readOperator H s (((derivative^[s.card]) (normProduct H s)).eval 0) =
      s.card.factorial • normPoint H s s.card := by
  rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,Nat.zero_add,Nat.descFactorial_self,
    map_nsmul]
  rfl

theorem normPoint_factorial_loss (hp : p.Prime) (le : p ≤ s.card) :
    readOperator H s (((derivative^[s.card]) (normProduct H s)).eval 0) ∈
      nsmulRange p := by
  obtain ⟨a,ha⟩ := hp.dvd_factorial.mpr le
  rw [normPoint_factorial,ha,mul_smul]
  exact ⟨_,rfl⟩

/-- At the first exceptional index the defect is always killed by p
in the quotient, even when p^N does not divide the binomial itself. -/
theorem normPoint_boundary_killed (hp : p.Prime) {i : ι} (hi : i ∈ s) {k : ℕ}
    (hk : k+1 = (s.erase i).card+p) :
    p • (H.σ s i • (normPoint H s (k+1) - normPoint H s k) - normPoint H s (k+1)) ∈
      nsmulRange (p^N) := by
  obtain ⟨a,ha⟩ := divides_choose_times (H.p_dvd_m i) p
  let v := ((-1 : ℤ)^p * (-1 : ℤ)^(s.erase i).card) • H.partialDerivativePoint s i
  have h := (nsmulRange (p^N)).nsmul_mem (normPoint_boundary H s hp hi hk) p
  rw [smul_sub] at h
  have e : p • (((-1 : ℤ)^p * ((H.m i).choose p : ℕ) * (-1 : ℤ)^(s.erase i).card) •
      H.partialDerivativePoint s i) = p^N • (a • v) := by
    rw [mul_comm ((-1 : ℤ)^p),mul_assoc,mul_smul ((H.m i).choose p : ℤ),natCast_zsmul,
      ← mul_smul,mul_comm p,ha,mul_smul]
  rw [e] at h
  have z : p^N • (a • v) ∈ nsmulRange (p^N) := ⟨_,rfl⟩
  simpa only [sub_add_cancel] using add_mem h z

end TauTrack.Corners.InertTwists
