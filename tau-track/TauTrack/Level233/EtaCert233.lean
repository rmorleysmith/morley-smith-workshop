/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.EtaCert233_Raw
import TauTrack.HeegnerDenom.DeltaFormN
import TauTrack.HeegnerBridge.Instances.BaseOneModularCert

/-!
# Certified `q^390` tables for `pent`, `E₄`, `E₆` and their level-233 expansions
-/

open PowerSeries
open TauTrack.BSDLadder.X0ThirtySeven (zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.DeltaFormN

namespace TauTrack.Level233

private theorem pent_bound233 {k : ℤ} (h : pentagonal k ≤ 390) : -17 ≤ k ∧ k ≤ 17 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h2 : 782 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have hM : 391 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

set_option maxRecDepth 100000 in
private theorem pent233_val :
    ∀ k ∈ Finset.Icc (-17 : ℤ) 17, pentagonal k ≤ 390 → ((Int.negOnePow k : ℤˣ) : ℤ) = zT pentTab233 (pentagonal k) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem pent233_nonzero :
    ∀ m ≤ 390, zT pentTab233 m ≠ 0 → ∃ k ∈ Finset.Icc (-17 : ℤ) 17, pentagonal k = m := by
  decide +kernel

theorem agreeZ_pent233 : AgreeTo 390 (pentagonalSeries ℤ) (zT pentTab233) := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound233 hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pent233_val k (Finset.mem_Icc.mpr hk) hn
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pent233_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

set_option maxRecDepth 100000 in
private theorem pentN233_expand_ok :
    ∀ n ≤ 390, pentNTab233.getD n 0 = if 233 ∣ n then pentTab233.getD (n / 233) 0 else 0 := by
  decide +kernel

theorem agreeZ_pentN233 :
    AgreeTo 390 (PowerSeries.expand 233 (by norm_num) (pentagonalSeries ℤ)) (zT pentNTab233) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_pent233 n (by omega)) pentN233_expand_ok

set_option maxRecDepth 200000 in
private theorem e4List_233_eq : e4List 390 = e4Tab233 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem e6List_233_eq : e6List 390 = e6Tab233 := by decide +kernel

theorem agreeZ_e4_233 : AgreeTo 390 e4Z (zT e4Tab233) := by
  rw [← e4List_233_eq]; exact agreeZ_e4 390

theorem agreeZ_e6_233 : AgreeTo 390 e6Z (zT e6Tab233) := by
  rw [← e6List_233_eq]; exact agreeZ_e6 390

set_option maxRecDepth 100000 in
private theorem e4N233_expand_ok :
    ∀ n ≤ 390, e4NTab233.getD n 0 = if 233 ∣ n then e4Tab233.getD (n / 233) 0 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem e6N233_expand_ok :
    ∀ n ≤ 390, e6NTab233.getD n 0 = if 233 ∣ n then e6Tab233.getD (n / 233) 0 else 0 := by
  decide +kernel

theorem agreeZ_e4N_233 : AgreeTo 390 (e4NZ 233) (zT e4NTab233) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e4_233 n (by omega)) e4N233_expand_ok

theorem agreeZ_e6N_233 : AgreeTo 390 (e6NZ 233) (zT e6NTab233) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e6_233 n (by omega)) e6N233_expand_ok

set_option maxRecDepth 100000 in
private theorem de4_233_ok :
    ∀ n ≤ 390, de4Tab233.getD n 0 = (n : ℤ) * e4Tab233.getD n 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem de4N_233_ok :
    ∀ n ≤ 390, de4NTab233.getD n 0 = (n : ℤ) * e4NTab233.getD n 0 := by decide +kernel

theorem agreeZ_de4_233 : AgreeTo 390 (Szpiro.Cartier.theta e4Z) (zT de4Tab233) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4_233 n (by omega), zT, zT, de4_233_ok n hn]

theorem agreeZ_de4N_233 : AgreeTo 390 (Szpiro.Cartier.theta (e4NZ 233)) (zT de4NTab233) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4N_233 n (by omega), zT, zT, de4N_233_ok n hn]

end TauTrack.Level233
