/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.EtaCert139_Raw
import TauTrack.HeegnerDenom.DeltaFormN
import TauTrack.HeegnerBridge.Instances.BaseOneModularCert

/-!
# Certified `q^281` tables for `pent`, `E₄`, `E₆` and their level-139 expansions
-/

open PowerSeries
open TauTrack.BSDLadder.X0ThirtySeven (zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.DeltaFormN

namespace TauTrack.Level139

private theorem pent_bound139 {k : ℤ} (h : pentagonal k ≤ 281) : -14 ≤ k ∧ k ≤ 14 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h2 : 564 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have hM : 282 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

set_option maxRecDepth 100000 in
private theorem pent139_val :
    ∀ k ∈ Finset.Icc (-14 : ℤ) 14, pentagonal k ≤ 281 → ((Int.negOnePow k : ℤˣ) : ℤ) = zT pentTab139 (pentagonal k) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem pent139_nonzero :
    ∀ m ≤ 281, zT pentTab139 m ≠ 0 → ∃ k ∈ Finset.Icc (-14 : ℤ) 14, pentagonal k = m := by
  decide +kernel

theorem agreeZ_pent139 : AgreeTo 281 (pentagonalSeries ℤ) (zT pentTab139) := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound139 hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pent139_val k (Finset.mem_Icc.mpr hk) hn
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pent139_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

set_option maxRecDepth 100000 in
private theorem pentN139_expand_ok :
    ∀ n ≤ 281, pentNTab139.getD n 0 = if 139 ∣ n then pentTab139.getD (n / 139) 0 else 0 := by
  decide +kernel

theorem agreeZ_pentN139 :
    AgreeTo 281 (PowerSeries.expand 139 (by norm_num) (pentagonalSeries ℤ)) (zT pentNTab139) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_pent139 n (by omega)) pentN139_expand_ok

set_option maxRecDepth 200000 in
private theorem e4List_139_eq : e4List 281 = e4Tab139 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem e6List_139_eq : e6List 281 = e6Tab139 := by decide +kernel

theorem agreeZ_e4_139 : AgreeTo 281 e4Z (zT e4Tab139) := by
  rw [← e4List_139_eq]; exact agreeZ_e4 281

theorem agreeZ_e6_139 : AgreeTo 281 e6Z (zT e6Tab139) := by
  rw [← e6List_139_eq]; exact agreeZ_e6 281

set_option maxRecDepth 100000 in
private theorem e4N139_expand_ok :
    ∀ n ≤ 281, e4NTab139.getD n 0 = if 139 ∣ n then e4Tab139.getD (n / 139) 0 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem e6N139_expand_ok :
    ∀ n ≤ 281, e6NTab139.getD n 0 = if 139 ∣ n then e6Tab139.getD (n / 139) 0 else 0 := by
  decide +kernel

theorem agreeZ_e4N_139 : AgreeTo 281 (e4NZ 139) (zT e4NTab139) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e4_139 n (by omega)) e4N139_expand_ok

theorem agreeZ_e6N_139 : AgreeTo 281 (e6NZ 139) (zT e6NTab139) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e6_139 n (by omega)) e6N139_expand_ok

set_option maxRecDepth 100000 in
private theorem de4_139_ok :
    ∀ n ≤ 140, de4Tab139.getD n 0 = (n : ℤ) * e4Tab139.getD n 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem de4N_139_ok :
    ∀ n ≤ 140, de4NTab139.getD n 0 = (n : ℤ) * e4NTab139.getD n 0 := by decide +kernel

theorem agreeZ_de4_139 : AgreeTo 140 (Szpiro.Cartier.theta e4Z) (zT de4Tab139) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4_139 n (by omega), zT, zT, de4_139_ok n hn]

theorem agreeZ_de4N_139 : AgreeTo 140 (Szpiro.Cartier.theta (e4NZ 139)) (zT de4NTab139) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4N_139 n (by omega), zT, zT, de4N_139_ok n hn]

end TauTrack.Level139
