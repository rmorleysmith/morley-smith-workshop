/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.EtaCert179_Raw
import TauTrack.HeegnerDenom.DeltaFormN
import TauTrack.HeegnerBridge.Instances.BaseOneModularCert

/-!
# Certified `q^361` tables for `pent`, `E₄`, `E₆` and their level-179 expansions
-/

open PowerSeries
open TauTrack.BSDLadder.X0ThirtySeven (zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.DeltaFormN

namespace TauTrack.Level179

private theorem pent_bound179 {k : ℤ} (h : pentagonal k ≤ 361) : -16 ≤ k ∧ k ≤ 16 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h2 : 724 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have hM : 362 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

set_option maxRecDepth 100000 in
private theorem pent179_val :
    ∀ k ∈ Finset.Icc (-16 : ℤ) 16, pentagonal k ≤ 361 → ((Int.negOnePow k : ℤˣ) : ℤ) = zT pentTab179 (pentagonal k) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem pent179_nonzero :
    ∀ m ≤ 361, zT pentTab179 m ≠ 0 → ∃ k ∈ Finset.Icc (-16 : ℤ) 16, pentagonal k = m := by
  decide +kernel

theorem agreeZ_pent179 : AgreeTo 361 (pentagonalSeries ℤ) (zT pentTab179) := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound179 hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pent179_val k (Finset.mem_Icc.mpr hk) hn
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pent179_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

set_option maxRecDepth 100000 in
private theorem pentN179_expand_ok :
    ∀ n ≤ 361, pentNTab179.getD n 0 = if 179 ∣ n then pentTab179.getD (n / 179) 0 else 0 := by
  decide +kernel

theorem agreeZ_pentN179 :
    AgreeTo 361 (PowerSeries.expand 179 (by norm_num) (pentagonalSeries ℤ)) (zT pentNTab179) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_pent179 n (by omega)) pentN179_expand_ok

set_option maxRecDepth 200000 in
private theorem e4List_179_eq : e4List 361 = e4Tab179 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem e6List_179_eq : e6List 361 = e6Tab179 := by decide +kernel

theorem agreeZ_e4_179 : AgreeTo 361 e4Z (zT e4Tab179) := by
  rw [← e4List_179_eq]; exact agreeZ_e4 361

theorem agreeZ_e6_179 : AgreeTo 361 e6Z (zT e6Tab179) := by
  rw [← e6List_179_eq]; exact agreeZ_e6 361

set_option maxRecDepth 100000 in
private theorem e4N179_expand_ok :
    ∀ n ≤ 361, e4NTab179.getD n 0 = if 179 ∣ n then e4Tab179.getD (n / 179) 0 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem e6N179_expand_ok :
    ∀ n ≤ 361, e6NTab179.getD n 0 = if 179 ∣ n then e6Tab179.getD (n / 179) 0 else 0 := by
  decide +kernel

theorem agreeZ_e4N_179 : AgreeTo 361 (e4NZ 179) (zT e4NTab179) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e4_179 n (by omega)) e4N179_expand_ok

theorem agreeZ_e6N_179 : AgreeTo 361 (e6NZ 179) (zT e6NTab179) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e6_179 n (by omega)) e6N179_expand_ok

set_option maxRecDepth 100000 in
private theorem de4_179_ok :
    ∀ n ≤ 180, de4Tab179.getD n 0 = (n : ℤ) * e4Tab179.getD n 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem de4N_179_ok :
    ∀ n ≤ 180, de4NTab179.getD n 0 = (n : ℤ) * e4NTab179.getD n 0 := by decide +kernel

theorem agreeZ_de4_179 : AgreeTo 180 (Szpiro.Cartier.theta e4Z) (zT de4Tab179) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4_179 n (by omega), zT, zT, de4_179_ok n hn]

theorem agreeZ_de4N_179 : AgreeTo 180 (Szpiro.Cartier.theta (e4NZ 179)) (zT de4NTab179) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4N_179 n (by omega), zT, zT, de4N_179_ok n hn]

end TauTrack.Level179
