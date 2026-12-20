/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.EtaCert113_Raw
public import TauTrack.HeegnerDenom.DeltaFormN
public import TauTrack.HeegnerBridge.Instances.BaseOneModularCert
import all Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import all Mathlib.Order.Interval.Finset.Defs
import all TauTrack.Level113.EtaCert113_Raw
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.NumberTheory.LocalField.Unramified.Basic
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

/-!
# Certified `q^190` tables for `pent`, `E₄`, `E₆` and their level-113 expansions
-/

@[expose] public section

open PowerSeries
open TauTrack.BSDLadder.X0ThirtySeven (zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.DeltaFormN

namespace TauTrack.Level113

private theorem pent_bound113 {k : ℤ} (h : pentagonal k ≤ 190) : -12 ≤ k ∧ k ≤ 12 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h2 : 382 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have hM : 191 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

set_option maxRecDepth 100000 in
private theorem pent113_val :
    ∀ k ∈ Finset.Icc (-12 : ℤ) 12, pentagonal k ≤ 190 → ((Int.negOnePow k : ℤˣ) : ℤ) = zT pentTab113 (pentagonal k) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem pent113_nonzero :
    ∀ m ≤ 190, zT pentTab113 m ≠ 0 → ∃ k ∈ Finset.Icc (-12 : ℤ) 12, pentagonal k = m := by
  decide +kernel

theorem agreeZ_pent113 : AgreeTo 190 (pentagonalSeries ℤ) (zT pentTab113) := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound113 hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pent113_val k (Finset.mem_Icc.mpr hk) hn
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pent113_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

set_option maxRecDepth 100000 in
private theorem pentN113_expand_ok :
    ∀ n ≤ 190, pentNTab113.getD n 0 = if 113 ∣ n then pentTab113.getD (n / 113) 0 else 0 := by
  decide +kernel

theorem agreeZ_pentN113 :
    AgreeTo 190 (PowerSeries.expand 113 (by norm_num) (pentagonalSeries ℤ)) (zT pentNTab113) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_pent113 n (by omega)) pentN113_expand_ok

set_option maxRecDepth 200000 in
private theorem e4List_113_eq : e4List 190 = e4Tab113 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem e6List_113_eq : e6List 190 = e6Tab113 := by decide +kernel

theorem agreeZ_e4_113 : AgreeTo 190 e4Z (zT e4Tab113) := by
  rw [← e4List_113_eq]; exact agreeZ_e4 190

theorem agreeZ_e6_113 : AgreeTo 190 e6Z (zT e6Tab113) := by
  rw [← e6List_113_eq]; exact agreeZ_e6 190

set_option maxRecDepth 100000 in
private theorem e4N113_expand_ok :
    ∀ n ≤ 190, e4NTab113.getD n 0 = if 113 ∣ n then e4Tab113.getD (n / 113) 0 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem e6N113_expand_ok :
    ∀ n ≤ 190, e6NTab113.getD n 0 = if 113 ∣ n then e6Tab113.getD (n / 113) 0 else 0 := by
  decide +kernel

theorem agreeZ_e4N_113 : AgreeTo 190 (e4NZ 113) (zT e4NTab113) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e4_113 n (by omega)) e4N113_expand_ok

theorem agreeZ_e6N_113 : AgreeTo 190 (e6NZ 113) (zT e6NTab113) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e6_113 n (by omega)) e6N113_expand_ok

set_option maxRecDepth 100000 in
private theorem de4_113_ok :
    ∀ n ≤ 190, de4Tab113.getD n 0 = (n : ℤ) * e4Tab113.getD n 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem de4N_113_ok :
    ∀ n ≤ 190, de4NTab113.getD n 0 = (n : ℤ) * e4NTab113.getD n 0 := by decide +kernel

theorem agreeZ_de4_113 : AgreeTo 190 (Szpiro.Cartier.theta e4Z) (zT de4Tab113) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4_113 n (by omega), zT, zT, de4_113_ok n hn]

theorem agreeZ_de4N_113 : AgreeTo 190 (Szpiro.Cartier.theta (e4NZ 113)) (zT de4NTab113) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4N_113 n (by omega), zT, zT, de4N_113_ok n hn]

end TauTrack.Level113
