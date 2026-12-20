/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.EtaCert89_Raw
public import TauTrack.HeegnerDenom.DeltaFormN
public import TauTrack.HeegnerBridge.Instances.BaseOneModularCert
import all Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import all Mathlib.Order.Interval.Finset.Defs
import all TauTrack.Level89.EtaCert89_Raw
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.NumberTheory.LocalField.Unramified.Basic
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

/-!
# Certified `q^150` tables for `pent`, `E₄`, `E₆` and their level-89 expansions
-/

@[expose] public section

open PowerSeries
open TauTrack.BSDLadder.X0ThirtySeven (zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.DeltaFormN

namespace TauTrack.Level89

private theorem pent_bound89 {k : ℤ} (h : pentagonal k ≤ 150) : -11 ≤ k ∧ k ≤ 11 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h2 : 302 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have hM : 151 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

set_option maxRecDepth 100000 in
private theorem pent89_val :
    ∀ k ∈ Finset.Icc (-11 : ℤ) 11, pentagonal k ≤ 150 → ((Int.negOnePow k : ℤˣ) : ℤ) = zT pentTab89 (pentagonal k) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem pent89_nonzero :
    ∀ m ≤ 150, zT pentTab89 m ≠ 0 → ∃ k ∈ Finset.Icc (-11 : ℤ) 11, pentagonal k = m := by
  decide +kernel

theorem agreeZ_pent89 : AgreeTo 150 (pentagonalSeries ℤ) (zT pentTab89) := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound89 hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pent89_val k (Finset.mem_Icc.mpr hk) hn
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pent89_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

set_option maxRecDepth 100000 in
private theorem pentN89_expand_ok :
    ∀ n ≤ 150, pentNTab89.getD n 0 = if 89 ∣ n then pentTab89.getD (n / 89) 0 else 0 := by
  decide +kernel

theorem agreeZ_pentN89 :
    AgreeTo 150 (PowerSeries.expand 89 (by norm_num) (pentagonalSeries ℤ)) (zT pentNTab89) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_pent89 n (by omega)) pentN89_expand_ok

set_option maxRecDepth 200000 in
private theorem e4List_89_eq : e4List 150 = e4Tab89 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem e6List_89_eq : e6List 150 = e6Tab89 := by decide +kernel

theorem agreeZ_e4_89 : AgreeTo 150 e4Z (zT e4Tab89) := by
  rw [← e4List_89_eq]; exact agreeZ_e4 150

theorem agreeZ_e6_89 : AgreeTo 150 e6Z (zT e6Tab89) := by
  rw [← e6List_89_eq]; exact agreeZ_e6 150

set_option maxRecDepth 100000 in
private theorem e4N89_expand_ok :
    ∀ n ≤ 150, e4NTab89.getD n 0 = if 89 ∣ n then e4Tab89.getD (n / 89) 0 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem e6N89_expand_ok :
    ∀ n ≤ 150, e6NTab89.getD n 0 = if 89 ∣ n then e6Tab89.getD (n / 89) 0 else 0 := by
  decide +kernel

theorem agreeZ_e4N_89 : AgreeTo 150 (e4NZ 89) (zT e4NTab89) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e4_89 n (by omega)) e4N89_expand_ok

theorem agreeZ_e6N_89 : AgreeTo 150 (e6NZ 89) (zT e6NTab89) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e6_89 n (by omega)) e6N89_expand_ok

set_option maxRecDepth 100000 in
private theorem de4_89_ok :
    ∀ n ≤ 150, de4Tab89.getD n 0 = (n : ℤ) * e4Tab89.getD n 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem de4N_89_ok :
    ∀ n ≤ 150, de4NTab89.getD n 0 = (n : ℤ) * e4NTab89.getD n 0 := by decide +kernel

theorem agreeZ_de4_89 : AgreeTo 150 (Szpiro.Cartier.theta e4Z) (zT de4Tab89) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4_89 n (by omega), zT, zT, de4_89_ok n hn]

theorem agreeZ_de4N_89 : AgreeTo 150 (Szpiro.Cartier.theta (e4NZ 89)) (zT de4NTab89) := fun n hn ↦ by
  rw [Szpiro.Cartier.coeff_theta, agreeZ_e4N_89 n (by omega), zT, zT, de4N_89_ok n hn]

end TauTrack.Level89
