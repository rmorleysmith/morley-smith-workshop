/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level109.X0OneHundredNine
import TauTrack.Level109.Cert109_Eta_Raw
import TauTrack.HeegnerDenom.DeltaFormN

/-!
# Level-109 eta products `η_{24 − 2r, 2r}` and certified `q^348` tables

Defines `eta109 r` (`1 ≤ r ≤ 11`) in `M₁₂(Γ₀(109))`, `wt12Eta109 r` (`0 ≤ r ≤ 12`, including
`Δ(z)` at `r = 0` and `Δ(109 z)` at `r = 12`), and bridges the zero-import tables in
`Cert109_Eta_Raw` to `pentagonalSeries ℤ`, `e4Z`, `e6Z`, and their level-109 expansions up to `q^348`.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level109

open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge
open TauTrack.HeegnerDenom.DeltaFormN

private theorem fact_prime_109_eta : Fact (Nat.Prime 109) := ⟨prime_109⟩
attribute [local instance] fact_prime_109_eta

/-! ## Level-109 eta products `η_{24 − 2r, 2r}` (`1 ≤ r ≤ 11`) and `Δ`, `Δ₁₀₉` -/

/-- `η(z)^{24 − 2r} η(109 z)^{2r} ∈ M₁₂(Γ₀(109))` for `1 ≤ r ≤ 11`. -/
noncomputable def eta109 (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 11) : ModularForm (Γ 109) 12 :=
  ModularForm.mcast (by omega)
    (etaTwoForm 109 (24 - 2 * r) (2 * r) (by omega) (by omega)
      ⟨12 - r, by omega⟩ ⟨r, by omega⟩ ⟨6, by omega⟩
      ⟨1 + 9 * r, by omega⟩ ⟨109 - 9 * r, by omega⟩)

theorem eta109_apply (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 11) (τ : ℍ) :
    eta109 r hr τ =
      ModularForm.eta (τ : ℂ) ^ (24 - 2 * r) * ModularForm.eta (109 * (τ : ℂ)) ^ (2 * r) := by
  simp only [eta109, ModularForm.mcast_apply]
  exact etaTwoForm_apply 109 (24 - 2 * r) (2 * r) _ _ _ _ _ _ _ τ

theorem eta109_ne_zero (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 11) (τ : ℍ) : eta109 r hr τ ≠ 0 := by
  simp only [eta109, ModularForm.mcast_apply]
  exact etaTwoForm_ne_zero 109 (24 - 2 * r) (2 * r) _ _ _ _ _ _ _ τ

/-- Integral `q`-expansion `q^{1 + 9r} P(q)^{24 − 2r} P(q^{109})^{2r}` of `eta109 r`. -/
noncomputable def eta109Z (r : ℕ) : ℤ⟦X⟧ := etaTwoZ 109 (24 - 2 * r) (2 * r) (1 + 9 * r)

theorem map_eta109Z (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 11) :
    PowerSeries.map (Int.castRingHom ℂ) (eta109Z r) = qExpansion 1 (eta109 r hr) := by
  have hv : (24 - 2 * r + 109 * (2 * r)) / 24 = 1 + 9 * r := by omega
  rw [eta109, ModularForm.qExpansion_mcast, eta109Z, ← hv]
  exact map_etaTwoZ 109 (24 - 2 * r) (2 * r) _ _ _ _ _ _ _

/-- Indexed family of all 13 weight-12 eta products: `0 ↦ Δ(z)`, `1..11 ↦ eta109 r`, `12 ↦ Δ(109 z)`. -/
noncomputable def wt12Eta109MF (r : ℕ) : ModularForm (Γ 109) 12 :=
  if h0 : r = 0 then deltaFormN 109
  else if h11 : r ≤ 11 then eta109 r ⟨by omega, h11⟩
  else deltaNFormN 109

noncomputable def wt12Eta109PS (r : ℕ) : ℤ⟦X⟧ :=
  if r = 0 then deltaZ
  else if r ≤ 11 then eta109Z r
  else deltaNZ 109

theorem map_wt12Eta109 (r : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (wt12Eta109PS r) = qExpansion 1 (wt12Eta109MF r) := by
  unfold wt12Eta109PS wt12Eta109MF
  split_ifs with h0 h11
  · exact map_deltaZ 109
  · exact map_eta109Z r ⟨by omega, h11⟩
  · exact map_deltaNZ 109

/-! ## `AgreeTo 348` bridges for `pentagonalSeries`, `e4Z`, `e6Z`, and their level-109 expansions -/

private theorem pent_bound348 {k : ℤ} (h : pentagonal k ≤ 348) : -15 ≤ k ∧ k ≤ 15 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h698 : 698 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have h349 : 349 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

set_option maxRecDepth 100000 in
private theorem pent348_val :
    ∀ k ∈ Finset.Icc (-15 : ℤ) 15, ((Int.negOnePow k : ℤˣ) : ℤ) = zT pentTab348 (pentagonal k) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem pent348_nonzero :
    ∀ m ≤ 348, zT pentTab348 m ≠ 0 → ∃ k ∈ Finset.Icc (-15 : ℤ) 15, pentagonal k = m := by
  decide +kernel

theorem agreeZ_pent348 : AgreeTo 348 (pentagonalSeries ℤ) (zT pentTab348) := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound348 hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pent348_val k (Finset.mem_Icc.mpr hk)
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pent348_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

set_option maxRecDepth 100000 in
private theorem pent109_expand_ok :
    ∀ n ≤ 348, pent109Tab348.getD n 0 = if 109 ∣ n then pentTab348.getD (n / 109) 0 else 0 := by
  decide +kernel

theorem agreeZ_pent109_348 :
    AgreeTo 348 (PowerSeries.expand 109 (by norm_num) (pentagonalSeries ℤ)) (zT pent109Tab348) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_pent348 n (by omega)) pent109_expand_ok

set_option maxRecDepth 200000 in
private theorem e4List_348_eq : e4List 348 = e4Tab348 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem e6List_348_eq : e6List 348 = e6Tab348 := by decide +kernel

theorem agreeZ_e4_348 : AgreeTo 348 e4Z (zT e4Tab348) := by
  rw [← e4List_348_eq]; exact agreeZ_e4 348

theorem agreeZ_e6_348 : AgreeTo 348 e6Z (zT e6Tab348) := by
  rw [← e6List_348_eq]; exact agreeZ_e6 348

set_option maxRecDepth 100000 in
private theorem e4N109_expand_ok :
    ∀ n ≤ 348, e4N109Tab348.getD n 0 = if 109 ∣ n then e4Tab348.getD (n / 109) 0 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem e6N109_expand_ok :
    ∀ n ≤ 348, e6N109Tab348.getD n 0 = if 109 ∣ n then e6Tab348.getD (n / 109) 0 else 0 := by
  decide +kernel

theorem agreeZ_e4N109_348 : AgreeTo 348 (e4NZ 109) (zT e4N109Tab348) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e4_348 n (by omega)) e4N109_expand_ok

theorem agreeZ_e6N109_348 : AgreeTo 348 (e6NZ 109) (zT e6N109Tab348) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e6_348 n (by omega)) e6N109_expand_ok

theorem sh109_len : ∀ k < 9, (sh109 k).length = 349 := by
  intro k hk
  interval_cases k
  · exact sh109_0_len
  · exact sh109_1_len
  · exact sh109_2_len
  · exact sh109_3_len
  · exact sh109_4_len
  · exact sh109_5_len
  · exact sh109_6_len
  · exact sh109_7_len
  · exact sh109_8_len

end TauTrack.Level109
