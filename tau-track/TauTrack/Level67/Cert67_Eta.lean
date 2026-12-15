/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level67.X0SixtySeven
import TauTrack.Level67.Cert67_Eta_Raw
import TauTrack.HeegnerDenom.DeltaFormN

/-!
# Level-67 eta products (`e10_2`, `e6_6`, `e2_10`, `etaT67`) and certified `q^328` tables

Defines the weight-6 eta products `e10_2 = η(z)¹⁰ η(67 z)²`, `e6_6 = η(z)⁶ η(67 z)⁶`,
`e2_10 = η(z)² η(67 z)¹⁰` in `M₆(Γ₀(67))`, the weight-18 family
`etaT67 j = η(z)^{6 + 4j} η(67 z)^{30 − 4j} = t₆₇^j · e2_10³` (`0 ≤ j ≤ 6`), and bridges
the zero-import tables in `Cert67_Eta_Raw` to `pentagonalSeries ℤ`, `e4Z`, `e6Z`, and their
level-67 expansions up to `q^328`.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level67

open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge
open TauTrack.HeegnerDenom.DeltaFormN

private theorem fact_prime_67_eta : Fact (Nat.Prime 67) := ⟨prime_67⟩
attribute [local instance] fact_prime_67_eta

/-! ## Weight-6 eta products on `Γ₀(67)` -/

/-- `η(z)¹⁰ η(67 z)² ∈ M₆(Γ₀(67))` (`ord_∞ = 6`, `ord_0 = 28`). -/
noncomputable def e10_2_67 : ModularForm (Γ 67) 6 :=
  ModularForm.mcast (by norm_num)
    (etaTwoForm 67 10 2 (by norm_num) (by norm_num) ⟨5, rfl⟩ ⟨1, rfl⟩ ⟨3, rfl⟩
      ⟨6, by norm_num⟩ ⟨28, by norm_num⟩)

/-- `η(z)⁶ η(67 z)⁶ ∈ M₆(Γ₀(67))` (`ord_∞ = 17`, `ord_0 = 17`). -/
noncomputable def e6_6_67 : ModularForm (Γ 67) 6 :=
  ModularForm.mcast (by norm_num)
    (etaTwoForm 67 6 6 (by norm_num) (by norm_num) ⟨3, rfl⟩ ⟨3, rfl⟩ ⟨3, rfl⟩
      ⟨17, by norm_num⟩ ⟨17, by norm_num⟩)

/-- `η(z)² η(67 z)¹⁰ ∈ M₆(Γ₀(67))` (`ord_∞ = 28`, `ord_0 = 6`). -/
noncomputable def e2_10_67 : ModularForm (Γ 67) 6 :=
  ModularForm.mcast (by norm_num)
    (etaTwoForm 67 2 10 (by norm_num) (by norm_num) ⟨1, rfl⟩ ⟨5, rfl⟩ ⟨3, rfl⟩
      ⟨28, by norm_num⟩ ⟨6, by norm_num⟩)

theorem e10_2_67_apply (τ : ℍ) :
    e10_2_67 τ = ModularForm.eta (τ : ℂ) ^ 10 * ModularForm.eta (67 * (τ : ℂ)) ^ 2 := by
  simp only [e10_2_67, ModularForm.mcast_apply]
  exact etaTwoForm_apply 67 10 2 _ _ _ _ _ _ _ τ

theorem e6_6_67_apply (τ : ℍ) :
    e6_6_67 τ = ModularForm.eta (τ : ℂ) ^ 6 * ModularForm.eta (67 * (τ : ℂ)) ^ 6 := by
  simp only [e6_6_67, ModularForm.mcast_apply]
  exact etaTwoForm_apply 67 6 6 _ _ _ _ _ _ _ τ

theorem e2_10_67_apply (τ : ℍ) :
    e2_10_67 τ = ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (67 * (τ : ℂ)) ^ 10 := by
  simp only [e2_10_67, ModularForm.mcast_apply]
  exact etaTwoForm_apply 67 2 10 _ _ _ _ _ _ _ τ

theorem e10_2_67_ne_zero (τ : ℍ) : e10_2_67 τ ≠ 0 := by
  simp only [e10_2_67, ModularForm.mcast_apply]
  exact etaTwoForm_ne_zero 67 10 2 _ _ _ _ _ _ _ τ

theorem e6_6_67_ne_zero (τ : ℍ) : e6_6_67 τ ≠ 0 := by
  simp only [e6_6_67, ModularForm.mcast_apply]
  exact etaTwoForm_ne_zero 67 6 6 _ _ _ _ _ _ _ τ

theorem e2_10_67_ne_zero (τ : ℍ) : e2_10_67 τ ≠ 0 := by
  simp only [e2_10_67, ModularForm.mcast_apply]
  exact etaTwoForm_ne_zero 67 2 10 _ _ _ _ _ _ _ τ

noncomputable def e10_2_67Z : ℤ⟦X⟧ := etaTwoZ 67 10 2 6
noncomputable def e6_6_67Z : ℤ⟦X⟧ := etaTwoZ 67 6 6 17
noncomputable def e2_10_67Z : ℤ⟦X⟧ := etaTwoZ 67 2 10 28

theorem map_e10_2_67Z : PowerSeries.map (Int.castRingHom ℂ) e10_2_67Z = qExpansion 1 e10_2_67 := by
  rw [e10_2_67, ModularForm.qExpansion_mcast, e10_2_67Z]
  exact map_etaTwoZ 67 10 2 _ _ _ _ _ _ _

theorem map_e6_6_67Z : PowerSeries.map (Int.castRingHom ℂ) e6_6_67Z = qExpansion 1 e6_6_67 := by
  rw [e6_6_67, ModularForm.qExpansion_mcast, e6_6_67Z]
  exact map_etaTwoZ 67 6 6 _ _ _ _ _ _ _

theorem map_e2_10_67Z : PowerSeries.map (Int.castRingHom ℂ) e2_10_67Z = qExpansion 1 e2_10_67 := by
  rw [e2_10_67, ModularForm.qExpansion_mcast, e2_10_67Z]
  exact map_etaTwoZ 67 2 10 _ _ _ _ _ _ _

/-! ## Weight-18 eta powers `etaT67 j = t₆₇^j · e2_10³` (`0 ≤ j ≤ 6`) -/

/-- `η(z)^{6 + 4j} η(67 z)^{30 − 4j} ∈ M₁₈(Γ₀(67))` for `0 ≤ j ≤ 6`. -/
noncomputable def etaT67 (j : ℕ) (hj : j ≤ 6) : ModularForm (Γ 67) 18 :=
  ModularForm.mcast (by omega)
    (etaTwoForm 67 (6 + 4 * j) (30 - 4 * j) (by omega) (by omega)
      ⟨3 + 2 * j, by omega⟩ ⟨15 - 2 * j, by omega⟩ ⟨9, by omega⟩
      ⟨84 - 11 * j, by omega⟩ ⟨18 + 11 * j, by omega⟩)

theorem etaT67_apply (j : ℕ) (hj : j ≤ 6) (τ : ℍ) :
    etaT67 j hj τ =
      ModularForm.eta (τ : ℂ) ^ (6 + 4 * j) * ModularForm.eta (67 * (τ : ℂ)) ^ (30 - 4 * j) := by
  simp only [etaT67, ModularForm.mcast_apply]
  exact etaTwoForm_apply 67 (6 + 4 * j) (30 - 4 * j) _ _ _ _ _ _ _ τ

theorem etaT67_ne_zero (j : ℕ) (hj : j ≤ 6) (τ : ℍ) : etaT67 j hj τ ≠ 0 := by
  simp only [etaT67, ModularForm.mcast_apply]
  exact etaTwoForm_ne_zero 67 (6 + 4 * j) (30 - 4 * j) _ _ _ _ _ _ _ τ

noncomputable def etaT67Z (j : ℕ) : ℤ⟦X⟧ := etaTwoZ 67 (6 + 4 * j) (30 - 4 * j) (84 - 11 * j)

theorem map_etaT67Z (j : ℕ) (hj : j ≤ 6) :
    PowerSeries.map (Int.castRingHom ℂ) (etaT67Z j) = qExpansion 1 (etaT67 j hj) := by
  have hv : (6 + 4 * j + 67 * (30 - 4 * j)) / 24 = 84 - 11 * j := by omega
  rw [etaT67, ModularForm.qExpansion_mcast, etaT67Z, ← hv]
  exact map_etaTwoZ 67 (6 + 4 * j) (30 - 4 * j) _ _ _ _ _ _ _

/-! ## `AgreeTo 328` bridges for `pentagonalSeries`, `e4Z`, `e6Z`, and their level-67 expansions -/

private theorem pent_bound328 {k : ℤ} (h : pentagonal k ≤ 328) : -14 ≤ k ∧ k ≤ 14 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h658 : 658 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have h329 : 329 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

set_option maxRecDepth 100000 in
private theorem pent328_val :
    ∀ k ∈ Finset.Icc (-14 : ℤ) 14, ((Int.negOnePow k : ℤˣ) : ℤ) = zT pentTab328 (pentagonal k) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem pent328_nonzero :
    ∀ m ≤ 328, zT pentTab328 m ≠ 0 → ∃ k ∈ Finset.Icc (-14 : ℤ) 14, pentagonal k = m := by
  decide +kernel

theorem agreeZ_pent328 : AgreeTo 328 (pentagonalSeries ℤ) (zT pentTab328) := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound328 hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pent328_val k (Finset.mem_Icc.mpr hk)
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pent328_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

set_option maxRecDepth 100000 in
private theorem pent67_expand_ok :
    ∀ n ≤ 328, pent67Tab328.getD n 0 = if 67 ∣ n then pentTab328.getD (n / 67) 0 else 0 := by
  decide +kernel

theorem agreeZ_pent67_328 :
    AgreeTo 328 (PowerSeries.expand 67 (by norm_num) (pentagonalSeries ℤ)) (zT pent67Tab328) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_pent328 n (by omega)) pent67_expand_ok

set_option maxRecDepth 200000 in
private theorem e4List_328_eq : e4List 328 = e4Tab328 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem e6List_328_eq : e6List 328 = e6Tab328 := by decide +kernel

theorem agreeZ_e4_328 : AgreeTo 328 e4Z (zT e4Tab328) := by
  rw [← e4List_328_eq]; exact agreeZ_e4 328

theorem agreeZ_e6_328 : AgreeTo 328 e6Z (zT e6Tab328) := by
  rw [← e6List_328_eq]; exact agreeZ_e6 328

set_option maxRecDepth 100000 in
private theorem e4N67_expand_ok :
    ∀ n ≤ 328, e4N67Tab328.getD n 0 = if 67 ∣ n then e4Tab328.getD (n / 67) 0 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem e6N67_expand_ok :
    ∀ n ≤ 328, e6N67Tab328.getD n 0 = if 67 ∣ n then e6Tab328.getD (n / 67) 0 else 0 := by
  decide +kernel

theorem agreeZ_e4N67_328 : AgreeTo 328 (e4NZ 67) (zT e4N67Tab328) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e4_328 n (by omega)) e4N67_expand_ok

theorem agreeZ_e6N67_328 : AgreeTo 328 (e6NZ 67) (zT e6N67Tab328) :=
  agreeTo_expand_zT (by norm_num) (fun n hn ↦ agreeZ_e6_328 n (by omega)) e6N67_expand_ok

theorem sh67_len : ∀ k < 6, (sh67 k).length = 329 := by
  intro k hk
  interval_cases k
  · exact sh67_0_len
  · exact sh67_1_len
  · exact sh67_2_len
  · exact sh67_3_len
  · exact sh67_4_len
  · exact sh67_5_len

end TauTrack.Level67
