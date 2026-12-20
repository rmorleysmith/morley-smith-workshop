/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ChainTrace
public import TauTrack.Corners.InertTwists.PairChain

/-!
# Higher derivatives in the four twist families

A single chain gives both divisibilities. The initial localization
forces a trace witness, so no separate upper bound is an input.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

inductive ChainInput (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (m : ℕ) : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)
    (c : PairChain (m := m) (D.doubled hc σ p (Set.Subset.refl _)) h2 hρ ∅ 0) :
    ChainInput N q E W p m

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}


theorem ChainInput.trace (C : ChainInput N q E W p m) :
    TraceWitness N q E W (p^(m+1)) := by
  cases C with
  | mk D hc hu σ h2 hρ c =>
    refine .mk D hc hu ?_
    intro Q he
    apply chain_trace _ h2 hρ c ((2 : ℤ) • Q)
    rw [smul_comm, he]

theorem ChainInput.lower (C : ChainInput N q E W p m) (h : LocalFamily q W A) :
    p^(2*m) ∣ selmerSize W (p^m) := by
  cases C with
  | @mk K _ _ _ _ hK hd D hc hu σ h2 hρ c =>
    have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
    have he := PairChain.lower _ h2 hρ
      (fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w) (by simp) c
    rwa [kernel_empty, Nat.sub_zero] at he

theorem ChainInput.exact_primary (S : ChainInput N q E W p m) (h : LocalFamily q W A)
    (h2 : p ≠ 2) :
    selmerSize W (p^m) = p^(2*m) ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = p^(2*m) ∧
      PairedLayer p (AddCommGroup.primaryComponent W.sha p) := by
  have he (n : ℕ) (hn : m ≤ n) :
      selmerSize W (p^n) = Nat.card (AddCommGroup.primaryComponent W.sha p) := by
    rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow), S.trace.primary_layer h h2 hn]
  obtain ⟨d,hd,hc,-⟩ := S.trace.structure_bound h h2 (le_refl (m+1))
  change selmerSize W (p^(m+1)) ∣ _ at hc
  rw [he _ (Nat.le_succ m)] at hc
  have hl := S.lower h
  have hpair := S.trace.sharp_primary h h2 hl
  rw [he _ le_rfl] at hl ⊢
  have hcard := Nat.dvd_antisymm (hc.trans (pow_dvd_pow _ (Nat.mul_le_mul_left 2 hd))) hl
  exact ⟨hcard,hcard,hpair⟩

end TauTrack.Corners.InertTwists
