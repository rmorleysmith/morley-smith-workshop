/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EarlyJump

/-!
# A missing square forces an exact repetition of the singleton jump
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

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


local notation "M₀" => peak (m := m) T h2 hρ
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

/-- A missing square forces a positive singleton jump, repeated
exactly and outside any finite list above the chosen support. -/
theorem ReadySource.early_repeat (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {b d : ℕ} (e₁ : M₀ 1 = d+1) {w : Finset P}
    (ew : Even w.card) (mw : MaxThrough T h2 hρ w) (hw : ordExp p (κ w) = b+1)
    (prior : ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ d+1)
    (short : ¬ p^(2*b) ∣ X₀) :
    0 < d ∧ d < b ∧ M₀ (w.card+1) = b+1+d ∧
      ∀ avoid : Finset P, ∃ r ∉ w ∪ avoid, ordExp p (κ (insert r w)) = b+1+d := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,hs,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have fail : ¬ p^(m+1+2*b) ∣ Nat.card ((W⁄K).selmerGroup
      (placeEmb (K := K)) (p^(m+1))) := by
    rwa [hs,pow_add,Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)]
  obtain ⟨i,mi,-⟩ := peak_singleton T h2 hρ D.finite_excluded he
  have ei := (peak_eq T h2 hρ mi).symm
  rw [Finset.card_singleton,e₁] at ei
  have lt := (shortfall_line T h2 hρ D.finite_excluded hv he hz ez mi ei fail).1
  have hm : MaxThrough (m := m) T h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  have e₀ : M₀ 0 = 1 := (peak_eq T h2 hρ hm).trans he
  have cap : M₀ (w.card+1) ≤ b+1+d := by
    have bound := odd_le_first T h2 hρ D.finite_excluded hv (by omega) ew
    rw [e₁,e₀,peak_eq T h2 hρ mw,hw] at bound
    omega
  have upper (r : P) : ordExp p (κ (insert r w)) ≤ M₀ (w.card+1) :=
    le_peak T h2 hρ (Finset.card_insert_le _ _)
  have pos : 0 < d := by
    by_contra! flat
    have ne : w.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,he] at hw
      omega
    obtain ⟨silent,detect,swap⟩ :=
      early_shadow T h2 hρ D.finite_excluded hv he hz ez mi ei fail ew mw hw prior
    apply D.no_residual_children hc σ h2 hρ h hu ht hdv ne b
    apply residual_children_of_replacement T h2 hρ hv ew silent detect swap
    intro r _
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _)]
    exact (upper r).trans (by omega)
  have jump := early_jump T h2 hρ D.finite_excluded hv he hz ez mi ei fail ew mw hw prior pos
  obtain ⟨r,_,le⟩ := jump ∅
  refine ⟨pos,lt,le_antisymm cap (le.trans (upper r)),fun avoid => ?_⟩
  obtain ⟨s,hs',lower⟩ := jump avoid
  exact ⟨s,hs',le_antisymm ((upper s).trans cap) lower⟩

end TauTrack.Corners.InertTwists
