/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.DetectorExchange
public import TauTrack.Corners.InertTwists.BlockedSwap

/-!
# Every even gain is bounded by a gain through any maximizing singleton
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

/-- An even jump at any height can be matched or exceeded on a pair
through a prescribed maximizing singleton, with finite avoidance. -/
theorem ReadySource.even_exchange (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (even : Even n) {i : P} (mi : MaxThrough T h2 hρ {i}) (avoid : Finset P) :
    ∃ r ∉ insert i avoid, M₀ n + M₀ 1 ≤ ordExp p (κ (insert r {i})) + M₀ (n-1) := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hB := D.finite_excluded
  have ei := peak_eq T h2 hρ mi
  rw [Finset.card_singleton] at ei
  by_cases le : M₀ n ≤ M₀ (n-1)
  · obtain ⟨r,hr,er⟩ := detect_fresh T h2 hρ hB {i} avoid
    rw [Finset.singleton_union] at hr
    have hr' : r ∉ ({i} : Finset P) := fun e => hr (by simp [Finset.mem_singleton.mp e])
    have ge := ei.le.trans (er.ge.trans (grow_singular T h2 hρ hr').1)
    exact ⟨r,hr,by omega⟩
  obtain ⟨w,cw,mw⟩ := exists_level_max (m := m) T h2 hρ hB n
  have top := peak_eq T h2 hρ mw
  rw [cw] at top
  have ew : Even w.card := by rwa [cw]
  have ne : w.Nonempty := Finset.card_pos.mp (by
    by_contra! h0
    have hn : n = 0 := by omega
    exact le (by rw [hn]))
  have lo := he.ge.trans (mi ∅ (by simp))
  have start := he.ge.trans (le_peak T h2 hρ (show (∅ : Finset P).card ≤ n-1 by simp))
  obtain ⟨c,ec⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ {i}) ≠ 0)
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M₀ (n-1) ≠ 0)
  obtain ⟨b,eb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ w) ≠ 0)
  have lt : d < b := by omega
  by_contra! no
  have kill : ∀ x, StrictAt σ {i} (-1) x → p^(b-(d+1)) • x = 0 := by
    apply (strict_gain T h2 hρ hB hv (δ := 1) (.inr ⟨by simp,rfl⟩) ec mi avoid _).mpr
    rw [Finset.singleton_union]
    intro r hr
    have := no r hr
    omega
  obtain ⟨silent,detect,swap⟩ := blocked_replacements T h2 hρ hB hv he hz ez mi lt kill
    ew mw eb (fun s hs => (le_peak T h2 hρ (by omega : s.card ≤ n-1)).trans ed.le)
  obtain ⟨r,_,dr,j,hj,up⟩ := D.detector_exchange hc σ h2 hρ h hu ht hdv ew ne silent detect
  exact (Nat.not_succ_le_self b) (up.trans (swap r dr j hj))

end TauTrack.Corners.InertTwists
