/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddReadings
import TauTrack.Corners.InertTwists.EvenSiteBound

/-!
# An upper bound across three consecutive steps
-/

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
local notation "L" => locAtPow W p (m+1)


/-- If two sites suffice to bound the positive kernel by p^e, then
a larger odd jump must satisfy this bound across three steps. -/
theorem ReadySource.odd_window (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {t : Finset P} (ct : t.card = 2) {e : ℕ}
    (kill : ∀ v, StrictAt σ t 1 v → p^e • v = 0)
    (hn : 3 ≤ n) (on : Odd n) (gap : M₀ (n-1) + e < M₀ n) :
    M₀ n + 1 ≤ M₀ (n-3) + M₀ 2 + e := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hB := D.finite_excluded
  have start (l : ℕ) : 1 ≤ M₀ l :=
    he.ge.trans (le_peak T h2 hρ (by simp : (∅ : Finset P).card ≤ l))
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero (by have := start 1; omega : M₀ 1 ≠ 0)
  obtain ⟨b,eb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M₀ n ≠ 0)
  obtain ⟨a,ea⟩ := Nat.exists_eq_succ_of_ne_zero
    (by have := start (n-3); omega : M₀ (n-3) ≠ 0)
  obtain ⟨w,cw,mw⟩ := exists_level_max (m := m) T h2 hρ hB n
  have top := peak_eq T h2 hρ mw
  rw [cw] at top
  have recW : RecordAt T h2 hρ w b := by
    refine ⟨mw,top.symm.trans eb,fun v hv' => ?_⟩
    exact (le_peak T h2 hρ (by omega : v.card ≤ n-1)).trans (by omega)
  obtain ⟨s,k,cs,es,ek,lt,wd,read⟩ := odd_readings T h2 hρ hB hv he ed
    ct kill recW (by rwa [cw]) (by rw [cw]; omega)
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have bound := D.even_site_bound hc σ h2 hρ h hu ht hdv es ne (d := d-(b-k)+e+a)
  have low (j : P) (hj : j ∈ s) (v : Finset P) (cv : v.card+1 = s.card) :
      ordExp p (L j.1 (κ v)) ≤ d-(b-k)+e+a+1 := by
    have ov : Odd v.card := by
      rw [Nat.odd_iff]
      have := Nat.odd_iff.mp on
      omega
    have bv : BoundedAt a v (κ v) := record_bounded T h2 hρ fun l hl =>
      (le_peak T h2 hρ (by omega : l.card ≤ n-3)).trans ea.le
    have h0 := read j hj _ (odd_scaled T h2 hρ hv ov bv)
    rw [map_nsmul,← mul_smul,← pow_add,← Nat.add_assoc] at h0
    exact ordExp_le_of_pow_nsmul h0
  have le := bound low
  have mono := peak_mono (m := m) T h2 hρ hB (show 1 ≤ 2 by decide)
  omega

/-- The three-step bound at the first possible level has no slack. -/
theorem ReadySource.third_bound (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {t : Finset P} (ct : t.card = 2) {e : ℕ}
    (kill : ∀ v, StrictAt σ t 1 v → p^e • v = 0) :
    M₀ 3 ≤ M₀ 2 + e := by
  by_contra! gap
  have le := D.odd_window hc σ h2 hρ h hu ht hdv ct kill (le_refl 3)
    (by decide : Odd 3) gap
  have he := (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.1
  have start := peak_start T h2 hρ he
  change M₀ 3 + 1 ≤ M₀ 0 + M₀ 2 + e at le
  omega

end TauTrack.Corners.InertTwists
