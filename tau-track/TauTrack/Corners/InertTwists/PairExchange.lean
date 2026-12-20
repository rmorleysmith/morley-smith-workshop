/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EarlyExchange
public import TauTrack.Corners.InertTwists.QuadraticWalk

/-!
# Every maximizing singleton extends to the pair peak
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

/-- The maximal pair may be taken through any prescribed maximizing
singleton. Its second prime can avoid an arbitrary finite list. -/
theorem ReadySource.pair_exchange (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {i : P} (mi : MaxThrough T h2 hρ {i}) (avoid : Finset P) :
    ∃ r ∉ insert i avoid, MaxThrough T h2 hρ (insert r {i}) := by
  obtain ⟨r,hr,er⟩ := D.even_exchange hc σ h2 hρ h hu ht hdv
    (by decide : Even 2) mi avoid
  change M₀ 2 + M₀ 1 ≤ _ + M₀ 1 at er
  refine ⟨r,hr,fun s hs => (le_peak T h2 hρ ?_).trans (Nat.le_of_add_le_add_right er)⟩
  exact hs.trans ((Finset.card_insert_le _ _).trans (by simp))

/-- The quadratic pair divisor at every exact trace depth. -/
theorem ReadySource.pair_lower (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    p^(2*(M₀ 2-1)) ∣ X₀ := by
  apply D.quadratic_of_adjacent hc σ h2 hρ h hu ht hdv
  intro s hs ms
  have he := (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.1
  by_cases hz : s.card = 0
  · rw [Finset.card_eq_zero.mp hz]
    obtain ⟨i,mi,-⟩ := peak_singleton (m := m) T h2 hρ D.finite_excluded he
    exact ⟨i,Finset.notMem_empty _,mi⟩
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  exact D.pair_exchange hc σ h2 hρ h hu ht hdv ms ∅

/-- A plateau at size two is precisely the residual negative line.
The right side uses both global peaks, independently of their supports. -/
theorem ReadySource.negative_iff_pair_plateau (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    (¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) ↔ M₀ 2 = M₀ 1 := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  obtain ⟨i,mi,-⟩ := peak_singleton T h2 hρ D.finite_excluded he
  have ei := peak_eq T h2 hρ mi
  rw [Finset.card_singleton] at ei
  rw [small_iff_pair_bound T h2 hρ D.finite_excluded hv he mi ∅]
  constructor
  · intro bound
    obtain ⟨r,hr,mr⟩ := D.pair_exchange hc σ h2 hρ h hu ht hdv mi ∅
    have pair := peak_eq T h2 hρ mr
    have hr' : r ∉ ({i} : Finset P) := hr
    rw [Finset.card_insert_of_notMem hr',Finset.card_singleton] at pair
    exact le_antisymm (pair.le.trans ((bound r hr).trans ei.ge))
      (peak_mono T h2 hρ D.finite_excluded (by decide : 1 ≤ 2))
  intro eq r _
  exact (le_peak T h2 hρ (show (insert r ({i} : Finset P)).card ≤ 2 from
    (Finset.card_insert_le _ _).trans (by simp))).trans (eq.trans ei).le

end TauTrack.Corners.InertTwists
