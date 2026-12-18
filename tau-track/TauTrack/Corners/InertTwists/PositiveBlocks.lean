/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.ThirdFactor
import TauTrack.Corners.InertTwists.DetectedSplit

/-!
# Two consecutive positive pairs and the residual four-site group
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

attribute [local instance] strict_finite
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "c₀" => invFactorExp p G₀
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

local notation "J" => (fun (s : Finset P) => strictGroup σ s 1)
local notation "C" => (fun (d : ℕ) => ZMod (p^d) × ZMod (p^d))
local notation "d₁" => (M₀ 1 - 1)
local notation "d₃" => (M₀ 3 - M₀ 2)

/-- The first pair may reach a higher peak than either singleton.
Choose the second site to detect the first singleton. -/
theorem ReadySource.first_positive_block (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (avoid : Finset P) :
    ∃ t : Finset P, t.card = 2 ∧ MaxThrough T h2 hρ t ∧
      Nonempty ((C d₁ × J t) ≃+ G₀) ∧ (∀ x : G₀, p^d₁ • x = 0) := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hB := D.finite_excluded
  obtain ⟨i,mi,k,ek⟩ := peak_singleton T h2 hρ hB he
  obtain ⟨j,hj,mj⟩ := D.pair_exchange hc σ h2 hρ h hu ht hdv mi avoid
  have ji : j ∉ ({i} : Finset P) := fun hh => hj (by simp [Finset.mem_singleton.mp hh])
  obtain ⟨r,hr,mr,det,-⟩ := adjacent_readings T h2 hρ hB hv
    (δ := 1) (.inr ⟨by simp,rfl⟩) mi ek ji mj avoid
  have ri : r ∉ ({i} : Finset P) := fun hh => hr (Finset.mem_union_left _ hh)
  have emp : MaxThrough (m := m) T h2 hρ ∅ := by
    intro t ht'
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht')]
  have top := peak_eq T h2 hρ mi
  rw [Finset.card_singleton] at top
  have split := detected_split T h2 hρ hB hv (δ := -1)
    (.inl ⟨by simp,rfl⟩) emp (k := 0) he (Finset.notMem_empty i) mi
    (det.trans ek.symm) (d := d₁) (by change ordExp p (κ {i}) = _; omega)
  rw [neg_neg] at split
  exact ⟨insert r {i},by rw [Finset.card_insert_of_notMem ri,Finset.card_singleton],mr,
    split.1, fun x => Subtype.ext (split.2 _ x.property)⟩

/-- At every maximizing pair the next positive block can be taken
through a maximizing triple. The fourth site detects that triple. -/
theorem ReadySource.second_positive_block (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {t : Finset P} (ct : t.card = 2) (mt : MaxThrough T h2 hρ t)
    (avoid : Finset P) :
    ∃ w : Finset P, w.card = 4 ∧ t ⊆ w ∧ M₀ 3 ≤ ordExp p (κ w) ∧
      Nonempty ((C d₃ × J w) ≃+ J t) ∧ (∀ x : J t, p^d₃ • x = 0) := by
  obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hB := D.finite_excluded
  obtain ⟨i,hi,mi⟩ := D.triple_exchange hc σ h2 hρ h hu ht hdv ct mt avoid
  have hit : i ∉ t := fun a => hi (Finset.mem_union_left _ a)
  obtain ⟨r,hr,det⟩ := detect_fresh T h2 hρ hB (insert i t) avoid
  have hri : r ∉ insert i t := fun a => hr (Finset.mem_union_left _ a)
  have pt := peak_eq T h2 hρ mt
  have pi := peak_eq T h2 hρ mi
  rw [ct] at pt
  rw [Finset.card_insert_of_notMem hit,ct] at pi
  change M₀ 3 = _ at pi
  have lower := he.ge.trans (mt ∅ (by simp))
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ t) ≠ 0)
  have mono := peak_mono (m := m) T h2 hρ hB (by decide : 2 ≤ 3)
  have split := detected_split T h2 hρ hB hv (δ := -1)
    (.inl ⟨by rw [ct]; decide,rfl⟩) mt ek hit mi det (d := d₃) (by omega)
  rw [neg_neg] at split
  exact ⟨insert r (insert i t),by rw [Finset.card_insert_of_notMem hri,
    Finset.card_insert_of_notMem hit,ct],(Finset.subset_insert _ _).trans (Finset.subset_insert _ _),
    pi.le.trans (det.ge.trans (grow_singular T h2 hρ hri).1),split.1,
    fun x => Subtype.ext (split.2 _ x.property)⟩

end TauTrack.Corners.InertTwists
