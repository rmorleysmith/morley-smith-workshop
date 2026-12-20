/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrefixFactors

/-!
# One finite path forces propagation at every maximum of those sizes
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "c₀" => invFactorExp p G₀

def HasPeakWalk (N : ℕ) (avoid : Finset P) : Prop :=
  ∃ f : ℕ → Finset P, f 0 = ∅ ∧
    (∀ n ≤ N, (f n).card = 2*n ∧ EvenMaximum pts h2 hρ avoid (f n)) ∧
    ∀ n < N, MaxPair pts h2 hρ (f n) (f (n+1))

def UniversalSteps (N : ℕ) : Prop :=
  ∀ s : Finset P, s.card < 2*N → Even s.card → MaxThrough pts h2 hρ s →
    ∀ avoid : Finset P, ∃ r ∉ avoid, Reaches pts h2 hρ s r

variable {N : ℕ}

theorem universal_of_walk (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {avoid : Finset P} (h : HasPeakWalk pts h2 hρ N avoid) :
    UniversalSteps (m := m) pts h2 hρ N := by
  obtain ⟨f,h0,hm,step⟩ := h
  exact fun _ lt hs ms => prefix_universal pts h2 hρ hB hv f
    (fun n hn => ⟨(hm n hn.le).2.2.1,(hm n hn.le).2.2.2.1,(hm n hn.le).2.2.2.2,step n hn⟩)
    h0 hs ms lt

/-- Complete any certified first prime to a maximizing pair by
simultaneous detection. As in MaxWalk.next_max_pair. -/
theorem complete_reach (hB : B.Finite)
    {avoid s : Finset P} (h : EvenMaximum pts h2 hρ avoid s)
    (hex : ∃ ℓ ∉ avoid, Reaches pts h2 hρ s ℓ) :
    ∃ v : Finset P, EvenMaximum pts h2 hρ avoid v ∧ MaxPair pts h2 hρ s v := by
  obtain ⟨ha,hs,-,he⟩ := h
  obtain ⟨ℓ,hℓ,hl,hmax⟩ := hex
  obtain ⟨r,hr,hz,hx⟩ := avoid_prime pts h2 hρ hB avoid hs hl
  have hr' : r ∉ insert ℓ s := fun a => hr (Finset.mem_union_left _ a)
  have hra : r ∉ avoid := fun a => hr (Finset.mem_union_right _ a)
  have hc : (insert r (insert ℓ s)).card = s.card+2 := by
    rw [Finset.card_insert_of_notMem hr', Finset.card_insert_of_notMem hl]
  have heg := hx.symm.le.trans (grow_singular pts h2 hρ hr').1
  refine ⟨_,⟨?_,next_even hs hl hr',fun v hv' => (hmax v (hv'.trans hc.le)).trans heg,
    he.trans_le ((hmax s (by omega)).trans heg)⟩,ℓ,r,⟨hl,hmax⟩,hr',rfl,hz,hx⟩
  simp [Finset.disjoint_insert_left, hra,hℓ,ha]

theorem walk_of_universal (hB : B.Finite)
    (h0 : 0 < ordExp p (κ ∅)) (rule : UniversalSteps (m := m) pts h2 hρ N)
    (avoid : Finset P) : HasPeakWalk pts h2 hρ N avoid := by
  let V := {s : Finset P // EvenMaximum pts h2 hρ avoid s}
  have hs : ∀ a : V, ∃ b : V, a.val.card < 2*N → MaxPair pts h2 hρ a.val b.val := by
    intro a
    by_cases lt : a.val.card < 2*N
    · obtain ⟨b,hb,he⟩ := complete_reach pts h2 hρ hB a.property
        (rule a.val lt a.property.2.1 a.property.2.2.1 avoid)
      exact ⟨⟨b,hb⟩,fun _ => he⟩
    exact ⟨a,fun h => (lt h).elim⟩
  choose step hstep using hs
  have hm : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  let start : V := ⟨∅,by simp [EvenMaximum,hm,h0]⟩
  let f : ℕ → V := fun n => Nat.rec start (fun _ a => step a) n
  have card (n : ℕ) (hn : n ≤ N) : (f n).val.card = 2*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hc := ih (by omega)
      obtain ⟨ℓ,r,⟨hl,-⟩,hr,hv',-⟩ := hstep (f n) (by omega)
      change (step (f n)).val.card = _
      rw [hv',Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem hl,hc]
      omega
  exact ⟨fun n => (f n).val,rfl,fun n hn => ⟨card n hn,(f n).property⟩,
    fun n hn => hstep (f n) (by rw [card n hn.le]; omega)⟩

theorem universal_iff_walk (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (N : ℕ) (avoid : Finset P) :
    UniversalSteps (m := m) pts h2 hρ N ↔ HasPeakWalk pts h2 hρ N avoid :=
  ⟨fun h => walk_of_universal pts h2 hρ hB (by omega) h avoid,
    universal_of_walk pts h2 hρ hB hv⟩

end TauTrack.Corners.InertTwists
