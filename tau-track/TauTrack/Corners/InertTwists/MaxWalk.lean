/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ExteriorPath

/-!
# A nested walk through all maxima with a fixed finite exclusion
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

variable {b k : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


/-- A maximizing pair of edges. Record both of the localization tests
at the second prime, so that the walk also feeds the kernel calculation. -/
def MaxPair (s v : Finset P) : Prop :=
  ∃ ℓ r : P, Reaches pts h2 hρ s ℓ ∧ r ∉ insert ℓ s ∧
    v = insert r (insert ℓ s) ∧
    ordExp p (locAtPow W p (m+1) r.1 (κ s)) = ordExp p (κ s) ∧
    ordExp p (locAtPow W p (m+1) r.1 (κ (insert ℓ s))) = ordExp p (κ (insert ℓ s))

def EvenMaximum (avoid s : Finset P) : Prop :=
  Disjoint s avoid ∧ Even s.card ∧ MaxThrough pts h2 hρ s ∧ 0 < ordExp p (κ s)

theorem next_max_pair (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u avoid : Finset P} (hu : ordExp p (κ u) = m+1)
    (rule : ExchangeCriterion pts h2 hρ avoid u.card)
    {s : Finset P} (h : EvenMaximum pts h2 hρ avoid s) :
    ∃ v : Finset P, EvenMaximum pts h2 hρ avoid v ∧ MaxPair pts h2 hρ s v := by
  obtain ⟨ha,hs,hm,he⟩ := h
  have hex : ∃ ℓ ∉ avoid, Reaches pts h2 hρ s ℓ := by
    by_cases hf : m+1 ≤ ordExp p (κ s)
    · obtain ⟨ℓ,hℓ,hreach,-⟩ := full_extension pts h2 hρ hB (s := s)
        (le_antisymm (ordExp_le_zmod (p := p) (N := m+1) (κ s)) hf) avoid
      exact ⟨ℓ,hℓ,hreach⟩
    have hlt : s.card < u.card := by
      by_contra! hge
      exact hf (hu.symm.le.trans (hm u hge))
    obtain ⟨t,ht,path⟩ := rule s ha hlt hs hm he (lt_of_not_ge hf)
    exact reaches_of_exterior pts h2 hρ hB hv hs hm he
      (path_exterior pts h2 hρ hB hv path ht) avoid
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

/-- One nested sequence across *all* pairs of levels at fixed modulus.
Once a full class is reached, no additional comparison is needed. -/
theorem max_walk (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u avoid : Finset P} (hu : ordExp p (κ u) = m+1)
    (rule : ExchangeCriterion pts h2 hρ avoid u.card)
    (h0 : 0 < ordExp p (κ ∅)) :
    ∃ f : ℕ → Finset P, f 0 = ∅ ∧ ∀ n,
      (f n).card = 2*n ∧ EvenMaximum pts h2 hρ avoid (f n) ∧
      MaxPair pts h2 hρ (f n) (f (n+1)) := by
  let V := {s : Finset P // EvenMaximum pts h2 hρ avoid s}
  have hs : ∀ a : V, ∃ b : V, MaxPair pts h2 hρ a.val b.val := by
    intro a
    obtain ⟨b,hb,he⟩ := next_max_pair pts h2 hρ hB hv hu rule a.property
    exact ⟨⟨b,hb⟩,he⟩
  choose step hstep using hs
  have hm : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  let start : V := ⟨∅,by simp [EvenMaximum,hm,h0]⟩
  let f : ℕ → V := fun n => Nat.rec start (fun _ a => step a) n
  refine ⟨fun n => (f n).val,rfl,fun n => ⟨?_,(f n).property,hstep (f n)⟩⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨ℓ,r,⟨hl,-⟩,hr,hv',-⟩ := hstep (f n)
    change (step (f n)).val.card = _
    rw [hv',Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem hl,ih]
    omega

end TauTrack.Corners.InertTwists
