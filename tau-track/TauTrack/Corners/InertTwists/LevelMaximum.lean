/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.GlobalExchange

/-!
# Maximizing at a prescribed size, then maximizing overlap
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


/-- A fresh place detecting one class, for either parity. -/
theorem detect_fresh (hB : B.Finite) (s avoid : Finset P) :
    ∃ r ∉ s ∪ avoid, ordExp p (locAtPow W p (m+1) r.1 (κ s)) = ordExp p (κ s) := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hfin : (B ∪ (↑((s ∪ avoid).image (fun u => u.1.v)) : Set _)).Finite :=
    hB.union (Finset.finite_toSet _)
  obtain ⟨δ,hδ,he⟩ : ∃ δ : ZMod (p^(m+1)), δ * δ = 1 ∧
      galoisConj ℚ K σ W (p^(m+1)) g (κ s) = δ • κ s := by
    rcases Nat.even_or_odd s.card with hs | hs
    · exact ⟨-1, by simp, by rw [neg_one_smul]; exact even_sign pts h2 hρ hg hs⟩
    · exact ⟨1, by simp, by rw [one_smul]; exact odd_fixed pts h2 hρ hg hs⟩
  obtain ⟨r,hr,hrz,-⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn (κ s) (κ s) (δ₁ := δ) (δ₂ := δ)
    hδ hδ he he _ hfin
  refine ⟨⟨r, fun h => hr (Or.inl h)⟩,?_,hrz⟩
  exact fun h => hr (Or.inr (Finset.mem_image.mpr ⟨_,h,rfl⟩))

theorem pad_order (hB : B.Finite) {s : Finset P} {n : ℕ} (hn : s.card ≤ n) :
    ∃ t : Finset P, t.card = n ∧ s ⊆ t ∧ ordExp p (κ s) ≤ ordExp p (κ t) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨s,rfl,Finset.Subset.refl _,le_rfl⟩
  | succ n _ ih =>
    obtain ⟨t,ht,hst,ho⟩ := ih
    obtain ⟨r,hr,he⟩ := detect_fresh pts h2 hρ hB t ∅
    have hrt : r ∉ t := fun h => hr (Finset.mem_union_left _ h)
    exact ⟨insert r t, by rw [Finset.card_insert_of_notMem hrt,ht],
      hst.trans (Finset.subset_insert _ _),
      ho.trans (he.symm.le.trans (grow_singular pts h2 hρ hrt).1)⟩

/-- Maximize a bounded score on a possibly infinite set of supports. -/
private theorem bounded_max {α : Type*} (f : α → ℕ) (S : Set α) (a : α) (ha : a ∈ S)
    (n : ℕ) (h : ∀ t, f t ≤ n) : ∃ t ∈ S, ∀ u ∈ S, f u ≤ f t := by
  have hf : (f '' S).Finite := (Set.finite_Iic n).subset (by
    rintro _ ⟨u, -, rfl⟩
    exact h u)
  obtain ⟨t,ht,hm⟩ := Set.Finite.exists_maximalFor' f S hf ⟨a,ha⟩
  exact ⟨t,ht,fun u hu => le_of_not_gt fun h' => h'.not_ge (hm hu h'.le)⟩

theorem exists_level_max (hB : B.Finite) (n : ℕ) :
    ∃ t : Finset P, t.card = n ∧ MaxThrough pts h2 hρ t := by
  obtain ⟨a,ha,-⟩ := pad_order pts h2 hρ hB (s := ∅) (n := n) (by simp)
  obtain ⟨t,ht,hm⟩ := bounded_max (fun u => ordExp p (κ u))
    {u : Finset P | u.card = n} a ha (m+1) (fun _ => ordExp_le_zmod (N := m+1) _)
  change t.card = n at ht
  refine ⟨t,ht,fun u hu => ?_⟩
  obtain ⟨v,hv,-,he⟩ := pad_order pts h2 hρ hB (hu.trans ht.le)
  exact he.trans (hm v hv)

/-- Pick a maximum two levels up with as many common primes as possible. -/
def ClosestMax (s w : Finset P) : Prop :=
  w.card = s.card + 2 ∧ MaxThrough pts h2 hρ w ∧
  ∀ v : Finset P, v.card = w.card → MaxThrough pts h2 hρ v → (v ∩ s).card ≤ (w ∩ s).card

theorem exists_closest (hB : B.Finite) (s : Finset P) :
    ∃ w : Finset P, ClosestMax pts h2 hρ s w := by
  obtain ⟨t,ht,hm⟩ := exists_level_max pts h2 hρ hB (s.card+2)
  obtain ⟨w,⟨hw,hwm⟩,hu⟩ := bounded_max (fun v : Finset P => (v ∩ s).card)
    {v | v.card = s.card+2 ∧ MaxThrough pts h2 hρ v} t ⟨ht,hm⟩ s.card
    (fun _ => Finset.card_le_card Finset.inter_subset_right)
  exact ⟨w,hw,hwm,fun v hv hm' => hu v ⟨hv.trans hw,hm'⟩⟩

end TauTrack.Corners.InertTwists
