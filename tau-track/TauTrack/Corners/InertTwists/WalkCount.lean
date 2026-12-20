/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.WalkSplit

/-!
# The remaining strict group along a finite maximizing walk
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


/-- At one step the gain counts the two independent digits, even if
the largest derivative never reaches the coefficient depth. -/
theorem max_pair_count (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s t : Finset P} (hs : Even s.card) (ms : MaxThrough pts h2 hρ s)
    (pos : 0 < ordExp p (κ s)) (pair : MaxPair pts h2 hρ s t) :
    ordExp p (κ s) ≤ ordExp p (κ t) ∧
    Nat.card (strictGroup σ s 1) = p^(2*(ordExp p (κ t) - ordExp p (κ s))) *
      Nat.card (strictGroup σ t 1) ∧
    (ordExp p (κ t) = ordExp p (κ s) → ∀ x, StrictAt σ s 1 x → x = 0) := by
  have le : ordExp p (κ s) ≤ ordExp p (κ t) := by
    obtain ⟨i,r,⟨-,hmax⟩,hr,rfl,-,ei⟩ := pair
    exact (hmax s (by omega)).trans (ei.symm.le.trans (grow_singular pts h2 hρ hr).1)
  obtain ⟨⟨e⟩,kill⟩ := max_pair_split pts h2 hρ hB hv hs ms pos pair (Nat.add_sub_of_le le).symm
  refine ⟨le,?_,fun h x hx => ?_⟩
  · have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [← Nat.card_congr e.toEquiv,Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card
      (α := ZMod _), ZMod.card,two_mul,← pow_add]
  · simpa only [h,Nat.sub_self,pow_zero,one_smul] using kill x hx

/-- Once there has been a flat step the kernel is trivial. Otherwise
the derivative order has grown by at least one per pair. -/
theorem walk_count (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (f : ℕ → Finset P)
    (walk : ∀ n < m, Even (f n).card ∧ MaxThrough pts h2 hρ (f n) ∧
      0 < ordExp p (κ (f n)) ∧ MaxPair pts h2 hρ (f n) (f (n+1)))
    (n : ℕ) (hn : n ≤ m) :
    ordExp p (κ (f 0)) ≤ ordExp p (κ (f n)) ∧
    Nat.card (strictGroup σ (f 0) 1) =
      p^(2*(ordExp p (κ (f n)) - ordExp p (κ (f 0)))) * Nat.card (strictGroup σ (f n) 1) ∧
    (ordExp p (κ (f 0)) + n ≤ ordExp p (κ (f n)) ∨ ∀ x, StrictAt σ (f n) 1 x → x = 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨le,eq,alt⟩ := ih (by omega)
    obtain ⟨hs,ms,pos,pair⟩ := walk n hn
    obtain ⟨le',eq',flat⟩ := max_pair_count pts h2 hρ hB hv hs ms pos pair
    refine ⟨le.trans le',?_,?_⟩
    · rw [eq,eq',← mul_assoc,← pow_add]
      congr 2
      omega
    have sub : f n ⊆ f (n+1) := by
      obtain ⟨i,r,-,-,ht,-⟩ := pair
      rw [ht]
      exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    by_cases h : ordExp p (κ (f 0)) + (n+1) ≤ ordExp p (κ (f (n+1)))
    · exact Or.inl h
    have hz : ∀ x, StrictAt σ (f n) 1 x → x = 0 := by
      rcases alt with hl | hz
      · exact flat (by omega)
      exact hz
    exact Or.inr fun x hx => hz x ⟨hx.1,hx.2.1,fun j hj => hx.2.2 j (sub hj)⟩

end TauTrack.Corners.InertTwists
