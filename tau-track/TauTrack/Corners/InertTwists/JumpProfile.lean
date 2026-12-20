/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.CompressRise

/-!
# Antitonicity of the gains on a maximizing walk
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


local notation "M" => peak (m := m) pts h2 hρ

/-- A jump cannot exceed the next jump at any earlier nonzero
maximizing subset of opposite sign. -/
theorem jump_at_subset (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w s : Finset P} {δ : ℤ} (fw : AtSign w δ) (fs : AtSign s (-δ)) (hs : s ⊆ w)
    (hm : MaxThrough pts h2 hρ s) (he : 0 < ordExp p (κ s))
    {n : ℕ} (hc : w.card = n+1) (hlt : s.card ≤ n) (hw : MaxThrough pts h2 hρ w) :
    M (n+1) - M n ≤ M (s.card+1) - M s.card := by
  obtain ⟨k,es⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hl := le_peak pts h2 hρ (s := s) hlt
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (he.trans_le hl).ne'
  change M n = b+1 at hb
  have hx : BoundedAt b w (κ w) :=
    record_bounded pts h2 hρ (fun t ht => (le_peak pts h2 hρ (s := t) (by omega : t.card ≤ n)).trans hb.le)
  obtain ⟨r,hr,hrise⟩ := compress_rise pts h2 hρ hB hv fw fs hs es (by omega) hx ∅
  have hrs : r ∉ s := fun h => hr (Finset.mem_union_left _ (hs h))
  have hrmax := le_peak pts h2 hρ (s := insert r s) (n := s.card+1)
    (by rw [Finset.card_insert_of_notMem hrs])
  have hmw := peak_eq pts h2 hρ hw
  rw [hc] at hmw
  rw [hmw,hb,peak_eq pts h2 hρ hm]
  omega

/-- Every odd jump is bounded by the singleton jump. This needs
neither a chain nor any primitivity assumption. -/
theorem odd_le_first (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : 0 < ordExp p (κ ∅)) {n : ℕ} (hn : Even n) :
    M (n+1) - M n ≤ M 1 - M 0 := by
  obtain ⟨w,hc,hw⟩ := exists_level_max pts h2 hρ (m := m) hB (n+1)
  have ho : Odd w.card := hc.symm ▸ hn.add_odd (by decide : Odd 1)
  have hm : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  exact jump_at_subset pts h2 hρ hB hv (δ := 1) (.inr ⟨ho,rfl⟩) (.inl ⟨by simp,rfl⟩)
    (Finset.empty_subset _) hm he hc (Nat.zero_le n) hw

/-- For a maximizing walk the successive even-to-even gains form a
nonincreasing sequence. -/
theorem walk_antitone (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {avoid : Finset P} (f : ℕ → Finset P) (walk : ∀ n, (f n).card = 2*n ∧
      EvenMaximum pts h2 hρ avoid (f n) ∧ MaxPair pts h2 hρ (f n) (f (n+1))) :
    Antitone (fun n => M (2*n+2) - M (2*n)) := by
  have sub : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    obtain ⟨ℓ,r,-,-,h,-⟩ := (walk n).2.2
    rw [h]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hp' (n : ℕ) : M (2*n+1) = M (2*n+2) := by
    obtain ⟨a,b⟩ := pair_peaks pts h2 hρ hB (walk n).2.2
    rw [← (walk n).1]
    exact a.trans b.symm
  intro i j hij
  dsimp only
  rw [← hp' i,← hp' j]
  obtain ⟨ℓ,r,⟨hl,hmax⟩,-,-,-⟩ := (walk j).2.2
  obtain ⟨-,es,hm,he⟩ := (walk i).2.1
  have hc : (insert ℓ (f j)).card = 2*j+1 := by rw [Finset.card_insert_of_notMem hl,(walk j).1]
  have ho : Odd (insert ℓ (f j)).card := hc.symm ▸ (even_two_mul j).add_odd (by decide : Odd 1)
  have hw : MaxThrough pts h2 hρ (insert ℓ (f j)) :=
    fun t ht => hmax t (by have := (walk j).1; omega)
  have h := jump_at_subset pts h2 hρ hB hv (δ := 1) (.inr ⟨ho,rfl⟩) (.inl ⟨es,rfl⟩)
    ((show f i ⊆ f j from sub hij).trans (Finset.subset_insert ℓ _)) hm he hc
    (by rw [(walk i).1]; omega) hw
  rwa [(walk i).1] at h

end TauTrack.Corners.InertTwists
