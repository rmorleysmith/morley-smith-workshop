/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ExchangeFailure

/-!
# Global maxima as local maxima one level higher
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


/-- Order exponent through size n, with a maximum attained on size n. -/
def peak (n : ℕ) : ℕ :=
  sSup {a : ℕ | ∃ s : Finset P, s.card ≤ n ∧ ordExp p (κ s) = a}

theorem le_peak {s : Finset P} {n : ℕ} (h : s.card ≤ n) :
    ordExp p (κ s) ≤ peak pts h2 hρ (m := m) n := by
  apply le_csSup _ (show ordExp p (κ s) ∈ {a : ℕ | ∃ t : Finset P,
    t.card ≤ n ∧ ordExp p (κ t) = a} from ⟨s,h,rfl⟩)
  refine ⟨m+1,?_⟩
  rintro a ⟨u,-,rfl⟩
  exact ordExp_le_zmod (N := m+1) _

theorem peak_eq {s : Finset P} (h : MaxThrough pts h2 hρ s) :
    peak (m := m) pts h2 hρ s.card = ordExp p (κ s) := by
  apply le_antisymm _ (le_peak pts h2 hρ le_rfl)
  refine csSup_le ⟨_,s,le_rfl,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht

theorem peak_mono (hB : B.Finite) : Monotone (peak (m := m) pts h2 hρ) := by
  intro a b hab
  obtain ⟨s,rfl,hs⟩ := exists_level_max pts h2 hρ (m := m) hB a
  rw [peak_eq pts h2 hρ hs]
  exact le_peak pts h2 hρ hab

/-- The maximum at one level is the maximum local order at the next.
A prime witnessing the local maximum may avoid any fixed finite list. -/
theorem peak_local (hB : B.Finite) (n : ℕ) (avoid : Finset P) :
    IsGreatest {a : ℕ | ∃ w : Finset P, w.card = n+1 ∧ ∃ i ∈ w, i ∉ avoid ∧
      ordExp p (locAtPow W p (m+1) i.1 (κ w)) = a} (peak (m := m) pts h2 hρ n) := by
  constructor
  · obtain ⟨s,hs,hm⟩ := exists_level_max pts h2 hρ (m := m) hB n
    obtain ⟨r,hr,he⟩ := detect_fresh pts h2 hρ hB s avoid
    have hrs : r ∉ s := fun h => hr (Finset.mem_union_left _ h)
    refine ⟨insert r s, by rw [Finset.card_insert_of_notMem hrs,hs],
      r,Finset.mem_insert_self _ _,fun h => hr (Finset.mem_union_right _ h),?_⟩
    rw [(edge_order pts h2 hρ (Finset.mem_insert_self r s)).1,
      Finset.erase_insert hrs,he,← hs,peak_eq pts h2 hρ hm]
  · rintro a ⟨w,hw,i,hi,-,rfl⟩
    rw [(edge_order pts h2 hρ hi).1]
    exact (local_le_global i _).trans (le_peak pts h2 hρ (by
      rw [Finset.card_erase_of_mem hi,hw,Nat.add_sub_cancel]))

/-- When the exterior test holds the intermediate peak is the upper
endpoint. A strict increase therefore rules out the arithmetic mean. -/
theorem peak_plateau (hB : B.Finite) {s : Finset P} (h : ExteriorFull pts h2 hρ s) :
    peak (m := m) pts h2 hρ (s.card+1) = peak (m := m) pts h2 hρ (s.card+2) := by
  obtain ⟨w,hw,j,hj,hjs,he⟩ := h
  apply le_antisymm (peak_mono pts h2 hρ hB (Nat.le_succ _))
  have hle := (peak_local pts h2 hρ hB (s.card+1) s).2
    (show ordExp p (κ w) ∈ {a : ℕ | ∃ v : Finset P, v.card = s.card+1+1 ∧ ∃ i ∈ v,
      i ∉ s ∧ ordExp p (locAtPow W p (m+1) i.1 (κ v)) = a} from ⟨w,hw.1,j,hj,hjs,he⟩)
  change peak (m := m) pts h2 hρ (s.card+2) ≤ _
  rw [← hw.1, peak_eq pts h2 hρ hw.2.1]
  exact hle

end TauTrack.Corners.InertTwists
