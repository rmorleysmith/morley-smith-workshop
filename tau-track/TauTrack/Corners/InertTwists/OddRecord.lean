/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RecordPair

/-!
# Square divisibility from an odd record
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


open private count_local from TauTrack.Corners.InertTwists.DerivativePair

theorem record_bounded {w : Finset P} (ha : ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ k+1) :
    BoundedAt k w (κ w) := by
  intro i hi
  rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _),(edge_order pts h2 hρ hi).1]
  exact (local_le_global i _).trans (ha _ (Finset.card_erase_lt_of_mem hi))

/-- Both crossed witnesses descend on a strict odd rise. No extension
criterion, choice of maximizing walk or primitive point is needed. -/
theorem odd_record_lower (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : 0 < ordExp p (κ ∅)) {w : Finset P} (hw : RecordAt pts h2 hρ w b)
    (ho : Odd w.card) (hk : k < b)
    (ha : ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ k+1) (avoid : Finset P) :
    ∃ r ∉ w ∪ avoid, ∃ i ∈ w,
      p^(2*(b-k)) * kernelSize σ (insert r w) ∣ kernelSize σ (w.erase i) := by
  have hn : w ≠ ∅ := by intro h; rw [h,Finset.card_empty] at ho; exact Nat.not_odd_zero ho
  have anc : HasAncestor pts h2 hρ w 1 :=
    ⟨∅,Finset.empty_ssubset.mpr (Finset.ne_empty_iff_nonempty.mp hn),.inl ⟨by simp,rfl⟩,he⟩
  obtain ⟨r,hr,i,hi,s,his,ew,hx,hy,hw'⟩ :=
    record_pair pts h2 hρ hB hv hw (.inr ⟨ho,rfl⟩) anc avoid
  have hrs : r ∉ s := fun h => hr (Finset.mem_union_left _ (ew.symm ▸ Finset.mem_insert_of_mem h))
  have hc : (insert r s).card = w.card := by
    rw [ew,Finset.card_insert_of_notMem his,Finset.card_insert_of_notMem hrs]
  have hs : Even s.card := by
    rw [ew,Finset.card_insert_of_notMem his,Nat.odd_iff] at ho
    rw [Nat.even_iff]
    omega
  have bx := record_bounded pts h2 hρ (w := w) ha
  have by' := record_bounded pts h2 hρ (k := k) (w := insert r s) (fun t h => ha t (h.trans_le hc.le))
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  obtain ⟨x,hx',ex,-⟩ := descend_branch hK h2 hρ hg good (odd_fixed pts h2 hρ hg ho)
    (ring_away pts h2 hρ hv w) bx hk.le hw.2.1.le (r := r) hx
  obtain ⟨y,hy',ey,-⟩ := descend_branch hK h2 hρ hg good (child_fixed pts h2 hρ hg hs hrs)
    (ring_away pts h2 hρ hv _) by' hk.le hw'.2.1.le (r := i) hy
  refine ⟨r,hr,i,hi,?_⟩
  rw [ew,Finset.erase_insert his]
  rw [ew] at hx'
  exact count_local (s := s) (ℓ := i) (r := r) (σ := σ) (x := x) (y := y) hx' hy' ex ey

end TauTrack.Corners.InertTwists
