/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RisePrime

/-!
# An interior comparison at a strict record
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


/-- The exponent C=b+1 is a new record at w. -/
def RecordAt (w : Finset P) (b : ℕ) : Prop :=
  MaxThrough pts h2 hρ w ∧ ordExp p (κ w) = b+1 ∧
    ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ b

theorem record_bound {w t : Finset P} (hw : RecordAt pts h2 hρ w b)
    (hc : t.card ≤ w.card) {i : P} (hi : i ∈ t) :
    ordExp p (locAtPow W p (m+1) i.1 (κ t)) ≤ b := by
  rw [(edge_order pts h2 hρ hi).1]
  exact (local_le_global i _).trans (hw.2.2 _ ((Finset.card_erase_lt_of_mem hi).trans_le hc))

/-- The parent s can be any smaller subset of opposite parity whose
order bounds all the local orders on w. Reciprocity forces it to be a
single deletion, and gives a second record on the replacement support. -/
theorem inside_rise (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w s : Finset P} (hw : RecordAt pts h2 hρ w b)
    {δ : ℤ} (fw : AtSign w δ) (fs : AtSign s (-δ)) (hs : s ⊂ w)
    (es : ordExp p (κ s) = k+1) (hx : BoundedAt k w (κ w)) (avoid : Finset P) :
    ∃ r ∉ w ∪ avoid, ∃ i ∈ w, i ∉ s ∧ w = insert i s ∧
      ordExp p (locAtPow W p (m+1) i.1 (κ w)) = k+1 ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ w)) = b+1 ∧
      ordExp p (locAtPow W p (m+1) i.1 (κ (insert r s))) = b+1 ∧
      ordExp p (κ (insert r s)) = b+1 := by
  obtain ⟨r,hr,hrw,hrs⟩ := rise_prime pts h2 hρ hB fw fs avoid
  have hr' : r ∉ w := fun h => hr (Finset.mem_union_left _ h)
  have hsr : r ∉ s := fun h => hr' (hs.1 h)
  have hcard := Finset.card_lt_card hs
  have hc : (insert r s).card ≤ w.card := by rw [Finset.card_insert_of_notMem hsr]; omega
  have hy := (hw.1 _ hc).trans hw.2.1.le
  have ay : AwayAt (insert r w) (κ (insert r s)) := by
    simpa only [one_smul] using (ring_away pts h2 hρ hv (insert r s)).mono
      (Finset.insert_subset_insert r hs.1) 1
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have fd : δ*δ = 1 := by rcases fw with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> decide
  have fy : AtSign (insert r s) δ := by simpa using fs.insert hsr
  have ex := hrw.trans hw.2.1
  obtain ⟨i,hi,hiw,hiy⟩ := rise_local hK h2 hρ hg (local_order_le r.1 ex) hr'
    (good _ r.2) fd hw.2.1.le hy (signed_derivative pts h2 hρ hg fw)
    (signed_derivative pts h2 hρ hg fy) (ring_away pts h2 hρ hv w) ay hx ex
    ((grow_singular pts h2 hρ hsr).2 k (hrs.trans es))
  have his : i ∉ s := fun h => (Nat.not_succ_le_self b)
    (hiy.trans (record_bound pts h2 hρ hw hc (Finset.mem_insert_of_mem h)))
  have hl := hiy.trans (local_le_global i _)
  have hc' : w.card ≤ (insert r s).card := le_of_not_gt fun h =>
    Nat.not_succ_le_self b (hl.trans (hw.2.2 _ h))
  have he : w = insert i s := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hi hs.1) (by rwa [Finset.card_insert_of_notMem his,
      ← Finset.card_insert_of_notMem hsr])).symm
  have hi' := (pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _) _).mp (hx i hi)
  exact ⟨r,hr,i,hi,his,he,le_antisymm hi' hiw,ex,
    le_antisymm ((local_le_global i _).trans hy) hiy,le_antisymm hy hl⟩

end TauTrack.Corners.InertTwists
