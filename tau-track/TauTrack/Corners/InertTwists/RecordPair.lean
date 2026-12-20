/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.InsideRise

/-!
# A second record from any surviving opposite-sign ancestor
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


omit [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] in
theorem AtSign.erase {w : Finset P} {δ : ℤ} (hw : AtSign w δ) {i : P} (hi : i ∈ w) :
    AtSign (w.erase i) (-δ) := by
  unfold AtSign
  rw [Finset.card_erase_of_mem hi]
  have h := Finset.card_pos.mpr ⟨i,hi⟩
  rcases hw with ⟨hw,rfl⟩ | ⟨hw,rfl⟩
  · right
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at hw
    exact ⟨by omega, by decide⟩
  · left
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at hw
    exact ⟨by omega, rfl⟩

/-- At least one smaller derivative of the other sign survives. -/
def HasAncestor (w : Finset P) (δ : ℤ) : Prop :=
  ∃ s : Finset P, s ⊂ w ∧ AtSign s (-δ) ∧ 0 < ordExp p (κ s)

/-- A strict record which has any nonzero opposite-sign ancestor has
a second record. The cross localizations both have full order. -/
theorem record_pair (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w : Finset P} (hw : RecordAt pts h2 hρ w b)
    {δ : ℤ} (fw : AtSign w δ) (ha : HasAncestor pts h2 hρ w δ) (avoid : Finset P) :
    ∃ r ∉ w ∪ avoid, ∃ i ∈ w, ∃ s : Finset P, i ∉ s ∧ w = insert i s ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ w)) = b+1 ∧
      ordExp p (locAtPow W p (m+1) i.1 (κ (insert r s))) = b+1 ∧
      RecordAt pts h2 hρ (insert r s) b := by
  obtain ⟨u,hu,fu,eu⟩ := ha
  let T := w.powerset.filter (fun t => t ⊂ w ∧ AtSign t (-δ))
  have hut : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu.1,hu,fu⟩
  obtain ⟨s,hs,hsmax⟩ := T.exists_max_image (fun t => ordExp p (κ t)) ⟨u,hut⟩
  obtain ⟨-,hs,fs⟩ := Finset.mem_filter.mp hs
  obtain ⟨k,es⟩ := Nat.exists_eq_succ_of_ne_zero (eu.trans_le (hsmax u hut)).ne'
  change ordExp p (κ s) = k+1 at es
  have hx : BoundedAt k w (κ w) := by
    intro i hi
    have him : w.erase i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.erase_subset _ _),Finset.erase_ssubset hi,fw.erase hi⟩
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order pts h2 hρ hi).1,← es]
    exact (local_le_global i _).trans (hsmax _ him)
  obtain ⟨r,hr,i,hi,his,he,-,hrw,hiy,ey⟩ := inside_rise pts h2 hρ hB hv hw fw fs hs es hx avoid
  have hrs : r ∉ s := fun h => hr (Finset.mem_union_left _ (hs.1 h))
  have hc : (insert r s).card = w.card := by
    rw [he,Finset.card_insert_of_notMem hrs,Finset.card_insert_of_notMem his]
  refine ⟨r,hr,i,hi,s,his,he,hrw,hiy,?_,ey,?_⟩
  · intro v hv'
    exact (hw.1 _ (hv'.trans hc.le)).trans (hw.2.1.trans ey.symm).le
  exact fun t ht => hw.2.2 _ (ht.trans_le hc.le)

end TauTrack.Corners.InertTwists
