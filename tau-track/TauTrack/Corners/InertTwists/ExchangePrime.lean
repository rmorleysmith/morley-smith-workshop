/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ExchangeLocal

/-!
# Simultaneous detection on arbitrary supports of opposite parity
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


theorem odd_fixed {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    {t : Finset P} (ht : Odd t.card) :
    galoisConj ℚ K σ W (p^(m+1)) g (κ t) = κ t := by
  let C := deepHeegnerConj hK hd h2 (Nat.succ_pos m) hρ pts hg
  unfold ringClassKappa
  dsimp only
  rw [C.galoisConj_kappa]
  simp [ht.neg_one_pow]

/-- The simultaneous choice in EvenGrowth works without containment. -/
theorem exchange_prime (hB : B.Finite) {s t : Finset P}
    (hs : Even s.card) (ht : Odd t.card) (avoid : Finset P) :
    ∃ r : P, r ∉ s ∪ t ∧ r ∉ avoid ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ s)) = ordExp p (κ s) ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ t)) = ordExp p (κ t) := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  let F := s ∪ t ∪ avoid
  have hfin : (B ∪ (↑(F.image (fun u => u.1.v)) : Set _)).Finite :=
    hB.union (Finset.finite_toSet _)
  obtain ⟨r,hr,hrz,hrx⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn (κ s) (κ t) (δ₁ := -1) (δ₂ := 1)
    (by simp) (by simp) (by rw [neg_one_smul]; exact even_sign pts h2 hρ hg hs)
    (by rw [one_smul]; exact odd_fixed pts h2 hρ hg ht) _ hfin
  let q : P := ⟨r,fun h => hr (Or.inl h)⟩
  have hq : q ∉ F := fun h => hr (Or.inr (Finset.mem_image.mpr ⟨q,h,rfl⟩))
  exact ⟨q,fun h => hq (Finset.mem_union_left _ h), fun h => hq (Finset.mem_union_right _ h),
    hrz,hrx⟩

omit [W.IsElliptic] [IsTotallyComplex K] [IsGalois ℚ K] in
theorem local_le_global (i : P) (x : UpperH K W p m) :
    ordExp p (locAtPow W p (m+1) i.1 x) ≤ ordExp p x :=
  ordExp_map_le (locAtPow W p (m+1) i.1).toAddMonoidHom
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x)

theorem bounded_through {s t : Finset P} (hm : MaxThrough pts h2 hρ s)
    (he : ordExp p (κ s) = k+1) (ht : t.card ≤ s.card+1) :
    BoundedAt k t (κ t) := by
  intro i hi
  rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) (locAtPow W p (m+1) i.1 (κ t))), (edge_order pts h2 hρ hi).1, ← he]
  exact (local_le_global i _).trans (hm _ (by rw [Finset.card_erase_of_mem hi]; omega))

omit [W.IsElliptic] [IsTotallyComplex K] [IsGalois ℚ K] in
theorem full_local_of_ne {i : P} {x : UpperH K W p m}
    (h : p^b • locAtPow W p (m+1) i.1 x ≠ 0) :
    b+1 ≤ ordExp p (locAtPow W p (m+1) i.1 x) :=
  lt_of_not_ge (fun he => h ((pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _) b).mpr he))

end TauTrack.Corners.InertTwists
