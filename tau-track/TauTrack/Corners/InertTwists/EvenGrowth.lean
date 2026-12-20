/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.OldPrimes

/-!
# Simultaneous detection and growth at the next even index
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

set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1000000

theorem even_sign {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    {s : Finset P} (hs : Even s.card) :
    galoisConj ℚ K σ W (p^(m+1)) g (κ s) = -(κ s) := by
  let C := deepHeegnerConj hK hd h2 (Nat.succ_pos m) hρ pts hg
  unfold ringClassKappa
  dsimp only
  rw [C.galoisConj_kappa]
  simp [hs.neg_one_pow]

theorem child_fixed {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    {s : Finset P} (hs : Even s.card) {ℓ : P} (hl : ℓ ∉ s) :
    galoisConj ℚ K σ W (p^(m+1)) g (κ (insert ℓ s)) = κ (insert ℓ s) := by
  let C := deepHeegnerConj hK hd h2 (Nat.succ_pos m) hρ pts hg
  unfold ringClassKappa
  dsimp only
  rw [C.galoisConj_kappa]
  simp [Finset.card_insert_of_notMem hl, pow_succ, hs.neg_one_pow]

omit [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] in
private theorem grow_aux {n : ℕ} (r : KolyvaginPlacePow K W p n)
    (x y : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^n)))
    (h : singularAt r y ≤ divExp p n (locAtPow W p n r x)) :
    ordExp p (locAtPow W p n r x) ≤ ordExp p y ∧
    ∀ k, ordExp p (locAtPow W p n r x) = k+1 →
      p^k • locAtPow W p n r y ∉ unramifiedAtPow W p n r := by
  have hn := ordExp_le_zmod (p := p) (N := n) (locAtPow W p n r x)
  have he := divExp_le_singDiv (p := p) (N := n) (unramifiedAtPow W p n r) (locAtPow W p n r y)
  have hl := ordExp_map_le (locAtPow W p n r).toAddMonoidHom
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) y)
  change ordExp p (locAtPow W p n r y) ≤ ordExp p y at hl
  change n - singOrd p (unramifiedAtPow W p n r) (locAtPow W p n r y) ≤
    n - ordExp p (locAtPow W p n r x) at h
  change n - ordExp p (locAtPow W p n r y) ≤
    n - singOrd p (unramifiedAtPow W p n r) (locAtPow W p n r y) at he
  constructor
  · omega
  intro k hk
  rw [pow_nsmul_mem_iff_singOrd_le (p := p) (N := n)]
  omega

theorem grow_singular {s : Finset P} {r : P} (hr : r ∉ s) :
    ordExp p (locAtPow W p (m+1) r.1 (κ s)) ≤ ordExp p (κ (insert r s)) ∧
    ∀ k, ordExp p (locAtPow W p (m+1) r.1 (κ s)) = k+1 →
      p^k • locAtPow W p (m+1) r.1 (κ (insert r s)) ∉ unramifiedAtPow W p (m+1) r.1 := by
  have h := deepHeegnerSystem_singDiv_le hK hd h2 (Nat.succ_pos m) hρ pts
    (insert r s) (Finset.mem_insert_self r s)
  rw [Finset.erase_insert hr] at h
  exact grow_aux r.1 (κ s) (κ (insert r s)) h

theorem new_prime (hB : B.Finite) {s : Finset P} (hs : Even s.card) {ℓ : P} (hl : ℓ ∉ s) :
    ∃ r : P, r ∉ insert ℓ s ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ s)) = ordExp p (κ s) ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ (insert ℓ s))) = ordExp p (κ (insert ℓ s)) := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  let t := insert ℓ s
  have hfin : (B ∪ (↑(t.image (fun u => u.1.v)) : Set _)).Finite :=
    hB.union (Finset.finite_toSet _)
  obtain ⟨r,hr,hrz,hrx⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn (κ s) (κ t) (δ₁ := -1) (δ₂ := 1)
    (by simp) (by simp) (by rw [neg_one_smul]; exact even_sign pts h2 hρ hg hs)
    (by rw [one_smul]; exact child_fixed pts h2 hρ hg hs hl) _ hfin
  refine ⟨⟨r,fun h => hr (Or.inl h)⟩,?_,hrz,hrx⟩
  exact fun h => hr (Or.inr (Finset.mem_image.mpr ⟨_,h,rfl⟩))

end TauTrack.Corners.InertTwists
