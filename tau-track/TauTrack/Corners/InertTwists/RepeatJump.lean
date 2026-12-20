/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ExactSource

/-!
# Repeating an order increase outside any finite set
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

/-- Chebotarev with an extra finite set to avoid, as in EvenGrowth.new_prime. -/
theorem avoid_prime (hB : B.Finite) (avoid : Finset P) {s : Finset P} (hs : Even s.card) {ℓ : P} (hl : ℓ ∉ s) :
    ∃ r : P, r ∉ insert ℓ s ∪ avoid ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ s)) = ordExp p (κ s) ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ (insert ℓ s))) = ordExp p (κ (insert ℓ s)) := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  let t := insert ℓ s
  have hfin : (B ∪ (↑((t ∪ avoid).image (fun u => u.1.v)) : Set _)).Finite :=
    hB.union (Finset.finite_toSet _)
  obtain ⟨r,hr,hrz,hrx⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn (κ s) (κ t) (δ₁ := -1) (δ₂ := 1)
    (by simp) (by simp) (by rw [neg_one_smul]; exact even_sign pts h2 hρ hg hs)
    (by rw [one_smul]; exact child_fixed pts h2 hρ hg hs hl) _ hfin
  refine ⟨⟨r,fun h => hr (Or.inl h)⟩,?_,hrz,hrx⟩
  exact fun h => hr (Or.inr (Finset.mem_image.mpr ⟨_,h,rfl⟩))

/-- Whenever a largest one-prime extension strictly raises the order from
a positive even maximum, there are infinitely many equally good choices.
The two directions have full cross localizations, and these orders
reappear on the two-prime extension by the edge theorem. -/
theorem repeat_jump (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (hzs : ordExp p (κ s) = k+1) {ℓ : P} (hl : ℓ ∉ s)
    (hxℓ : ordExp p (κ (insert ℓ s)) = b+1) (hk : k < b)
    (hmax : ∀ r : P, r ∉ s → ordExp p (κ (insert r s)) ≤ b+1)
    (avoid : Finset P) :
    ∃ r : P, r ∉ insert ℓ s ∪ avoid ∧
      ordExp p (κ (insert r s)) = b+1 ∧
      ordExp p (locAtPow W p (m+1) ℓ.1 (κ (insert r s))) = b+1 ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ (insert ℓ s))) = b+1 ∧
      ordExp p (locAtPow W p (m+1) ℓ.1 (κ (insert r (insert ℓ s)))) = b+1 ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ (insert r (insert ℓ s)))) = b+1 := by
  obtain ⟨r,hra,hz',ho'⟩ := avoid_prime pts h2 hρ hB avoid hs hl
  have hr : r ∉ insert ℓ s := fun h => hra (Finset.mem_union_left _ h)
  have hz := hz'.trans hzs
  have ho := ho'.trans hxℓ
  have hb := local_order_le r.1 ho
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hr' : r ∉ s := fun h => hr (Finset.mem_insert_of_mem h)
  have hx := max_support pts h2 hρ hm ℓ hl
  have hy := max_support pts h2 hρ hm r hr'
  rw [hzs] at hx hy
  have fx := child_fixed pts h2 hρ hg hs hl
  have fy := child_fixed pts h2 hρ hg hs hr'
  have ax := ring_away pts h2 hρ hv (insert ℓ s)
  have ay := ring_away pts h2 hρ hv (insert r s)
  have hn : p^k • locAtPow W p (m+1) r.1 (κ (insert r s)) ∉ unramifiedAtPow W p (m+1) r.1 := by
    exact (grow_singular pts h2 hρ hr').2 k hz
  have he := second_order hK h2 hρ hg hb hk hl hr (good _ ℓ.2) (good _ r.2)
    hxℓ.le (hmax r hr') fx fy ax ay hx hy ho hn

  have hle : ordExp p (locAtPow W p (m+1) ℓ.1 (κ (insert r s))) ≤ ordExp p (κ (insert r s)) :=
    ordExp_map_le (locAtPow W p (m+1) ℓ.1).toAddMonoidHom
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ (insert r s)))
  refine ⟨r,hra,le_antisymm (hmax r hr') (he.symm.le.trans hle),he,ho,?_,?_⟩
  · rw [Finset.insert_comm]
    have hℓr : ℓ ∉ insert r s := by simp at hr; simp [hl, Ne.symm hr.1]
    rw [(edge_order pts h2 hρ (Finset.mem_insert_self ℓ (insert r s))).1,
      Finset.erase_insert hℓr, he]
  · rw [(edge_order pts h2 hρ (Finset.mem_insert_self r (insert ℓ s))).1,
      Finset.erase_insert hr, ho]

end TauTrack.Corners.InertTwists
