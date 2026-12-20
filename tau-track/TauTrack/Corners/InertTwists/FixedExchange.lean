/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ExchangeMidpoints

/-!
# Matching a general fixed class by a single derivative extension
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


/-- A fixed class can replace the target derivative. The support t is
arbitrary. Vanishing of the final layer at s excludes an exchange. -/
theorem attain_of_fixed (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s t : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : ordExp p (κ s) = k+1) {x : UpperH K W p m}
    (fx : ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x)
    (ax : AwayAt t x) (bx : BoundedAt k t x) (ex : ordExp p x = b+1)
    (hx : ∀ i ∈ s, p^b • locAtPow W p (m+1) i.1 x = 0) (avoid : Finset P) :
    ∃ r ∉ s ∪ t ∪ avoid, b+1 ≤ ordExp p (κ (insert r s)) := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  let F := s ∪ t ∪ avoid
  have hfin : (B ∪ (↑(F.image (fun u => u.1.v)) : Set _)).Finite :=
    hB.union (Finset.finite_toSet _)
  obtain ⟨r,hr,hrz,hrx⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn (κ s) x (δ₁ := -1) (δ₂ := 1)
    (by simp) (by simp) (by rw [neg_one_smul]; exact even_sign pts h2 hρ hg hs)
    (by rw [one_smul]; exact fx g hg) _ hfin
  let q : P := ⟨r,fun h => hr (Or.inl h)⟩
  have hq : q ∉ F := fun h => hr (Or.inr (Finset.mem_image.mpr ⟨q,h,rfl⟩))
  have hst : q ∉ s ∪ t := fun a => hq (Finset.mem_union_left _ a)
  have hs' : q ∉ s := fun a => hst (Finset.mem_union_left _ a)
  refine ⟨q,hq,?_⟩
  by_contra! hy
  have hy' := max_support pts h2 hρ hm q hs'
  rw [he] at hy'
  have hxq : ordExp p (locAtPow W p (m+1) q.1 x) = b+1 := hrx.trans ex
  obtain ⟨i,hi,-,hne,-⟩ := exchange_at_prime hK h2 hρ hg (local_order_le q.1 hxq) hst
    (good _ q.2) ex.le (Nat.le_of_lt_succ hy) (fx g hg) (child_fixed pts h2 hρ hg hs hs')
    ax (ring_away pts h2 hρ hv _) bx hy' hxq ((grow_singular pts h2 hρ hs').2 k (hrz.trans he))
  exact hne (hx i hi)

end TauTrack.Corners.InertTwists
