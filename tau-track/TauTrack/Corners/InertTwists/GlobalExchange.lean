/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ExchangePrime

/-!
# Exchange between arbitrary consecutive supports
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


/-- The alternative to attaining the target by adding r. A prime outside
the target can be exchanged for r without losing the even maximum.
The same prime detects the target at its full order. -/
def ExchangeAt (s t : Finset P) (r i : P) : Prop :=
  i ∈ s ∧ i ∉ t ∧
  ordExp p (locAtPow W p (m+1) i.1 (κ t)) = ordExp p (κ t) ∧
  ordExp p (locAtPow W p (m+1) i.1 (κ ((insert r s).erase i))) = ordExp p (κ s) ∧
  ordExp p (κ ((insert r s).erase i)) = ordExp p (κ s) ∧
  MaxThrough pts h2 hρ ((insert r s).erase i)

theorem force_exchange
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s t : Finset P} (hs : Even s.card) (ht : Odd t.card) (hc : t.card = s.card+1)
    (hm : MaxThrough pts h2 hρ s) (he : ordExp p (κ s) = k+1)
    (ho : ordExp p (κ t) = b+1)
    {r : P} (hr : r ∉ s ∪ t)
    (hz : ordExp p (locAtPow W p (m+1) r.1 (κ s)) = k+1)
    (hx : ordExp p (locAtPow W p (m+1) r.1 (κ t)) = b+1)
    (hy : ordExp p (κ (insert r s)) ≤ b) :
    ∃ i, ExchangeAt pts h2 hρ s t r i := by
  have hr' : r ∉ s := fun h => hr (Finset.mem_union_left _ h)
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hy' := max_support pts h2 hρ hm r hr'
  rw [he] at hy'
  obtain ⟨i,hi,hit,hi1,hi2⟩ := exchange_at_prime hK h2 hρ hg (local_order_le r.1 hx) hr
    (good _ r.2) ho.le hy (odd_fixed pts h2 hρ hg ht) (child_fixed pts h2 hρ hg hs hr')
    (ring_away pts h2 hρ hv t) (ring_away pts h2 hρ hv _)
    (bounded_through pts h2 hρ hm he hc.le) hy' hx ((grow_singular pts h2 hρ hr').2 k hz)
  have hi' : i ∈ insert r s := Finset.mem_insert_of_mem hi
  have heq : ((insert r s).erase i).card = s.card := by
    rw [Finset.card_erase_of_mem hi', Finset.card_insert_of_notMem hr', Nat.add_sub_cancel]
  have h1 := full_local_of_ne (i := i) hi1
  have h2' := full_local_of_ne (i := i) hi2
  rw [(edge_order pts h2 hρ hi').1, ← he] at h2'
  have he' := le_antisymm (hm _ heq.le) (h2'.trans (local_le_global i _))
  refine ⟨i,hi,hit,le_antisymm (local_le_global i _) (ho.le.trans h1),
    le_antisymm ((local_le_global i _).trans he'.le) h2',he',?_⟩
  exact fun u hu => (hm u (hu.trans heq.le)).trans he'.symm.le

/-- Either match any odd target on the next level or exchange at the same
even level. The auxiliary prime can avoid any prescribed finite set. -/
theorem global_exchange (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s t : Finset P} (hs : Even s.card) (hc : t.card = s.card+1)
    (hm : MaxThrough pts h2 hρ s) (he : 0 < ordExp p (κ s)) (avoid : Finset P) :
    ∃ r : P, r ∉ s ∪ t ∧ r ∉ avoid ∧
      (ordExp p (κ t) ≤ ordExp p (κ (insert r s)) ∨ ∃ i, ExchangeAt pts h2 hρ s t r i) := by
  have ht : Odd t.card := hc.symm ▸ hs.add_odd (by decide : Odd 1)
  obtain ⟨r,hr,ha,hz,hx⟩ := exchange_prime pts h2 hρ hB hs ht avoid
  refine ⟨r,hr,ha,?_⟩
  by_cases h : ordExp p (κ t) ≤ ordExp p (κ (insert r s))
  · exact Or.inl h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ t) ≠ 0)
  exact Or.inr (force_exchange pts h2 hρ hv hs ht hc hm hk hb hr (hz.trans hk)
    (hx.trans hb) (by omega))

end TauTrack.Corners.InertTwists
