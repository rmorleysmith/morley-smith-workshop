/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ClosestExchange

/-!
# Propagation along detected exchanges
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


/-- Directed exchange from u to s. The incoming prime i sees all of κ(u).
The reverse direction is a separate test. -/
def CanSwap (u s : Finset P) : Prop :=
  Even u.card ∧ MaxThrough pts h2 hρ u ∧ 0 < ordExp p (κ u) ∧
  s.card = u.card ∧ MaxThrough pts h2 hρ s ∧
  ∃ i ∈ s, i ∉ u ∧ s ⊆ insert i u ∧
    ordExp p (locAtPow W p (m+1) i.1 (κ u)) = ordExp p (κ u)

/-- A lower bound for the best immediate extension, at any threshold. -/
def Attains (s : Finset P) (d : ℕ) : Prop :=
  ∃ r ∉ s, d ≤ ordExp p (κ (insert r s))

theorem compare_children
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : 0 < ordExp p (κ s)) {r : P} (hr : r ∉ s)
    (hz : ordExp p (locAtPow W p (m+1) r.1 (κ s)) = ordExp p (κ s))
    {t : Finset P} (ht : s ⊆ t) (hc : t.card = s.card+1) (hrt : r ∉ t)
    (hx : ordExp p (locAtPow W p (m+1) r.1 (κ t)) = ordExp p (κ t)) :
    ordExp p (κ t) ≤ ordExp p (κ (insert r s)) := by
  by_contra! h
  have hodd : Odd t.card := hc.symm ▸ hs.add_odd (by decide : Odd 1)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ t) ≠ 0)
  obtain ⟨i,hi,hit,-⟩ := force_exchange pts h2 hρ hv hs hodd hc hm hk hb
    (by simp [hr,hrt] : r ∉ s ∪ t) (hz.trans hk) (hx.trans hb) (by omega)
  exact hit (ht hi)

/-- A bound attained at u transfers across one detected swap. -/
theorem CanSwap.transfer (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u s : Finset P} (e : CanSwap pts h2 hρ u s) {d : ℕ} (h : Attains pts h2 hρ u d) :
    Attains pts h2 hρ s d := by
  obtain ⟨hu,mu,pu,hc,ms,i,hi,hiu,hsub,hei⟩ := e
  obtain ⟨ℓ,hl,hd⟩ := h
  let t := insert ℓ u
  have ht : t.card = s.card+1 := by rw [hc]; exact Finset.card_insert_of_notMem hl
  have ho := (mu s hc.le).antisymm (ms u hc.symm.le)
  have hs : Even s.card := hc.symm ▸ hu
  obtain ⟨r,hr,-,hr' | ⟨j,hjs,hjt,hje,-⟩⟩ :=
    global_exchange pts h2 hρ hB hv hs ht ms (ho.symm ▸ pu) ∅
  · exact ⟨r,fun a => hr (Finset.mem_union_left _ a), hd.trans hr'⟩
  have hji : j = i := (Finset.mem_insert.mp (hsub hjs)).resolve_right
    (fun a => hjt (Finset.mem_insert_of_mem a))
  subst j
  have le := compare_children pts h2 hρ hv hu mu pu hiu hei
    (Finset.subset_insert ℓ u) (Finset.card_insert_of_notMem hl) hjt hje
  obtain ⟨j,hju,hjs⟩ : ∃ j ∈ u, j ∉ s := by
    by_contra! ha
    have he := Finset.eq_of_subset_of_card_le (show u ⊆ s from ha) hc.le
    exact hiu (he.symm ▸ hi)
  have heq : insert j s = insert i u := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (Finset.mem_insert_of_mem hju) hsub)
    (by rw [Finset.card_insert_of_notMem hiu, Finset.card_insert_of_notMem hjs,hc])
  exact ⟨j,hjs,by rw [heq]; exact hd.trans le⟩

/-- Hence the best extension cannot decrease along a path of detected swaps. -/
theorem path_transfer (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u s : Finset P} (path : Relation.ReflTransGen (CanSwap pts h2 hρ) u s)
    {d : ℕ} (h : Attains pts h2 hρ u d) : Attains pts h2 hρ s d := by
  induction path with
  | refl => exact h
  | tail _ e ih => exact CanSwap.transfer pts h2 hρ hB hv e ih

end TauTrack.Corners.InertTwists
