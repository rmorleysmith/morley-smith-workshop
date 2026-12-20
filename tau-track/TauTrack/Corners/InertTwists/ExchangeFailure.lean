/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SwapPath

/-!
# A missed odd target forces a family of reversible exchanges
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


theorem CanSwap.card_eq {u s : Finset P} (e : CanSwap pts h2 hρ u s) : s.card = u.card :=
  e.2.2.2.1

/-- The witness given by reciprocity is a two-way exchange. -/
theorem swap_both {s t : Finset P} {r i : P}
    (hs : Even s.card) (hm : MaxThrough pts h2 hρ s) (he : 0 < ordExp p (κ s))
    (hr : r ∉ s) (hz : ordExp p (locAtPow W p (m+1) r.1 (κ s)) = ordExp p (κ s))
    (h : ExchangeAt pts h2 hρ s t r i) :
    CanSwap pts h2 hρ s ((insert r s).erase i) ∧
    CanSwap pts h2 hρ ((insert r s).erase i) s := by
  obtain ⟨hi,-,-,ho,heq,hm'⟩ := h
  have hir : i ≠ r := fun h => hr (h ▸ hi)
  have hc : ((insert r s).erase i).card = s.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hi),
      Finset.card_insert_of_notMem hr, Nat.add_sub_cancel]
  refine ⟨⟨hs,hm,he,hc,hm',r,Finset.mem_erase.mpr
    ⟨hir.symm,Finset.mem_insert_self _ _⟩,hr,Finset.erase_subset _ _,hz⟩,
    hc.symm ▸ hs, hm', heq.symm ▸ he, hc.symm,hm,i,hi,Finset.notMem_erase _ _,?_,ho.trans heq.symm⟩
  rw [Finset.insert_erase (Finset.mem_insert_of_mem hi)]
  exact Finset.subset_insert _ _

/-- Failure to attain the order of an odd target repeats outside every
finite list. The new even support has the same best extension order. -/
theorem repeat_failure (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s t : Finset P} (hs : Even s.card) (hc : t.card = s.card+1)
    (hm : MaxThrough pts h2 hρ s) (he : 0 < ordExp p (κ s))
    (fail : ¬ Attains pts h2 hρ s (ordExp p (κ t))) (avoid : Finset P) :
    ∃ u : Finset P, (∃ r ∈ u, r ∉ avoid) ∧ CanSwap pts h2 hρ s u ∧ CanSwap pts h2 hρ u s ∧
      (∀ d, Attains pts h2 hρ u d ↔ Attains pts h2 hρ s d) ∧
      ¬ Attains pts h2 hρ u (ordExp p (κ t)) := by
  have ht : Odd t.card := hc.symm ▸ hs.add_odd (by decide : Odd 1)
  obtain ⟨r,hr,ha,hz,hx⟩ := exchange_prime pts h2 hρ hB hs ht avoid
  have hr' : r ∉ s := fun h => hr (Finset.mem_union_left _ h)
  have hlt := lt_of_not_ge (fun h => fail ⟨r,hr',h⟩)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ t) ≠ 0)
  obtain ⟨i,hi⟩ := force_exchange pts h2 hρ hv hs ht hc hm hk hb hr (hz.trans hk)
    (hx.trans hb) (by omega)
  obtain ⟨e,f⟩ := swap_both pts h2 hρ hs hm he hr' hz hi
  have hn : r ≠ i := fun h => hr' (h.symm ▸ hi.1)
  exact ⟨_,⟨r,Finset.mem_erase.mpr ⟨hn,Finset.mem_insert_self _ _⟩,ha⟩,e,f,
    fun _ => ⟨CanSwap.transfer pts h2 hρ hB hv f,CanSwap.transfer pts h2 hρ hB hv e⟩,
    fun h => fail (CanSwap.transfer pts h2 hρ hB hv f h)⟩

end TauTrack.Corners.InertTwists
