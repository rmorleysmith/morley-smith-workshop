/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LevelMaximum

/-!
# A full exterior localization is equivalent to reaching the next even maximum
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


/-- The global comparison required at one step of MaxExtension. -/
def Reaches (s : Finset P) (r : P) : Prop :=
  r ∉ s ∧ ∀ v : Finset P, v.card ≤ s.card+2 → ordExp p (κ v) ≤ ordExp p (κ (insert r s))

/-- One support localization at a maximum of greatest overlap. -/
def ExteriorFull (s : Finset P) : Prop :=
  ∃ w : Finset P, ClosestMax pts h2 hρ s w ∧ ∃ j ∈ w, j ∉ s ∧
    ordExp p (locAtPow W p (m+1) j.1 (κ w)) = ordExp p (κ w)

theorem exterior_of_reaches (hB : B.Finite) {s : Finset P} {r : P}
    (h : Reaches pts h2 hρ s r) : ExteriorFull pts h2 hρ s := by
  obtain ⟨j,hj,he⟩ := detect_fresh pts h2 hρ hB (insert r s) ∅
  have hj' : j ∉ insert r s := fun a => hj (Finset.mem_union_left _ a)
  have hc : (insert j (insert r s)).card = s.card+2 := by
    rw [Finset.card_insert_of_notMem hj', Finset.card_insert_of_notMem h.1]
  have hl := he.symm.le.trans (grow_singular pts h2 hρ hj').1
  have hm : MaxThrough pts h2 hρ (insert j (insert r s)) :=
    fun v hv => (h.2 v (hv.trans hc.le)).trans hl
  have hs : s ⊆ insert j (insert r s) :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  refine ⟨insert j (insert r s),⟨hc,hm,?_⟩,j,Finset.mem_insert_self _ _,
    fun a => hj' (Finset.mem_insert_of_mem a),?_⟩
  · intro v _ _
    rw [Finset.inter_eq_right.mpr hs]
    exact Finset.card_le_card Finset.inter_subset_right
  · rw [(edge_order pts h2 hρ (Finset.mem_insert_self j (insert r s))).1,
      Finset.erase_insert hj', he]
    exact le_antisymm hl (h.2 _ hc.le)

/-- The failed exchange would remove an exterior prime j and add a missing
prime i of s. The edge identity makes the replacement another maximum. -/
theorem no_exchange_closest {s w : Finset P} (hw : ClosestMax pts h2 hρ s w)
    {j : P} (hj : j ∈ w) (hjs : j ∉ s)
    (hord : ordExp p (κ w) ≤ ordExp p (κ (w.erase j)))
    {r i : P} (hi : ExchangeAt pts h2 hρ s (w.erase j) r i) : False := by
  obtain ⟨his,hit,he,-⟩ := hi
  have hc : (insert i (w.erase j)).card = w.card := by
    rw [Finset.card_insert_of_notMem hit, Finset.card_erase_of_mem hj]
    have := Finset.card_pos.mpr ⟨j,hj⟩
    omega
  have hle := hord.trans (he.symm.le.trans (grow_singular pts h2 hρ hit).1)
  have hm : MaxThrough pts h2 hρ (insert i (w.erase j)) :=
    fun v hv => (hw.2.1 v (hv.trans hc.le)).trans hle
  have ho := hw.2.2 _ hc hm
  rw [Finset.insert_inter_of_mem his, Finset.card_insert_of_notMem
    (fun h => hit (Finset.mem_inter.mp h).1), Finset.erase_inter,
    Finset.erase_eq_of_notMem (fun h => hjs (Finset.mem_inter.mp h).2)] at ho
  omega

/-- A single full exterior localization forces maximum extensions of s
outside every prescribed finite set. -/
theorem reaches_of_exterior (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : 0 < ordExp p (κ s)) (h : ExteriorFull pts h2 hρ s) (avoid : Finset P) :
    ∃ r ∉ avoid, Reaches pts h2 hρ s r := by
  obtain ⟨w,hw,j,hj,hjs,hjfull⟩ := h
  have hc : (w.erase j).card = s.card+1 := by rw [Finset.card_erase_of_mem hj, hw.1]; omega
  have hord : ordExp p (κ w) ≤ ordExp p (κ (w.erase j)) := by
    rw [← hjfull, (edge_order pts h2 hρ hj).1]
    exact local_le_global j _
  obtain ⟨r,hr,ha,hr' | ⟨i,hi⟩⟩ := global_exchange pts h2 hρ hB hv hs hc hm he avoid
  · exact ⟨r,ha,fun a => hr (Finset.mem_union_left _ a),
      fun v hv' => (hw.2.1 v (hv'.trans hw.1.symm.le)).trans (hord.trans hr')⟩
  · exact (no_exchange_closest pts h2 hρ hw hj hjs hord hi).elim

end TauTrack.Corners.InertTwists
