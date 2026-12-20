/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ExchangeSource

/-!
# The exact Selmer obstruction at the order-p layer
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


/-- Exact obstruction. Failure means that the order-p multiple at
*every* closest maximum is Selmer away from s. -/
theorem missed_iff_away (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : 0 < ordExp p (κ s)) :
    (¬ ∃ r, Reaches pts h2 hρ s r) ↔
      ∀ w : Finset P, ClosestMax pts h2 hρ s w →
        AwayAt s (p^(ordExp p (κ w) - 1) • κ w) := by
  constructor
  · exact fun h w hw => (missed_peak pts h2 hρ hB hv hs hm he hw h).2.2.1
  intro h hr
  obtain ⟨w,hw,i,hi,his,hfull⟩ := (exterior_iff pts h2 hρ hB hv hs hm he).mpr hr
  have ha := (h w hw).unramified (t := i) his (good _ i.2) le_rfl
  rw [map_nsmul, unramified_iff_zero pts h2 hρ hi, pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),hfull] at ha
  have hpw := he.trans_le (hw.2.1 s (by rw [hw.1]; omega))
  omega

/-- No jump onto the next size iff some maximum there has a full
support localization. The witnessing prime can avoid any finite list. -/
theorem plateau_iff (hB : B.Finite) (n : ℕ) (avoid : Finset P) :
    peak (m := m) pts h2 hρ n = peak (m := m) pts h2 hρ (n+1) ↔
    ∃ w : Finset P, w.card = n+1 ∧ MaxThrough pts h2 hρ w ∧
      ∃ i ∈ w, i ∉ avoid ∧ ordExp p (locAtPow W p (m+1) i.1 (κ w)) = ordExp p (κ w) := by
  constructor
  · intro h
    obtain ⟨w,hw,i,hi,ha,ho⟩ := (peak_local pts h2 hρ hB n avoid).1
    have hle := local_le_global i (κ w)
    have he := le_antisymm (le_peak pts h2 hρ hw.le) ((ho.trans h).symm.le.trans hle)
    exact ⟨w,hw,fun v hv' => (le_peak pts h2 hρ (hv'.trans hw.le)).trans he.symm.le,
      i,hi,ha,(ho.trans h).trans he.symm⟩
  · rintro ⟨w,hw,hm,i,hi,-,ho⟩
    apply le_antisymm (peak_mono pts h2 hρ hB (Nat.le_succ n))
    change peak (m := m) pts h2 hρ (n+1) ≤ _
    rw [← hw,peak_eq pts h2 hρ hm,← ho,(edge_order pts h2 hρ hi).1]
    exact (local_le_global i _).trans (le_peak pts h2 hρ (by
      rw [Finset.card_erase_of_mem hi,hw,Nat.add_sub_cancel]))

/-- If the finite Selmer certificate cannot be built even though a full
class exists and the bottom order is p, there is a missed even step.
The old support can be required to avoid any finite set. -/
theorem obstruction_of_no_chain (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u : Finset P} (hu : ordExp p (κ u) = m+1) (he : ordExp p (κ ∅) = 1)
    (hn : ¬ PairChain (m := m) pts h2 hρ ∅ 0) (avoid : Finset P) :
    ∃ s : Finset P, EvenMaximum pts h2 hρ avoid s ∧ s.card < u.card ∧
      ordExp p (κ s) < m+1 ∧
      ∀ w : Finset P, ClosestMax pts h2 hρ s w →
        AwayAt s (p^(ordExp p (κ w) - 1) • κ w) := by
  by_contra! h
  apply hn
  apply chain_from_exchanges pts h2 hρ hB hv hu (avoid := avoid) _ he
  intro s ha hc hs hm hp' hlt
  have hx := h s ⟨ha,hs,hm,hp'⟩ hc hlt
  have hr : ∃ r, Reaches pts h2 hρ s r := by
    by_contra hmiss
    obtain ⟨w,hw,hw'⟩ := hx
    exact hw' ((missed_iff_away pts h2 hρ hB hv hs hm hp').mp hmiss w hw)
  exact ⟨s,(exterior_iff pts h2 hρ hB hv hs hm hp').mpr hr, Relation.ReflTransGen.refl⟩

end TauTrack.Corners.InertTwists
