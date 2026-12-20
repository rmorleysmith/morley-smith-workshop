/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ExchangeObstruction

/-!
# Reaching the upper even peak along a directed path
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


theorem reaches_iff_peak (hB : B.Finite) {s : Finset P} :
    (∃ r, Reaches pts h2 hρ s r) ↔
      Attains pts h2 hρ s (peak (m := m) pts h2 hρ (s.card+2)) := by
  constructor
  · rintro ⟨r,hr,ha⟩
    obtain ⟨w,hw,hm⟩ := exists_level_max pts h2 hρ (m := m) hB (s.card+2)
    refine ⟨r,hr,?_⟩
    rw [← hw,peak_eq pts h2 hρ hm]
    exact ha _ hw.le
  · rintro ⟨r,hr,ha⟩
    exact ⟨r,hr,fun v hv => (le_peak pts h2 hρ hv).trans ha⟩

theorem exterior_iff (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : 0 < ordExp p (κ s)) :
    ExteriorFull pts h2 hρ s ↔ ∃ r, Reaches pts h2 hρ s r := by
  constructor
  · intro h
    obtain ⟨r,-,hr⟩ := reaches_of_exterior pts h2 hρ hB hv hs hm he h ∅
    exact ⟨r,hr⟩
  · rintro ⟨r,hr⟩
    exact exterior_of_reaches pts h2 hρ hB hr

theorem path_exterior (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u s : Finset P} (path : Relation.ReflTransGen (CanSwap pts h2 hρ) u s)
    (h : ExteriorFull pts h2 hρ u) : ExteriorFull pts h2 hρ s := by
  induction path with
  | refl => exact h
  | @tail a b _ e ih =>
    have ht := e
    obtain ⟨ha,ma,pa,hc,mb,-⟩ := ht
    have pb := pa.trans_le (mb a hc.symm.le)
    have eb : Even b.card := hc.symm ▸ ha
    rw [exterior_iff pts h2 hρ hB hv ha ma pa, reaches_iff_peak pts h2 hρ hB] at ih
    rw [exterior_iff pts h2 hρ hB hv eb mb pb, reaches_iff_peak pts h2 hρ hB, hc]
    exact CanSwap.transfer pts h2 hρ hB hv e ih

/-- One local test at a source of a directed path suffices for its whole
downstream set. A finite set of primes may be excluded from the recursion. -/
def ExchangeCriterion (avoid : Finset P) (n : ℕ) : Prop :=
  ∀ s : Finset P, Disjoint s avoid → s.card < n → Even s.card →
    MaxThrough pts h2 hρ s → 0 < ordExp p (κ s) → ordExp p (κ s) < m+1 →
    ∃ u : Finset P, ExteriorFull pts h2 hρ u ∧
      Relation.ReflTransGen (CanSwap pts h2 hρ) u s

/-- A full-order derivative can always be extended by one more prime.
Only the chosen edge and the new prime are asserted to have full order. -/
theorem full_extension (hB : B.Finite) {s : Finset P}
    (hf : ordExp p (κ s) = m+1) (avoid : Finset P) :
    ∃ r ∉ avoid, Reaches pts h2 hρ s r ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ (insert r s))) = m+1 := by
  obtain ⟨r,hr,ho⟩ := detect_fresh pts h2 hρ hB s avoid
  have hrs : r ∉ s := fun a => hr (Finset.mem_union_left _ a)
  have hl := (ho.trans hf).symm.le.trans (grow_singular pts h2 hρ hrs).1
  refine ⟨r,fun a => hr (Finset.mem_union_right _ a),
    ⟨hrs,fun v _ => (ordExp_le_zmod (p := p) (N := m+1) (κ v)).trans hl⟩,?_⟩
  rw [(edge_order pts h2 hρ (Finset.mem_insert_self r s)).1, Finset.erase_insert hrs, ho,hf]

end TauTrack.Corners.InertTwists
