/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MaxWalk

/-!
# From a nested walk to the lower Selmer divisibility argument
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


/-- Read the walk as a finite Selmer certificate up to the first full
order. The recursive proof follows MaxChain.chain_from_max. -/
theorem walk_to_chain {u avoid : Finset P} (hu : ordExp p (κ u) = m+1)
    (f : ℕ → Finset P) (walk : ∀ n, (f n).card = 2*n ∧
      EvenMaximum pts h2 hρ avoid (f n) ∧ MaxPair pts h2 hρ (f n) (f (n+1)))
    (n : ℕ) {k : ℕ} (he : ordExp p (κ (f n)) = k+1) :
    PairChain pts h2 hρ (f n) k := by
  obtain ⟨hc,⟨-,hs,hm,-⟩,ℓ,r,⟨hl,hmax⟩,hr,hn,hrz,hrx⟩ := walk n
  by_cases hf : m+1 ≤ ordExp p (κ (f n))
  · exact .finish _ he.le ((full_at pts h2 hρ).mp
      (le_antisymm (ordExp_le_zmod (N := m+1) _) hf))
  have hlt : (f n).card < u.card := by
    by_contra! h
    exact hf (hu.symm.le.trans (hm u h))
  have hr' : r ∉ f n := fun h => hr (Finset.mem_insert_of_mem h)
  have hcard : (insert r (insert ℓ (f n))).card = (f n).card+2 := by
    rw [Finset.card_insert_of_notMem hr, Finset.card_insert_of_notMem hl]
  have heg := hrx.symm.le.trans (grow_singular pts h2 hρ hr).1
  have hge := he.symm.le.trans (hmax (f n) (by omega))
  let b := ordExp p (κ (insert ℓ (f n))) - 1
  have hb : ordExp p (κ (insert ℓ (f n))) = b+1 := by unfold b; omega
  have he' := (le_antisymm (hmax _ hcard.le) heg).trans hb
  have hx := max_support pts h2 hρ hm ℓ hl
  have hy := max_support pts h2 hρ hm r hr'
  rw [he] at hx hy
  refine .step hl hr (by omega : k ≤ b) (hrz.trans he) (hrx.trans hb) hb.le
    ((hmax _ ?_).trans hb.le) hx hy ?_
  · rw [Finset.card_insert_of_notMem hr']
    omega
  · rw [← hn] at he' ⊢
    exact walk_to_chain hu f walk (n+1) he'
termination_by u.card - 2*n
decreasing_by omega

theorem chain_from_exchanges (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u avoid : Finset P} (hu : ordExp p (κ u) = m+1)
    (rule : ExchangeCriterion pts h2 hρ avoid u.card)
    (he : ordExp p (κ ∅) = 1) : PairChain (m := m) pts h2 hρ ∅ 0 := by
  obtain ⟨f,hf,hw⟩ := max_walk pts h2 hρ hB hv hu rule (by omega)
  rw [← hf] at he ⊢
  exact walk_to_chain pts h2 hρ hu f hw 0 he

/-- The upper endpoint is attained on both steps of a maximizing pair. -/
theorem pair_peaks (hB : B.Finite) {s v : Finset P} (step : MaxPair pts h2 hρ s v) :
    peak (m := m) pts h2 hρ (s.card+1) = ordExp p (κ v) ∧
    peak (m := m) pts h2 hρ (s.card+2) = ordExp p (κ v) := by
  obtain ⟨ℓ,r,hl,hr,rfl,-,hrx⟩ := step
  have hc : (insert r (insert ℓ s)).card = s.card+2 := by
    rw [Finset.card_insert_of_notMem hr, Finset.card_insert_of_notMem hl.1]
  have heg := hrx.symm.le.trans (grow_singular pts h2 hρ hr).1
  have hm : MaxThrough pts h2 hρ (insert r (insert ℓ s)) :=
    fun t ht => (hl.2 t (ht.trans hc.le)).trans heg
  rw [peak_plateau pts h2 hρ hB (exterior_of_reaches pts h2 hρ hB hl),
    ← hc, peak_eq pts h2 hρ hm]
  exact ⟨rfl,rfl⟩

end TauTrack.Corners.InertTwists
