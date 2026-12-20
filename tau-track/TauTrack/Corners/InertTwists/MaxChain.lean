/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ChainData

/-!
# From maximal derivatives to a finite chain

Only the first new prime is prescribed. The second is supplied by
Chebotarev. An order maximum at an even index propagates to the next
even index by the finite–singular inequality.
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

def MaxThrough (s : Finset P) : Prop :=
  ∀ t : Finset P, t.card ≤ s.card → ordExp p (κ t) ≤ ordExp p (κ s)

/-- The next odd extension attains the maximum through the next two sizes.
The bound on the local orders applies to children of the even maximum. -/
def ExtensionRule (n : ℕ) : Prop :=
  ∀ s : Finset P, s.card < n → Even s.card → MaxThrough pts h2 hρ s →
    ordExp p (κ s) < m+1 →
    (∃ ℓ : P, ℓ ∉ s ∧ ∀ t : Finset P, t.card ≤ s.card+2 →
      ordExp p (κ t) ≤ ordExp p (κ (insert ℓ s))) ∧
    ∀ r : P, r ∉ s → ∀ t ∈ insert r s,
      p^(ordExp p (κ s)) • locAtPow W p (m+1) t.1 (κ (insert r s)) = 0

set_option maxHeartbeats 800000 in
theorem chain_from_max (hB : B.Finite) {u : Finset P}
    (last : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint u)
    (rule : ExtensionRule pts h2 hρ (m := m) u.card)
    {s : Finset P} {k : ℕ} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : ordExp p (κ s) = k+1) : PairChain pts h2 hρ s k := by
  by_cases hf : m+1 ≤ ordExp p (κ s)
  · exact .finish s he.le ((full_at pts h2 hρ).mp
      (le_antisymm (ordExp_le_zmod (N := m+1) _) hf))
  have hlt : s.card < u.card := by
    by_contra! h
    exact hf (((full_at pts h2 hρ).mpr last).symm.le.trans (hm u h))
  obtain ⟨⟨ℓ,hl,hmax⟩,hlocal⟩ := rule s hlt hs hm (lt_of_not_ge hf)
  obtain ⟨r,hr,hrz,hrx⟩ := new_prime pts h2 hρ hB hs hl
  have hr' : r ∉ s := fun h => hr (Finset.mem_insert_of_mem h)
  have hcard : (insert r (insert ℓ s)).card = s.card+2 := by
    rw [Finset.card_insert_of_notMem hr, Finset.card_insert_of_notMem hl]
  have heg := hrx.symm.le.trans (grow_singular pts h2 hρ hr).1
  have hm' : MaxThrough pts h2 hρ (insert r (insert ℓ s)) :=
    fun t ht => (hmax t (ht.trans hcard.le)).trans heg
  have hge := he.symm.le.trans (hmax s (by omega))
  let b := ordExp p (κ (insert ℓ s)) - 1
  have hb : ordExp p (κ (insert ℓ s)) = b+1 := by unfold b; omega
  have he' := (le_antisymm (hmax _ hcard.le) heg).trans hb
  have hx := hlocal ℓ hl
  have hy := hlocal r hr'
  rw [he] at hx hy
  refine .step hl hr (by omega : k ≤ b) (hrz.trans he) (hrx.trans hb) hb.le
    ((hmax _ ?_).trans hb.le) hx hy ?_
  · rw [Finset.card_insert_of_notMem hr']
    omega
  · exact chain_from_max hB last rule (next_even hs hl hr) hm' he'
termination_by u.card - s.card
decreasing_by omega

theorem chain_from_bottom (hB : B.Finite) {u : Finset P}
    (last : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint u)
    (rule : ExtensionRule pts h2 hρ (m := m) u.card)
    (he : ordExp p (κ ∅) = 1) : PairChain (m := m) pts h2 hρ ∅ 0 := by
  apply chain_from_max pts h2 hρ hB last rule (by simp) _ he
  intro t ht
  have e : t = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
  subst t
  exact le_rfl

end TauTrack.Corners.InertTwists
