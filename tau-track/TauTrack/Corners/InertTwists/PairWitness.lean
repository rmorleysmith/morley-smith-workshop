/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NegativeCases

/-!
# A finite certificate for failure of the negative bound
-/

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

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)

/-- A two-prime certificate. Only the two parents of the given pair
occur in the comparison. -/
def PairWitness (i r : P) : Prop :=
  r ≠ i ∧ L i.1 (κ ∅) ≠ 0 ∧
  max (ordExp p (κ {i})) (ordExp p (κ {r})) < ordExp p (κ (insert r {i}))

theorem large_of_pair
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) {i r : P} (h : PairWitness pts h2 hρ i r) :
    p^2 ∣ Nat.card (negSlice σ W p m 1) := by
  obtain ⟨hr,hi,gt⟩ := h
  have hri : r ∉ ({i} : Finset P) := by simpa using hr
  let a := max (ordExp p (κ {i})) (ordExp p (κ {r}))
  have pos : 0 < a := by
    have hn := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p)
      (N := m+1) (L i.1 (κ ∅)))).not.mpr hi
    exact (Nat.pos_of_ne_zero hn).trans_le
      ((grow_singular pts h2 hρ (Finset.notMem_empty i)).1.trans (le_max_left _ _))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  change a = k+1 at hk
  have bd : BoundedAt k (insert r {i}) (κ (insert r {i})) := by
    intro j hj
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order pts h2 hρ hj).1,← hk]
    apply (local_le_global j _).trans
    rcases Finset.mem_insert.mp hj with hj | hj
    · rw [hj,Finset.erase_insert hri]
      exact le_max_left _ _
    rw [Finset.mem_singleton.mp hj,Finset.erase_insert_of_ne hr,
      Finset.erase_singleton]
    exact le_max_right _ _
  have fs : AtSign ({i} : Finset P) 1 := .inr ⟨by simp,rfl⟩
  have hs : StrictAt σ {i} (-1) (p^(k+1) • κ (insert r {i})) := by
    refine ⟨branch_selmer good (ring_away pts h2 hρ hv _) bd,fun _ hg => ?_,fun j hj => ?_⟩
    · rw [map_nsmul,signed_derivative pts h2 hρ hg (fs.insert hri),smul_comm]
    rw [map_nsmul,bd _ (Finset.mem_insert_of_mem hj)]
  by_contra small
  have hx := (negative_strict_iff pts h2 hρ he hi).mp small _ hs
  exact gt.not_ge ((ordExp_le_of_pow_nsmul hx).trans hk.ge)

theorem large_iff_pair (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (avoid : Finset P) :
    p^2 ∣ Nat.card (negSlice σ W p m 1) ↔
      ∃ i r : P, r ∉ avoid ∧ PairWitness pts h2 hρ i r := by
  constructor
  · intro big
    obtain ⟨s,hs,ms⟩ := exists_level_max (m := m) pts h2 hρ hB 1
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    have h := mt (small_iff_pair_bound pts h2 hρ hB hv he ms avoid).mpr (not_not.mpr big)
    push Not at h
    obtain ⟨r,hr,gt⟩ := h
    have hri : r ≠ i := fun e => hr (Finset.mem_insert.mpr (.inl e))
    have ha : r ∉ avoid := fun h => hr (Finset.mem_insert_of_mem h)
    exact ⟨i,r,ha,hri,maximal_detects pts h2 hρ hB hv he ms,
      max_lt gt ((ms {r} (by simp)).trans_lt gt)⟩
  rintro ⟨i,r,-,h⟩
  exact large_of_pair pts h2 hρ hv he h

end TauTrack.Corners.InertTwists
