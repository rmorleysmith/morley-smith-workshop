/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictRise

/-!
# Which primes can occur in a minimal rise?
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

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


/-- Minimize inside the given witness, without a global peak assumption. -/
theorem minimal_rise {u : Finset P} (hu : 1 < ordExp p (κ u)) :
    ∃ w ⊆ u, ∃ b : ℕ, ordExp p (κ w) = b+1 ∧ 0 < b ∧
      ∀ t ⊂ w, ordExp p (κ t) ≤ 1 := by
  let F := u.powerset.filter (fun t => 1 < ordExp p (κ t))
  have hF : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hu⟩
  obtain ⟨w,hw,hmin⟩ := F.exists_min_image Finset.card ⟨u,hF⟩
  obtain ⟨hsub,hgt⟩ := Finset.mem_filter.mp hw
  have sw := Finset.mem_powerset.mp hsub
  obtain ⟨b,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ w) ≠ 0)
  refine ⟨w,sw,b,eq,by omega,?_⟩
  intro t ht
  by_contra! hn
  exact (Finset.card_lt_card ht).not_ge (hmin t (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.trans ht.1 sw),hn⟩))

open private neg_multiple from TauTrack.Corners.InertTwists.ExchangeObstruction

/-- The last nonzero multiple of a minimal rise and the bottom
class detect exactly the same primes. Compare support_rise. -/
theorem rise_line (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1))
    {w : Finset P} (hw : ordExp p (κ w) = b+1) (hb : 0 < b)
    (low : ∀ t ⊂ w, ordExp p (κ t) ≤ 1) :
    Even w.card ∧ (∀ i ∈ w, L i.1 (κ ∅) = 0) ∧
      ∀ r : P, L r.1 (κ ∅) ≠ 0 ↔ ordExp p (L r.1 (κ w)) = b+1 := by
  obtain ⟨ew,hz⟩ := support_rise pts h2 hρ hB hv he flat small hw hb low
  obtain ⟨hs,-⟩ := silent_subsets pts h2 hρ hB hv he flat small hz low w (Finset.Subset.refl _)
  have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ w)
  have hn := (pow_nsmul_eq_zero_iff_ordExp_le hk b).not.mpr (by omega)
  have hr : p^b • κ w ∈ negSlice σ W p m 1 := by
    refine ⟨AddSubgroup.nsmul_mem _ hs _,?_,fun g hg => ?_⟩
    · rw [← mul_smul,← pow_add,Nat.add_comm 1 b]
      exact (pow_nsmul_eq_zero_iff_ordExp_le hk _).mpr hw.le
    rw [map_nsmul,even_sign pts h2 hρ hg ew,neg_multiple]
  obtain ⟨ha,na⟩ := bottom_residual pts h2 hρ he
  obtain ⟨c,hc⟩ := negative_span small hr hn ha
  obtain ⟨d,hd'⟩ := negative_span small ha na hr
  refine ⟨ew,hz,fun r => ?_⟩
  have ht := pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) (L r.1 (κ w))) b
  have hi := (local_le_global r _).trans hw.le
  constructor
  · intro h
    by_contra hne
    apply h
    rw [hc,map_zsmul,map_nsmul,ht.mpr (by omega),smul_zero]
  intro e h
  have hy := congrArg (L r.1) hd'
  rw [map_nsmul,map_zsmul,h,smul_zero] at hy
  have := ht.mp hy
  omega

/-- A detecting prime cannot be essential to a rise. -/
theorem replace_low (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1))
    {w : Finset P} (low : ∀ t ⊂ w, ordExp p (κ t) ≤ 1)
    {r : P} (hr : L r.1 (κ ∅) ≠ 0) {i : P} (hi : i ∈ w) :
    ordExp p (κ (insert r (w.erase i))) ≤ 1 := by
  by_contra! h
  obtain ⟨t,ht,j,et,hj,lt⟩ := minimal_rise pts h2 hρ h
  have hz := (support_rise pts h2 hρ hB hv he flat small et hj lt).2
  have sub : t ⊆ w.erase i := by
    intro a ha
    rcases Finset.mem_insert.mp (ht ha) with rfl | hmem
    · exact (hr (hz _ ha)).elim
    exact hmem
  have := low _ (Finset.ssubset_of_subset_of_ssubset sub (Finset.erase_ssubset hi))
  omega

end TauTrack.Corners.InertTwists
