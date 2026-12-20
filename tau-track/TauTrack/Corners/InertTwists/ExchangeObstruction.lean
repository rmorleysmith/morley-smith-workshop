/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LevelPeaks

/-!
# The negative eigenspace obstruction to propagation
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


private theorem neg_multiple {G : Type*} [AddCommGroup G] (x : G) (d : ℕ) :
    d • (-x) = -(d • x) := by
  rw [← add_eq_zero_iff_eq_neg, ← smul_add, neg_add_cancel, smul_zero]

omit [IsTotallyComplex K] [IsGalois ℚ K] [W.IsElliptic] in
private theorem restrict_away (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v)
    {s w : Finset P} {x : UpperH K W p m} (ax : AwayAt w x)
    (h : ∀ i ∈ w, i ∉ s → locAtPow W p (m+1) i.1 x = 0) :
    AwayAt s x := by
  intro v hv
  by_cases hh : v ∈ Sum.inl '' (↑(w.image (fun t => t.1.w)) : Set _)
  · obtain ⟨a,ha,rfl⟩ := hh
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have his : i ∉ s := fun h' => hv ⟨_,Finset.mem_image.mpr ⟨i,h',rfl⟩,rfl⟩
    have hz := h i hi his
    apply (condition_iff_unramified i.1 (hgood _ i.2) x).mpr
    rw [hz]
    exact Submodule.zero_mem _
  exact ax v hh

/-- If no extension reaches the next even peak, every closest maximum
produces a nonzero class of order p, Selmer away from the current
support and zero at all its new primes. It has negative sign. -/
theorem missed_peak (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s w : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : 0 < ordExp p (κ s)) (hw : ClosestMax pts h2 hρ s w)
    (fail : ¬ ∃ r, Reaches pts h2 hρ s r) :
    let z := p^(ordExp p (κ w) - 1) • κ w
    z ≠ 0 ∧ p • z = 0 ∧ AwayAt s z ∧
    (∀ i ∈ w, i ∉ s → locAtPow W p (m+1) i.1 z = 0) ∧
    ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g z = -z := by
  intro z
  have hpos := he.trans_le (hw.2.1 s (by rw [hw.1]; omega))
  have hkill := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ w)
  have ha : AwayAt w z := (ring_away pts h2 hρ hv w).mono (Finset.Subset.refl _) _
  have hz (i : P) (hi : i ∈ w) (his : i ∉ s) : locAtPow W p (m+1) i.1 z = 0 := by
    have hlt : ordExp p (locAtPow W p (m+1) i.1 (κ w)) < ordExp p (κ w) := by
      by_contra! h
      have hfull : ExteriorFull pts h2 hρ s :=
        ⟨w,hw,i,hi,his,le_antisymm (local_le_global i _) h⟩
      obtain ⟨r,-,hr⟩ := reaches_of_exterior pts h2 hρ hB hv hs hm he hfull ∅
      exact fail ⟨r,hr⟩
    unfold z
    rw [map_nsmul, pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    omega
  refine ⟨pow_pred_ordExp_nsmul_ne_zero hkill hpos,?_,restrict_away good ha hz,hz,?_⟩
  · unfold z
    rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hpos, pow_ordExp_nsmul_eq_zero hkill]
  · intro g hg
    have ew : Even w.card := hw.1.symm ▸ hs.add (by decide : Even 2)
    unfold z
    rw [map_nsmul, even_sign pts h2 hρ hg ew]
    exact neg_multiple (κ w) _

/-- At a genuine rise onto an even level, the entire excess survives
inside the negative Selmer group over K and dies at every support prime. -/
theorem even_excess
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w : Finset P} (hw : MaxThrough pts h2 hρ w) (ew : Even w.card)
    (hc : w.card = k+1) (hk : peak (m := m) pts h2 hρ k = b+1) :
    let z := p^(b+1) • κ w
    z ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1)) ∧
    ordExp p z = peak (m := m) pts h2 hρ (k+1) - peak (m := m) pts h2 hρ k ∧
    (∀ i ∈ w, locAtPow W p (m+1) i.1 z = 0) ∧
    ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g z = -z := by
  intro z
  have hx : BoundedAt b w (κ w) := by
    intro i hi
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _), (edge_order pts h2 hρ hi).1, ← hk]
    exact (local_le_global i _).trans (le_peak pts h2 hρ (by
      rw [Finset.card_erase_of_mem hi,hc,Nat.add_sub_cancel]))
  refine ⟨branch_selmer good (ring_away pts h2 hρ hv w) hx,?_,?_,?_⟩
  · unfold z
    rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),
      ← hc,peak_eq pts h2 hρ hw,hk]
  · exact fun i hi => (map_nsmul _ _ _).trans (hx i hi)
  · intro g hg
    unfold z
    rw [map_nsmul,even_sign pts h2 hρ hg ew]
    exact neg_multiple (κ w) _

end TauTrack.Corners.InertTwists
