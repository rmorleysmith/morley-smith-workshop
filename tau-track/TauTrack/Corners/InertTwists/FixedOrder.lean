/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NegativeLine

/-!
# Fixed Selmer classes force a larger singleton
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

local notation "L" => locAtPow W p (m+1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

/-- Detect the bottom and a fixed class at once. -/
theorem detect_fixed_bottom (hB : B.Finite) {x : UpperH K W p m}
    (fx : ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x) :
    ∃ q : P, ordExp p (L q.1 (κ ∅)) = ordExp p (κ ∅) ∧ ordExp p (L q.1 x) = ordExp p x := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  obtain ⟨r,hr,hrz,hrx⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn (κ ∅) x (δ₁ := -1) (δ₂ := 1)
    (by simp) (by simp) (by rw [neg_one_smul]; exact even_sign pts h2 hρ hg (by simp))
    (by rw [one_smul]; exact fx g hg) _ hB
  exact ⟨⟨r,hr⟩, hrz,hrx⟩

/-- A fixed Selmer class of positive order exponent forces a singleton
of strictly larger exponent. At the fresh prime this is the one-term
reciprocity calculation, lowered to the order of the Selmer class. -/
theorem singleton_above_fixed (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) {x : UpperH K W p m}
    (fx : ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x) (ax : x ∈ S) (ex : ordExp p x = b+1) :
    ∃ r : P, b+1 < ordExp p (κ {r}) := by
  obtain ⟨r,hr,hx⟩ := detect_fixed_bottom pts h2 hρ hB fx
  have ha : AwayAt (∅ : Finset P) x := by
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at ax
    exact fun v _ => ax v
  have ht : BoundedAt 0 (∅ : Finset P) x := fun i hi => (Finset.notMem_empty i hi).elim
  have hn := (grow_singular pts h2 hρ (Finset.notMem_empty r)).2 0 (hr.trans he)
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  refine ⟨r,?_⟩
  by_contra! hy
  have f : galoisConj ℚ K σ W (p^(m+1)) g x = (1 : ℤ) • x := by rw [one_zsmul,fx g hg]
  have fy : galoisConj ℚ K σ W (p^(m+1)) g (κ {r}) = (1 : ℤ) • κ {r} := by
    rw [one_zsmul,singleton_fixed pts h2 hρ hg]
  obtain ⟨i,hi,-⟩ := rise_local hK h2 hρ hg (local_order_le r.1 (hx.trans ex))
    (Finset.notMem_empty r) (good _ r.2) (δ := 1) (by decide) ex.le hy f fy ha
    (ring_away pts h2 hρ hv {r}) ht (hx.trans ex) hn
  exact Finset.notMem_empty i hi

theorem fixed_zero_of_flat (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    {x : UpperH K W p m} (ax : x ∈ S)
    (fx : ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x) : x = 0 := by
  by_contra hn
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero
    ((ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x)).not.mpr hn)
  obtain ⟨i,hi⟩ := singleton_above_fixed pts h2 hρ hB hv he fx ax hb
  have := flat i
  omega

end TauTrack.Corners.InertTwists
