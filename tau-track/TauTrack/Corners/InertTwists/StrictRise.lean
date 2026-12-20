/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SilentSource

/-!
# A strict Selmer class forces the full gain at a fresh prime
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
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

/-- Strict Selmer condition with prescribed conjugation sign. -/
def StrictAt (σ : K →ₐ[ℚ] SeparableClosure ℚ) (s : Finset P) (δ : ℤ)
    (x : UpperH K W p m) : Prop :=
  x ∈ S ∧ (∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
    galoisConj ℚ K σ W (p^(m+1)) g x = δ • x) ∧ ∀ i ∈ s, L i.1 x = 0

theorem strict_detect (hB : B.Finite) {s : Finset P} {δ : ℤ} (fs : AtSign s δ)
    {x : UpperH K W p m} (hx : StrictAt σ s (-δ) x) (avoid : Finset P) :
    ∃ q ∉ s ∪ avoid, ordExp p (L q.1 (κ s)) = ordExp p (κ s) ∧
      ordExp p (L q.1 x) = ordExp p x := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hfin : (B ∪ (↑((s ∪ avoid).image (fun u => u.1.v)) : Set _)).Finite :=
    hB.union (Finset.finite_toSet _)
  have hd : δ * δ = 1 := by rcases fs with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> decide
  have hd' : (δ : ZMod (p^(m+1))) * δ = 1 := by rw [← Int.cast_mul,hd,Int.cast_one]
  obtain ⟨r,hr,hrs,hrx⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn (κ s) x (δ₁ := δ) (δ₂ := ((-δ : ℤ) : ZMod (p^(m+1))))
    hd' (by rw [Int.cast_neg,neg_mul_neg,hd'])
    (by rw [Int.cast_smul_eq_zsmul]; exact signed_derivative pts h2 hρ hg fs)
    (by rw [Int.cast_smul_eq_zsmul]; exact hx.2.1 g hg) _ hfin
  let q : P := ⟨r,fun h => hr (Or.inl h)⟩
  have hq : q ∉ s ∪ avoid := fun h => hr (Or.inr (Finset.mem_image.mpr ⟨q,h,rfl⟩))
  exact ⟨q,hq,hrs,hrx⟩

/-- Detect both the parent and a strict class of the opposite sign.
Divide the child order by p^(a(s)-1) before applying reciprocity. -/
theorem strict_rise (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    {x : UpperH K W p m} (hx : StrictAt σ s (-δ) x) (ex : ordExp p x = b+1)
    (avoid : Finset P) :
    ∃ r ∉ s ∪ avoid, ordExp p (L r.1 (κ s)) = k+1 ∧
      ordExp p (L r.1 x) = b+1 ∧ k+1+(b+1) ≤ ordExp p (κ (insert r s)) := by
  obtain ⟨q,hq,hrs,hrx⟩ := strict_detect pts h2 hρ hB fs hx avoid
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hd : δ * δ = 1 := by rcases fs with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> decide
  have hqs : q ∉ s := fun h => hq (Finset.mem_union_left _ h)
  refine ⟨q,hq,hrs.trans es,hrx.trans ex,?_⟩
  by_contra! h
  let y := p^k • κ (insert q s)
  have oy : ordExp p y ≤ b+1 := by
    unfold y
    rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    exact Nat.sub_le_iff_le_add.mpr (by omega)
  have fy : galoisConj ℚ K σ W (p^(m+1)) g y = (-δ) • y := by
    unfold y
    rw [map_nsmul,signed_derivative pts h2 hρ hg (fs.insert hqs),smul_comm]
  have ax : AwayAt s x := by
    have hs := hx.1
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at hs
    exact fun v _ => hs v
  have bx : BoundedAt 0 s x := fun i hi => by rw [hx.2.2 i hi,smul_zero]
  have hy : p^0 • L q.1 y ∉ unramifiedAtPow W p (m+1) q.1 := by
    unfold y
    rw [pow_zero,one_smul,map_nsmul]
    exact (grow_singular pts h2 hρ hqs).2 k (hrs.trans es)
  obtain ⟨i,hi,hi',-⟩ := rise_local hK h2 hρ hg (local_order_le q.1 (hrx.trans ex))
    hqs (good _ q.2) (δ := -δ) (by rw [neg_mul_neg,hd]) ex.le oy (hx.2.1 g hg) fy ax
    ((ring_away pts h2 hρ hv _).mono (Finset.Subset.refl _) (p^k)) bx (hrx.trans ex) hy
  have hz := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1)
    (L i.1 x))).mpr (hx.2.2 i hi)
  exact (Nat.ne_of_gt hi') hz

end TauTrack.Corners.InertTwists
