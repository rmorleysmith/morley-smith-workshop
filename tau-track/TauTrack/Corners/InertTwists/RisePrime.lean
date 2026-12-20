/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RiseTerm

/-!
# Simultaneous detection for both signs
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


/-- The same sign parameter selects the two possible parities. -/
def AtSign (s : Finset P) (δ : ℤ) : Prop :=
  (Even s.card ∧ δ = -1) ∨ (Odd s.card ∧ δ = 1)

omit [W.IsElliptic] [IsGalois ℚ K] [IsTotallyComplex K] in
theorem AtSign.insert {s : Finset P} {δ : ℤ} (hs : AtSign s δ) {r : P} (hr : r ∉ s) :
    AtSign (insert r s) (-δ) := by
  unfold AtSign
  rw [Finset.card_insert_of_notMem hr]
  rcases hs with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact .inr ⟨h.add_odd (by decide : Odd 1), by decide⟩
  · exact .inl ⟨h.add_odd (by decide : Odd 1), rfl⟩

theorem signed_derivative {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    {s : Finset P} {δ : ℤ} (hs : AtSign s δ) :
    galoisConj ℚ K σ W (p^(m+1)) g (κ s) = δ • κ s := by
  rcases hs with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · rw [neg_one_zsmul,even_sign pts h2 hρ hg h]
  · rw [one_zsmul,odd_fixed pts h2 hρ hg h]

theorem rise_prime (hB : B.Finite) {w s : Finset P} {δ : ℤ}
    (hw : AtSign w δ) (hs : AtSign s (-δ)) (avoid : Finset P) :
    ∃ r ∉ w ∪ avoid,
      ordExp p (locAtPow W p (m+1) r.1 (κ w)) = ordExp p (κ w) ∧
      ordExp p (locAtPow W p (m+1) r.1 (κ s)) = ordExp p (κ s) := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  let F := w ∪ avoid
  have hfin : (B ∪ (↑(F.image (fun u => u.1.v)) : Set _)).Finite :=
    hB.union (Finset.finite_toSet _)
  have hd : δ * δ = 1 := by rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have hd' : (δ : ZMod (p^(m+1))) * δ = 1 := by rw [← Int.cast_mul,hd,Int.cast_one]
  obtain ⟨r,hr,hrz,hrx⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn (κ w) (κ s) (δ₁ := δ) (δ₂ := ((-δ : ℤ) : ZMod (p^(m+1))))
    hd' (by rw [Int.cast_neg,neg_mul_neg,hd'])
    (by rw [Int.cast_smul_eq_zsmul]; exact signed_derivative pts h2 hρ hg hw)
    (by rw [Int.cast_smul_eq_zsmul]; exact signed_derivative pts h2 hρ hg hs) _ hfin
  let q : P := ⟨r,fun h => hr (Or.inl h)⟩
  exact ⟨q,fun h => hr (Or.inr (Finset.mem_image.mpr ⟨q,h,rfl⟩)),hrz,hrx⟩

end TauTrack.Corners.InertTwists
