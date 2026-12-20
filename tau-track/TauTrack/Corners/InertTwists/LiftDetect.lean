/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SilentLift

/-!
# Detect a fixed class outside a finite set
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
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)

local notation "H" => UpperH K W p m
variable {F : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {t i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m}

/-- Detect a fixed class at a prime seeing the bottom, with arbitrary
finite exclusions. The fixed class may have exceptional local conditions. -/
theorem fixed_outside (hB : B.Finite) (he : ordExp p (κ ∅) = 1)
    (fx : FixedReading σ x) (A : Finset P) :
    ∃ r ∉ A, L r.1 (κ ∅) ≠ 0 ∧ ordExp p (L r.1 x) = ordExp p x := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hf : (B ∪ (↑(A.image (fun u => u.1.v)) : Set _)).Finite :=
    hB.union (Finset.finite_toSet _)
  obtain ⟨r,hr,hrz,hrx⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn (κ ∅) x (δ₁ := -1) (δ₂ := 1)
    (by simp) (by simp) (by rw [neg_one_smul]; exact even_sign pts h2 hρ hg (by simp))
    (by rw [one_smul,fx g hg,one_zsmul]) _ hf
  let q : P := ⟨r,fun h => hr (Or.inl h)⟩
  refine ⟨q,fun h => hr (Or.inr (Finset.mem_image.mpr ⟨q,h,rfl⟩)),?_,hrx⟩
  exact (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _)).not.mp (by rw [show ordExp p (L q.1 (κ ∅)) = _ from hrz,he]; decide)

include hK h2 hρ good in
/-- At a fresh detector the lift must have larger order. The two
classes have disjoint sets of possible nonzero old readings. -/
theorem lift_above (fx : FixedReading σ x) (ax : AwayAt {t} x)
    (kx : p • L t.1 x = 0) (zx : ∀ i ∈ F, L i.1 x = 0)
    (ex : ordExp p x = b+1) (hr : r ∉ insert t F)
    (er : ordExp p (L r.1 x) = b+1) (u : SilentLift σ t F r y) :
    b+1 < ordExp p y := by
  by_contra! le
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have bx : BoundedAt 0 (insert t F) x := by
    intro i hi
    rw [Nat.zero_add,pow_one]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact kx
    rw [zx i hi,smul_zero]
  obtain ⟨i,hi,ni,yi⟩ := rise_local hK h2 hρ hg (local_order_le r.1 er) hr
    (good _ r.2) (δ := 1) (by decide) ex.le le (fx g hg) (u.fixed g hg)
    (ax.enlarge (by simp)) (u.away.enlarge (Finset.insert_subset_insert _ (Finset.subset_insert _ _)))
    bx er (by rw [pow_zero,one_smul]; exact u.sing)
  rcases Finset.mem_insert.mp hi with rfl | hi
  · have := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _)).mpr u.zero
    omega
  have := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _)).mpr (zx i hi)
  omega

end TauTrack.Corners.InertTwists
