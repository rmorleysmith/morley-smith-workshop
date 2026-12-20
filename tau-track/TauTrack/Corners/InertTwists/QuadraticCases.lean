/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PointLower
public import TauTrack.Corners.InertTwists.NegativeCases

/-!
# Depth one, an exact point criterion and the three signed possibilities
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

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (1+1) D.excluded
local notation "κ" => ringClassKappa (m := 1) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


local notation "M₀" => peak (m := 1) T h2 hρ
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(1+1)))

/-- At exact depth one the quadratic lower bound is equivalent to a
visible primitive pair. The forward direction can even use a pair
containing any prescribed maximizing singleton. -/
theorem ReadySource.quadratic_iff_visible (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(1+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^1 • Q = D.basePoint) :
    X₀ = p^2 ↔ ∃ w : Finset P, w.card = 2 ∧
      (∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) T).derivativePoint w) ∧
      VisibleSupport T h2 hρ w := by
  constructor
  · intro eq
    obtain ⟨hv,he,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
    obtain ⟨i,mi,-⟩ := peak_singleton T h2 hρ D.finite_excluded he
    have ne : X₀ ≠ 1 := by
      rw [eq]
      exact ne_of_gt (one_lt_pow₀ hp.out.one_lt (by decide : 2 ≠ 0))
    obtain ⟨r,hr,rise⟩ := (D.quadratic_iff_pair hc σ h2 hρ h hu ht hdv mi ∅).mp ne
    have hri : r ∉ ({i} : Finset P) := hr
    refine ⟨insert r {i},by rw [Finset.card_insert_of_notMem hri,Finset.card_singleton],
      (full_at T h2 hρ).mp (le_antisymm (ordExp_le_zmod (N := 1+1) _) rise),
      .inl ⟨i,by simp,maximal_detects T h2 hρ D.finite_excluded hv he mi⟩⟩
  rintro ⟨w,pair,prim,vis⟩
  exact D.quadratic_of_visible hc σ h2 hρ h hu ht hdv
    ((full_at T h2 hρ).mpr prim) (.inl pair.le) vis

local notation "X₁" => Nat.card (AddCommGroup.primaryComponent W.sha p)
local notation "Y₁" => Nat.card (negSlice σ W p 1 1)

include hc h2 in
/-- In the nontrivial case, the square is accounted for by exactly
one of the two signs. These are alternatives, with no existence
assertion for examples realizing each one. -/
theorem ReadySource.quadratic_cases (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(1+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^1 • Q = D.basePoint) :
    (X₀ = 1 ∧ X₁ = 1 ∧ Y₁ = p) ∨ (X₀ = p^2 ∧ X₁ = p^2 ∧ Y₁ = p) ∨
      (X₀ = p^2 ∧ X₁ = 1 ∧ Y₁ = p^3) := by
  have hρ := h.image p h2
  rcases D.negative_cases hc σ h2 h hu ht hdv with line | ⟨big,full,triv⟩
  · obtain ⟨hv,he,⟨z,hz,ez⟩,hs,upper⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
    have small : ¬ p^2 ∣ Y₁ := by
      rw [line]
      exact fun d => absurd ((Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp
        (show p^2 ∣ p^1 by rwa [pow_one])) (by decide)
    rcases D.quadratic_gap hc σ h2 hρ h hu ht hdv with one | square
    · have short : ¬ p^((1+1)+2*1) ∣ Nat.card ((W⁄K).selmerGroup
          (placeEmb (K := K)) (p^(1+1))) := by
        rw [hs,one,mul_one,mul_one,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
        decide
      have flat := (first_shortfall T h2 hρ D.finite_excluded hv he hz ez short).1
      have kill := (D.primary_criterion hc σ h2 hρ h hu ht hdv 0).mp flat
      simp only [pow_zero,one_smul] at kill
      exact .inl ⟨one,Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun x y => (kill x).trans (kill y).symm⟩,⟨0⟩⟩,line⟩
    have lower : p^(2*1-1) ∣ X₀ := (pow_dvd_pow p (by decide : 2*1-1 ≤ 2)).trans square
    obtain ⟨-,-,-,neg,rat⟩ := D.quadratic_peaks hc σ h2 hρ h hu ht hdv lower
    exact .inr (.inl ⟨Nat.dvd_antisymm upper square,rat.mp (neg.mpr small),line⟩)
  exact .inr (.inr ⟨full,triv,big⟩)

end TauTrack.Corners.InertTwists
