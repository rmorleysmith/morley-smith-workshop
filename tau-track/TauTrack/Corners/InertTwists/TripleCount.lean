/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.PositiveBlocks

/-!
# Rational primary order after two positive gains
-/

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
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "M₀" => peak (m := m) T h2 hρ
local notation "L" => locAtPow W p (m+1)

attribute [local instance] strict_finite
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "c₀" => invFactorExp p G₀
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

local notation "J" => (fun (s : Finset P) => strictGroup σ s 1)
local notation "C" => (fun (d : ℕ) => ZMod (p^d) × ZMod (p^d))
local notation "d₁" => (M₀ 1 - 1)
local notation "d₃" => (M₀ 3 - M₀ 2)

local notation "R₀" => Nat.card (AddCommGroup.primaryComponent W.sha p)

/-- Remove exactly two positive pairs. The whole tail of the invariant
factor list survives as a strict group on four sites. -/
theorem ReadySource.triple_count (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    ∃ w : Finset P, w.card = 4 ∧ M₀ 3 ≤ ordExp p (κ w) ∧
      R₀ = p^(2*(d₁+d₃)) * Nat.card (J w) ∧
      (∀ j, c₀ (j+4) = invFactorExp p (J w) j) ∧
      (∀ x : J w, p^d₃ • x = 0) := by
  obtain ⟨t,ct,mt,⟨f⟩,kf⟩ := D.first_positive_block hc σ h2 hρ h hu ht hdv ∅
  obtain ⟨w,cw,sub,ge,⟨g⟩,kg⟩ := D.second_positive_block hc σ h2 hρ h hu ht hdv ct mt ∅
  refine ⟨w,cw,ge,?_,?_,?_⟩
  · have hw : TraceWitness N q E W (p^(m+1)) := .mk D hc hu ht
    have rat : selmerSize W (p^(m+1)) = R₀ := by
      rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),hw.primary_layer h h2 (Nat.le_succ m)]
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have size (d : ℕ) : Nat.card (C d) = p^(2*d) := by
      rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod _),ZMod.card,two_mul,pow_add]
    rw [← rat,strict_empty_size (hK := hK) σ W h2 D.excluded m,
      ← Nat.card_congr f.toEquiv,Nat.card_prod,size,← Nat.card_congr g.toEquiv,
      Nat.card_prod,size,Nat.mul_add 2 d₁ d₃,pow_add p (2*d₁) (2*d₃),mul_assoc]
  · intro j
    exact (pair_shift (p := p) f kf (j+2)).trans (pair_shift (p := p) g kg j)
  intro x
  let y : J t := ⟨x.val,x.property.1,x.property.2.1,fun i hi => x.property.2.2 i (sub hi)⟩
  exact Subtype.ext (congrArg (fun v : J t => v.val) (kg y))

/-- This is a rational divisor, whether or not the first two peaks agree. -/
theorem ReadySource.triple_primary_lower (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    p^(2*(d₁+d₃)) ∣ R₀ := by
  obtain ⟨w,_,_,count,-⟩ := D.triple_count hc σ h2 hρ h hu ht hdv
  exact ⟨Nat.card (J w),count⟩

/-- A flat step onto triples leaves no further positive factors. -/
theorem ReadySource.primary_of_flat_third (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (flat : M₀ 3 = M₀ 2) : R₀ = p^(2*d₁) := by
  obtain ⟨w,_,_,count,_,kill⟩ := D.triple_count hc σ h2 hρ h hu ht hdv
  have trivial (x : J w) : x = 0 := by simpa [flat] using kill x
  have size : Nat.card (J w) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => (trivial x).trans (trivial y).symm⟩,⟨0⟩⟩
  rw [size,mul_one,flat,Nat.sub_self,Nat.add_zero] at count
  exact count

end TauTrack.Corners.InertTwists
