/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird

import TauTrack.Corners.InertTwists.InteriorStep

/-!
# Iteration on a fixed parent with a varying bound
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
local notation "J" => (fun (s : Finset P) => strictGroup σ s 1)
local notation "c₀" => invFactorExp p (strictGroup σ (∅ : Finset P) 1)
local notation "e₀" => (M₀ 2 - M₀ 1)
local notation "near" => D.Near (m := m) hc σ h2 hρ
local notation "H" => UpperH K W p m
local notation "ib" => (fun (s : Finset P) u => InteriorBound σ s u)

/-- A test on subsets of the old primes only. The subset t may be
smaller than the retained set v. Choosing the empty subset always
works with the global third exponent. -/
def TailCover {B : Set (HeightOneSpectrum (𝓞 ℚ))} (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    (s : Finset (KolyvaginPlacePowAway K W p (m+1) B)) (n b : ℕ) : Prop :=
  ∀ v ⊆ s, v.card = n → ∃ t ⊆ v, invFactorExp p (strictGroup σ t 1) 2 ≤ b

theorem ReadySource.near_cover {s v : Finset P} {b : ℕ}
    (tail : TailCover σ s n b) (nv : near s v) (cv : v.card = n+1) :
    ∃ t ⊆ s, t ⊆ v ∧ invFactorExp p (strictGroup σ t 1) 2 ≤ b := by
  have ex : ∃ i ∈ v, v.erase i ⊆ s := by
    by_cases sub : v ⊆ s
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < v.card)
      exact ⟨i,hi,(Finset.erase_subset _ _).trans sub⟩
    obtain ⟨i,hi,ni⟩ := Finset.not_subset.mp sub
    exact ⟨i,hi,fun j hj => (nv i hi ni).2 j (Finset.mem_of_mem_erase hj)
      (Finset.mem_erase.mp hj).1⟩
  obtain ⟨i,hi,sub⟩ := ex
  obtain ⟨t,ht',le⟩ := tail _ sub (by rw [Finset.card_erase_of_mem hi,cv]; omega)
  exact ⟨t,ht'.trans sub,ht'.trans (Finset.erase_subset _ _),le⟩

/-- Carry the same subtraction u through every earlier even level.
The envelope R only needs to dominate the earlier global odd peaks. -/
theorem ReadySource.interior_iteration (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {s : Finset P} {u j : ℕ} {R : ℕ → ℕ} (read : InteriorBound σ s u)
    (width : u ≤ M₀ 1-1) (start : M₀ 1 ≤ R 0)
    (cap : ∀ i < j, M₀ (2*i+1) ≤ R i)
    (steps : ∀ i < j, ∃ b, TailCover σ s (2*i) b ∧ R i+b+e₀ ≤ R (i+1))
    (w : Finset P) (nw : near s w) (cw : w.card = 2*j) :
    ordExp p (κ w) + u ≤ R j := by
  have he := (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.1
  have base := he.ge.trans (le_peak T h2 hρ (by simp : (∅ : Finset P).card ≤ 1))
  induction j generalizing w with
  | zero =>
    rw [Nat.mul_zero] at cw
    rw [Finset.card_eq_zero.mp cw,he]
    omega
  | succ j ih =>
    have hj := cap j (Nat.lt_succ_self _)
    have mon := peak_mono (m := m) T h2 hρ D.finite_excluded (by omega : 1 ≤ 2*j+1)
    have pos : 1 ≤ R j-u := by omega
    obtain ⟨b,cover,bd⟩ := steps j (Nat.lt_succ_self _)
    have prev (v : Finset P) (nv : near s v) (cv : v.card = 2*j) :
        ordExp p (κ v) ≤ R j-u := by
      have le := ih (fun i hi => cap i (by omega)) (fun i hi => steps i (by omega)) v nv cv
      omega
    have upper := D.interior_step hc σ h2 hρ h hu ht hdv read (even_two_mul j)
      pos (by omega) prev (fun _ => D.near_cover hc σ h2 hρ cover) w nw (by omega)
    omega

end TauTrack.Corners.InertTwists
