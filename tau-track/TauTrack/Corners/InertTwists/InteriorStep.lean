/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird

import TauTrack.Corners.InertTwists.NearEven
import TauTrack.Corners.InertTwists.InteriorParent

/-!
# The induction step inside one odd record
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

/-- At the intermediate odd level the scaled derivative is strict
on every retained subset. The exponent needed to kill it comes from
the global peak, the exponent needed for strictness from deletions. -/
theorem ReadySource.interior_step (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {s : Finset P} {u a b : ℕ} (read : InteriorBound σ s u)
    (en : Even n) (pos : 1 ≤ a) (cap : M₀ (n+1) ≤ a+u)
    (prev : ∀ w : Finset P, near s w → w.card = n → ordExp p (κ w) ≤ a)
    (tail : ∀ v : Finset P, near s v → v.card = n+1 →
      ∃ t ⊆ s, t ⊆ v ∧ invFactorExp p (strictGroup σ t 1) 2 ≤ b)
    (w : Finset P) (nw : near s w) (cw : w.card = n+2) :
    ordExp p (κ w) ≤ a+b+e₀ := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have ew : Even w.card := by rw [cw]; exact en.add (by decide : Even 2)
  have ne : w.Nonempty := Finset.card_pos.mp (by omega)
  rw [show d+1+b = d+b+1 by omega]
  apply D.near_even_bound hc σ h2 hρ h hu ht hdv nw ew ne
  intro j hj v nv cv
  have sv : v.card = n+1 := by omega
  obtain ⟨t,ts,tv,le⟩ := tail v nv sv
  have ov : Odd v.card := by rw [sv]; exact en.add_odd (by decide : Odd 1)
  have bd : BoundedAt d v (κ v) := by
    intro i hi
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order T h2 hρ hi).1]
    exact (local_le_global i _).trans (prev _ (D.near_down hc σ h2 hρ nv
      (Finset.erase_subset _ _)) (by rw [Finset.card_erase_of_mem hi,sv]; omega))
  have hv := (D.quadratic_data hc σ h2 hρ h hu ht hdv).1
  have hz := odd_scaled T h2 hρ hv ov bd
  have iz : StrictAt σ t 1 (p^(d+1) • κ v) := ⟨hz.1,hz.2.1,fun i hi => by
    rw [map_nsmul,bd i (tv hi)]⟩
  have kz : p^u • p^(d+1) • κ v = 0 := by
    rw [← mul_smul,← pow_add,Nat.add_comm u,pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    exact (le_peak T h2 hρ sv.le).trans cap
  have eq := read t ts j hj _ iz kz
  rw [map_nsmul,← mul_smul,← pow_add] at eq
  exact (ordExp_le_of_pow_nsmul eq).trans (by omega)

/-- Staying inside the empty kernel is always allowed. -/
theorem ReadySource.interior_start (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {s : Finset P} {u : ℕ} (read : InteriorBound σ s u) (width : u ≤ M₀ 1-1)
    (w : Finset P) (nw : near s w) (cw : w.card = 2) :
    ordExp p (κ w) + u ≤ M₀ 3 := by
  have first := (D.quadratic_data hc σ h2 hρ h hu ht hdv).2.1
  have pos := first.ge.trans (le_peak T h2 hρ (by simp : (∅ : Finset P).card ≤ 1))
  have mono := peak_mono (m := m) T h2 hρ D.finite_excluded (by decide : 1 ≤ 2)
  have prev (v : Finset P) (_ : near s v) (cv : v.card = 0) :
      ordExp p (κ v) ≤ M₀ 1-u := by
    rw [Finset.card_eq_zero.mp cv,first]; omega
  have upper := D.interior_step hc σ h2 hρ h hu ht hdv (b := c₀ 2) read
    (by decide : Even 0) (by omega : 1 ≤ M₀ 1-u) (by change M₀ 1 ≤ _; omega)
    prev (fun _ _ _ => ⟨∅,Finset.empty_subset _,Finset.empty_subset _,le_rfl⟩) w nw cw
  have eq := D.third_factor hc σ h2 hρ h hu ht hdv
  have add := Nat.sub_add_cancel (by omega : u ≤ M₀ 1)
  have add' := Nat.sub_add_cancel mono
  omega

end TauTrack.Corners.InertTwists
