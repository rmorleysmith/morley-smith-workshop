/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OddFactorTest
import TauTrack.Corners.InertTwists.StrictThird


/-!
# Keeping at most one extra bottom detector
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
local notation "c₀" => invFactorExp p (J ∅)
local notation "e₀" => (M₀ 2 - M₀ 1)

/-- A subset of s, possibly with one additional bottom detector. -/
def ReadySource.Near (s w : Finset P) : Prop :=
  ∀ r ∈ w, r ∉ s → L r.1 (κ ∅) ≠ 0 ∧ ∀ j ∈ w, j ≠ r → j ∈ s

local notation "near" => D.Near (m := m) hc σ h2 hρ

theorem ReadySource.near_down {s w v : Finset P} (hw : near s w) (sub : v ⊆ w) :
    near s v := fun r hr nr =>
  ⟨(hw r (sub hr) nr).1,fun j hj ne => (hw r (sub hr) nr).2 j (sub hj) ne⟩

/-- The local hypothesis only tests odd supports inside the same collection.
If the extra detector is already present, reciprocity handles it directly. -/
theorem ReadySource.near_even_bound (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {s w : Finset P} (nw : near s w) (ew : Even w.card) (ne : w.Nonempty) {d : ℕ}
    (low : ∀ j ∈ s, ∀ v : Finset P, near s v → v.card+1 = w.card →
      ordExp p (L j.1 (κ v)) ≤ d+1) :
    ordExp p (κ w) ≤ d+1+e₀ := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hB := D.finite_excluded
  obtain ⟨i,mi,-⟩ := peak_singleton T h2 hρ hB he
  have kill := (D.pair_exponent hc σ h2 hρ h hu ht hdv mi (M₀ 2-M₀ 1)).mpr le_rfl
  have old {u : Finset P} (nu : near s u) (cu : u.card = w.card) (j : P)
      (hj : j ∈ s) (hju : j ∈ u) : p^(d+1) • L j.1 (κ u) = 0 := by
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _), (edge_order T h2 hρ hju).1]
    exact low j hj _ (D.near_down hc σ h2 hρ nu (Finset.erase_subset _ _))
      ((Finset.card_erase_add_one hju).trans cu)
  have block {u : Finset P} (nu : near s u) (cu : u.card = w.card)
      (eu : Even u.card) : BoundedAt d u (κ u) := by
    intro r hr
    by_cases mem : r ∈ s
    · exact old nu cu r mem hr
    obtain ⟨det,rest⟩ := nu r hr mem
    exact last_detector T h2 hρ hv hz ez eu hr det
      (fun j hj neq => old nu cu j (rest j hj neq) hj)
  by_contra! high
  obtain ⟨b,eb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ w) ≠ 0)
  have bd := block nw rfl ew
  have detect (r : P) (det : L r.1 (κ ∅) ≠ 0) : ordExp p (L r.1 (κ w)) = b+1 :=
    negative_detected T h2 hρ hB hv he hz ez mi kill ew bd (by omega) eb det
  have silent (j : P) (hj : j ∈ w) : L j.1 (κ ∅) = 0 := by
    by_contra nd
    have le := (detect j nd).ge.trans (ordExp_le_of_pow_nsmul (bd j hj))
    omega
  have sub : w ⊆ s := fun j hj => by
    by_contra hjs
    exact (nw j hj hjs).1 (silent j hj)
  obtain ⟨r,hr,det,j,hj,up⟩ := D.detector_exchange hc σ h2 hρ h hu ht hdv ew ne silent detect
  let u := insert r (w.erase j)
  have cu : u.card = w.card := by
    unfold u
    rw [Finset.card_insert_of_notMem (fun a => hr (Finset.mem_of_mem_erase a)),
      Finset.card_erase_add_one hj]
  have eu : Even u.card := by rwa [cu]
  have nu : near s u := by
    intro l hl nl
    rcases Finset.mem_insert.mp hl with rfl|a
    · exact ⟨det,fun i hi neq => sub (Finset.mem_of_mem_erase
        ((Finset.mem_insert.mp hi).resolve_left neq))⟩
    exact (nl (sub (Finset.mem_of_mem_erase a))).elim
  have all := block nu cu eu
  change b+1 ≤ ordExp p (κ u) at up
  obtain ⟨c,ec⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ u) ≠ 0)
  have full := negative_detected T h2 hρ hB hv he hz ez mi kill eu all (by omega) ec det
  have le := full.ge.trans (ordExp_le_of_pow_nsmul (all r (Finset.mem_insert_self _ _)))
  omega

end TauTrack.Corners.InertTwists
