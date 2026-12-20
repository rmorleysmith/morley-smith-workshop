/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.WalkTerminal
public import TauTrack.Corners.InertTwists.PrimaryCriterion

/-!
# The exact rational primary size from a finite walk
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
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


/-- The order formula includes shortfalls. No primitivity hypothesis. -/
theorem ReadySource.primary_of_walk (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (f : ℕ → Finset P)
    (walk : ∀ n < m, Even (f n).card ∧ MaxThrough T h2 hρ (f n) ∧
      0 < ordExp p (κ (f n)) ∧ MaxPair T h2 hρ (f n) (f (n+1))) (start : f 0 = ∅) :
    selmerSize W (p^m) = p^(2*(ordExp p (κ (f m)) - 1)) ∧
    Nat.card (AddCommGroup.primaryComponent W.sha p) = p^(2*(ordExp p (κ (f m)) - 1)) ∧
    (Nat.card (AddCommGroup.primaryComponent W.sha p) = p^(2*m) ↔
      ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint (f m)) := by
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w :=
    fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w
  obtain ⟨Q,hQ⟩ := hdv
  have he := bottom_order (m := m) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    ⟨(2 : ℤ) • Q,by rw [smul_comm,hQ]⟩
  have hw : TraceWitness N q E W (p^(m+1)) := .mk D hc hu ht
  have size (n : ℕ) (hn : m ≤ n) :
      selmerSize W (p^n) = Nat.card (AddCommGroup.primaryComponent W.sha p) := by
    rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),hw.primary_layer h h2 hn]
  obtain ⟨-,count⟩ := walk_terminal T h2 hρ D.finite_excluded hv he f walk start
  rw [size _ (Nat.le_succ m)] at count
  refine ⟨(size _ le_rfl).trans count,count,?_⟩
  rw [← full_at T h2 hρ,count]
  constructor
  · intro e
    have eq := (pow_right_strictMono₀ hp.out.one_lt).injective e
    have ge : 1 ≤ ordExp p (κ (f m)) := by
      have le := (walk_count T h2 hρ D.finite_excluded hv f walk m le_rfl).1
      rwa [start,he] at le
    omega
  intro full
  rw [full,Nat.add_sub_cancel]

end TauTrack.Corners.InertTwists
