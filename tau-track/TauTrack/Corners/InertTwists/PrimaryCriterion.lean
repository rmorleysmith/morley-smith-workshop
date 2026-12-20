/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SingletonCriterion

/-!
# All primary annihilators from the first derivatives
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

/-- Exact trace valuation m. The depth m+1 singletons read off
every annihilator p^k of rational primary Sha. -/
theorem ReadySource.primary_criterion (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (k : ℕ) :
    (∀ i : P, ordExp p (κ {i}) ≤ k+1) ↔
      ∀ x : AddCommGroup.primaryComponent W.sha p, p^k • x = 0 := by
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
  rw [singleton_exponent T h2 hρ D.finite_excluded hv he,
    ← hw.primary_layer h h2 (Nat.le_succ m)]
  let e := oddSelmerEquiv h.points (show Odd (p^(m+1)) from (hp.out.odd_of_ne_two h2).pow)
  constructor
  · intro hs x
    apply e.symm.injective
    rw [map_nsmul,hs,map_zero]
  intro hs s
  apply e.injective
  rw [map_nsmul,hs,map_zero]

end TauTrack.Corners.InertTwists
