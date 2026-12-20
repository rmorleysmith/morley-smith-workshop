/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.JumpLower
public import TauTrack.Corners.InertTwists.SingletonInput

/-!
# Lower bounds with no separate localization input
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


set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

theorem ReadySource.chain_of_max_extension (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {u : Finset P}
    (last : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint u)
    (rule : MaxExtension (m := m) T h2 hρ u.card) :
    ChainInput N q E W p m :=
  D.chain_of_rule hc σ h2 hρ hu ht hdv last ((extension_iff T h2 hρ _).mpr rule)

include hρ in
theorem ReadySource.singleton_of_exact (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (i : P)
    (hpnt : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint {i}) :
    SingletonInput N q E W p m := by
  obtain ⟨Q,hQ⟩ := hdv
  have hdv' : ∃ R, p^m • R = (2 : ℤ) • D.basePoint := ⟨(2 : ℤ) • Q, by rw [smul_comm, hQ]⟩
  exact .mk D hc hu σ h2 hρ i ht hpnt ((strict_iff_of_divisible T h2 hρ hdv' i).mpr hpnt).2

theorem ReadySource.partial_lower (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    (i : P) :
    p^(2*(ordExp p (ringClassKappa T h2 hρ {i}) - 1)) ∣ selmerSize W (p^m) := by
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  obtain ⟨Q,hQ⟩ := hdv
  exact singleton_lower_of_order T h2 hρ D.finite_excluded
    (fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w)
    (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    ⟨(2 : ℤ) • Q, by rw [smul_comm, hQ]⟩ i

end TauTrack.Corners.InertTwists
