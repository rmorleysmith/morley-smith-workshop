/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.DerivativeLower
public import TauTrack.Corners.InertTwists.PairedRotation
public import TauTrack.Corners.InertTwists.PrimitivePlace

/-!
# What a single derivative point certifies for a prime twist

Use the actual doubled tower of a complete source. The tests are on
the undoubled trace, the derivative point in its ring class field and
the localization of the derivative class at its own prime.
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

inductive SingletonInput (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (m : ℕ) : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)
    (ℓ : KolyvaginPlacePowAway K W p (m+1) D.excluded)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint)
    (hpnt : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m)
      (D.doubled hc σ p (Set.Subset.refl _))).derivativePoint {ℓ})
    (hloc : p • locAtPow W p (m+1) ℓ.1
      (ringClassKappa (D.doubled hc σ p (Set.Subset.refl _)) h2 hρ {ℓ}) = 0) :
    SingletonInput N q E W p m

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

theorem SingletonInput.trace (S : SingletonInput N q E W p m) :
    TraceWitness N q E W (p^(m+1)) := by
  cases S with
  | mk D hc hu _ _ _ _ ht _ _ => exact .mk D hc hu ht

theorem SingletonInput.lower (S : SingletonInput N q E W p m) (h : LocalFamily q W A) :
    p^(2*m) ∣ selmerSize W (p^m) := by
  cases S with
  | @mk K _ _ _ _ hK hd D hc hu σ h2 hρ ℓ ht hpnt hloc =>
    have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
    have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
    let pts := D.doubled hc σ p (Set.Subset.refl _)
    exact strict_primitive_lower pts h2 hρ D.finite_excluded
      (fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w)
      (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht) ℓ
      ⟨(ring_primitive_iff pts h2 hρ {ℓ}).mpr hpnt,hloc⟩

theorem SingletonInput.exact_primary (S : SingletonInput N q E W p m) (h : LocalFamily q W A)
    (h2 : p ≠ 2) :
    selmerSize W (p^m) = p^(2*m) ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = p^(2*m) ∧
      PairedLayer p (AddCommGroup.primaryComponent W.sha p) := by
  have he (n : ℕ) (hn : m ≤ n) :
      selmerSize W (p^n) = Nat.card (AddCommGroup.primaryComponent W.sha p) := by
    rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow), S.trace.primary_layer h h2 hn]
  obtain ⟨d,hd,hc,-⟩ := S.trace.structure_bound h h2 (le_refl (m+1))
  change selmerSize W (p^(m+1)) ∣ _ at hc
  rw [he _ (Nat.le_succ m)] at hc
  have hl := S.lower h
  have hpair := S.trace.sharp_primary h h2 hl
  rw [he _ le_rfl] at hl ⊢
  have hcard := Nat.dvd_antisymm (hc.trans (pow_dvd_pow _ (Nat.mul_le_mul_left 2 hd))) hl
  exact ⟨hcard,hcard,hpair⟩

end TauTrack.Corners.InertTwists
