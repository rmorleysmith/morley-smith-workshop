/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceNonvanishing

/-!
# Arbitrarily large common auxiliary fields with nonzero traces

Adapt CommonTower. Split all the level primes, but take q inert.
Odd class number and the cusp test now apply to the same field.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {q M : ℕ} [Fact q.Prime]

def NonzeroTower (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (ψ : SeparableClosure K →+* ℂ) (M q : ℕ) [Fact q.Prime] : Prop :=
  ∀ {N : ℕ} [Fact N.Prime] [NeZero N] {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic]
    (A : PrimeModel N V), N ∣ M → N ≠ 2 → ¬ IsSquare (N : ZMod q) →
    CuspTest A q → ∀ {t n : ℤ}, t^2 - 4*n = -(q : ℤ) →
    ∀ [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic],
    ∀ {b : ℤ}, LocalFamily q ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) b →
    ∃ D : ReadySource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)),
      D.ψ = ψ ∧ D.B = A.B ∧ D.Nonvanishing

theorem exists_nonzero_tower (hM : M ≠ 0) (hc : M.Coprime q) (h4 : q % 4 = 3) (X : ℕ) :
    ∃ r > X, r.Prime ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : IsTotallyComplex K) (hK : Module.finrank ℚ K = 2)
      (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
      (ψ : SeparableClosure K →+* ℂ),
      NumberField.discr K = -(r : ℤ) ∧ ¬ (q : ℤ) ∣ NumberField.discr K ∧
        NonzeroTower hK hd ψ M q := by
  obtain ⟨r,hr,hp,hr4,hrq,-,-,K,_,_,_,_,hK,he,hd,hd',hs⟩ :=
    exists_splitAuxiliary_inert hM h4 hc X
  have hw := inert_of_discr_modEq_one hK he h4 hrq
  have ho := odd_gal_of_discr_neg_prime hK he hp hr4
  have hu : ¬ (q : ℤ) ∣ NumberField.discr K := by
    rw [he,dvd_neg, Int.natCast_dvd_natCast]
    intro h
    have hr0 : r ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr h
    exact (Fact.out : q.Prime).not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hrq.symm.trans hr0))
  have : Algebra.IsAlgebraic ℚ (SeparableClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ψ := (IsAlgClosed.lift : SeparableClosure K →ₐ[ℚ] ℂ).toRingHom
  refine ⟨r,hr,hp,K,inferInstance,inferInstance,inferInstance,inferInstance,hK,⟨hd,hd'⟩,
    ψ,he,hu,?_⟩
  intro N hN _ V _ A hNM h2 hi H t n ht _ b hb
  obtain ⟨-,P,-,-,hne⟩ := hs N hNM
  have hN1 := hN.out.not_dvd_one
  have hNq : ¬ N ∣ q := fun h => hi (by
    rw [(Nat.prime_dvd_prime_iff_eq hN.out Fact.out).mp h, ZMod.natCast_self]
    exact IsSquare.zero)
  let D := A.twist hK ⟨hd,hd'⟩ h4 ht ψ P hN1 (hne 1 hN1) hNq
  have hc' : D.Complete :=
    A.complete hK ⟨hd,hd'⟩ h4 ht ψ P hN1 (hne 1 hN1) hNq H.chart H.fricke h2 hi
  exact ⟨D,rfl,rfl,H.nonvanishing hb h4 h2 hi hw hu ho D rfl hc'⟩

theorem coprime_of_nonsquare {N q : ℕ} [hp : Fact N.Prime] [hq : Fact q.Prime]
    (hi : ¬ IsSquare (N : ZMod q)) : N.Coprime q := by
  apply hp.out.coprime_iff_not_dvd.mpr
  intro h
  apply hi
  rw [(Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h, ZMod.natCast_self]
  exact IsSquare.zero

/-- A single level, with no simultaneous-progression restriction. -/
theorem CuspTest.towers {N : ℕ} [Fact N.Prime] [NeZero N] {V : WeierstrassCurve ℤ}
    [(V⁄ℚ).IsElliptic] {P : PrimeModel N V} (H : CuspTest P q)
    (h4 : q % 4 = 3) (h2 : N ≠ 2) (hi : ¬ IsSquare (N : ZMod q))
    {t n : ℤ} (ht : t^2 - 4*n = -(q : ℤ))
    [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    {b : ℤ} (hb : LocalFamily q ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) b) (X : ℕ) :
    ∃ r > X, r.Prime ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : IsTotallyComplex K) (hK : Module.finrank ℚ K = 2)
      (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3),
      NumberField.discr K = -(r : ℤ) ∧
      ∃ D : ReadySource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.B = P.B ∧ D.Nonvanishing := by
  obtain ⟨r,hr,hp,K,_,_,_,_,hK,hd,ψ,he,-,ha⟩ := exists_nonzero_tower
    (Fact.out : N.Prime).ne_zero (coprime_of_nonsquare hi) h4 X
  obtain ⟨D,-,hB,hD⟩ := ha P (dvd_refl _) h2 hi H ht hb
  exact ⟨r,hr,hp,K,inferInstance,inferInstance,inferInstance,inferInstance,hK,hd,he,D,hB,hD⟩

end TauTrack.Corners.InertTwists
