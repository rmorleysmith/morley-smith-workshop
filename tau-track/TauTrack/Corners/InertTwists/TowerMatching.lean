/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FamilyDatum
public import TauTrack.Corners.InertTwists.FrobeniusTower

/-!
# From twisted Heegner points to the finite matching test

The auxiliary field, point system and exceptional set may vary with p.
For a source with S3₂, the remaining inputs to the upper bound are S4
and the divisibility test on the trace to K. The matching test then
involves only primes dividing the half-amplitude.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauTrack.GrossZagier.SiegelMetaplecticBSD

/-- Remaining tests on a Frobenius tower at one descent prime. -/
inductive TraceInput (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    (A : ℤ) (p : ℕ) [Fact p.Prime] : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hr : D.Reduces)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hb : D.excluded ⊆ B) (hf : B.Finite)
    (C : D.Conjugation σ p B)
    (hdiv : ∀ Q : (W⁄K).toAffine.Point, p ^ ((A / 2).natAbs.factorization p + 1) • Q ≠ D.basePoint)

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}

theorem TraceInput.global {p : ℕ} [Fact p.Prime] (h : TraceInput N q E W A p) (hp : p ≠ 2) :
    GlobalInput W q A p := by
  cases h with
  | mk D hr hu σ hb hf C hdiv => exact D.global_of_conjugation σ hr hp hu hb hf C hdiv

theorem LocalFamily.tower_matching (h : LocalFamily q W A)
    (ht : ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → TraceInput N q E W A p) :
    Finite W.sha ∧ Nat.card W.sha ∣ predicted A ∧
    ∀ d : SiegelMetaplecticBSDDatum W, d.MatchesTateBSD ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (A / 2).natAbs →
        p ^ (predicted A).factorization p ∣ selmerSize W (testOrder (predicted A) p) := by
  obtain ⟨hf,hb,he⟩ := h.of_global (fun p _ hp => (ht p hp).global hp)
  exact ⟨hf,hb,fun d => (matches_iff_strong d).trans he⟩

end TauTrack.Corners.InertTwists
