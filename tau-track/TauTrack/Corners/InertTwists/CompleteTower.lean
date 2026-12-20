/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SignedConj
public import TauTrack.Corners.InertTwists.TowerMatching

/-!
# All five relations on the prime twist families

One choice of auxiliary field and one bottom trace work simultaneously
for every descent prime and every finite depth. The five relations alone
make no claim about the divisibility or the order of that bottom trace.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauTrack.KolyvaginDeep

namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  (D : ReadySource hK hd N q E W)

variable [IsGalois ℚ K]

structure Complete : Prop where
  reduces : D.Reduces
  conjugation : ∀ (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ) [Fact p.Prime]
    (B : Set (HeightOneSpectrum (𝓞 ℚ))), Nonempty (D.Conjugation σ₀ p B)

/-- The ordinary sign −1 system for the doubled points. -/
def doubled (h : D.Complete) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ) [Fact p.Prime]
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hb : D.excluded ⊆ B) :
    RingClassHeegnerPointsDeep hK hd σ₀ W p B (D.goodAt (D.subset_excluded.trans hb))
      (-1) ((2 : ℤ) • D.basePoint) :=
  (D.deep _ (D.compatibilityOfConjugation σ₀ h.reduces hb
    (h.conjugation σ₀ p B).some)).toRingClassHeegnerPointsDeep

theorem traceInput {A : ℤ} {p : ℕ} [Fact p.Prime] (h : D.Complete)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (hdiv : ∀ Q : (W⁄K).toAffine.Point,
      p ^ ((A / 2).natAbs.factorization p + 1) • Q ≠ D.basePoint) :
    TraceInput N q E W A p := by
  let σ₀ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  exact .mk D h.reduces hu σ₀ (Set.Subset.refl _) D.finite_excluded
    (h.conjugation σ₀ p D.excluded).some hdiv

end ReadySource

theorem PrimeModel.complete {N q : ℕ} [hN : Fact N.Prime] [NeZero N] [hq : Fact q.Prime]
    {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic] (A : PrimeModel N V)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (h4 : q % 4 = 3) {t n : ℤ} (h : t^2 - 4*n = -(q : ℤ))
    [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1) (hNq : ¬ N ∣ q)
    (hT : A.B.twoChart) (hF : A.B.frickeNeg) (h2 : N ≠ 2) (hi : ¬ IsSquare (N : ZMod q)) :
    (A.twist hK hd h4 h ψ H hN1 hnd1 hNq).Complete := by
  refine ⟨A.frobenius hK hd h4 h ψ H hN1 hnd1 hNq hT, ?_⟩
  let D := A.twist hK hd h4 h ψ H hN1 hnd1 hNq
  have hu : D.α ≠ 0 := by
    intro hz
    have hs := D.sq
    rw [hz, zero_pow (by decide)] at hs
    exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)) hs.symm
  have hsq : D.α^2 = algebraMap ℚ (SeparableClosure K) ((t : ℚ)^2 - 4*(n : ℚ)) := by
    rw [show (t : ℚ)^2 - 4*(n : ℚ) = -(q : ℚ) by exact_mod_cast h]
    simpa using D.sq
  intro σ₀ p _ B₁
  have hconj := D.toPrimeSource.conj_of_root h4 h2 hi hu hsq rfl hF σ₀
  refine ⟨⟨complexConj σ₀ ψ, complexConj_not_mem_fixingSubgroup σ₀ ψ,
    fun s => D.toPrimeSource.reflector _ (not_dvd_kolyvaginConductor hK H s),
    fun s => (hconj _ (not_dvd_kolyvaginConductor hK H s)).choose,
    fun s => (hconj _ (not_dvd_kolyvaginConductor hK H s)).choose_spec.1,
    fun s => (hconj _ (not_dvd_kolyvaginConductor hK H s)).choose_spec.2⟩⟩

theorem PrimeModel.exists_complete_tower {N q : ℕ} [hN : Fact N.Prime] [NeZero N] [hq : Fact q.Prime]
    {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic] (A : PrimeModel N V)
    (h4 : q % 4 = 3) {t n : ℤ} (h : t^2 - 4*n = -(q : ℤ))
    [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hT : A.B.twoChart) (hF : A.B.frickeNeg)
    (h2 : N ≠ 2) (hi : ¬ IsSquare (N : ZMod q)) (X : ℕ) :
    ∃ (r : ℕ), X < r ∧ r.Prime ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : IsTotallyComplex K) (hK : Module.finrank ℚ K = 2)
      (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3),
      NumberField.discr K = -(r : ℤ) ∧ ¬ (q : ℤ) ∣ NumberField.discr K ∧
      ∃ D : ReadySource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)),
        D.B = A.B ∧ D.Complete := by
  have hne : N ≠ q := fun he => hi (by rw [he, ZMod.natCast_self]; exact IsSquare.zero)
  obtain ⟨r, hr, hp, -, -, K, _, _, _, _, hK, he, hd, hd', hsplit⟩ :=
    exists_splitAuxiliary (mul_ne_zero hN.out.ne_zero hq.out.ne_zero) X
  obtain ⟨-, H, -, -, hnd⟩ := hsplit N (dvd_mul_right _ _)
  have : Algebra.IsAlgebraic ℚ (SeparableClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K _
  let ψ := (IsAlgClosed.lift : SeparableClosure K →ₐ[ℚ] ℂ).toRingHom
  have hN1 := hN.out.not_dvd_one
  have hNq : ¬ N ∣ q := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hN.out hq.out).mp hd)
  exact ⟨r, hr, hp, K, inferInstance, inferInstance, inferInstance, inferInstance, hK,
    ⟨hd, hd'⟩, he, (hsplit q (dvd_mul_left _ _)).1,
    A.twist hK ⟨hd, hd'⟩ h4 h ψ H hN1 (hnd 1 hN1) hNq, rfl,
    A.complete hK ⟨hd, hd'⟩ h4 h ψ H hN1 (hnd 1 hN1) hNq hT hF h2 hi⟩


end TauTrack.Corners.InertTwists
