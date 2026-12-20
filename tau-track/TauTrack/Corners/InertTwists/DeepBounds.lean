/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.OddBSD
public import TauTrack.KolyvaginDeep.Main

/-!
# Kolyvagin upper bounds with the residual image and good places supplied

The remaining hypotheses are a ring class system, a divisibility test on
its trace, and local conditions above the level and the twisting prime.
The auxiliary quadratic field can depend on the odd prime. This application
uses the workshop's arbitrary-depth descent, following Kolyvagin and Gross.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Multiquadratic IsDedekindDomain NumberField
open TauTrack.Kolyvagin TauTrack.KolyvaginDeep TauTrack.BSDBridge
open TauTrack.NeumannSetzer TauTrack.BSDLadder.Level17
open scoped NumberField Classical

namespace TauTrack.Corners.InertTwists

def twoPlaces (p q : ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p ∨
    (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = q}

theorem twoPlaces_finite (p q : ℕ) : (twoPlaces p q).Finite := by
  exact (Set.finite_singleton q |>.insert p).preimage
    (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn

def Supported (W : WeierstrassCurve ℚ) (p q : ℕ) : Prop :=
  ∃ V : WeierstrassCurve ℤ, V.baseChange ℚ = W ∧
    ∃ e : ℕ, V.Δ = -((p : ℤ)^e * (q : ℤ)^6)

variable {p q ℓ : ℕ} {t n : ℤ}

theorem supported_ns {k : ℤ} (he : (p : ℤ) = (4*k+1)^2 + 64)
    (h : t^2 - 4*n = -(q : ℤ)) :
    Supported ((nsE1 k).quadraticTwistOf (t : ℚ) (n : ℚ)) p q := by
  refine ⟨(nsCurve1 k).quadraticTwistOf t n, ?_, 2, ?_⟩
  · rw [baseChange_quadraticTwistOf]; rfl
  · rw [Δ_quadraticTwistOf, h, Δ_nsCurve1_poly, he]; ring

theorem supported17 (h : t^2 - 4*n = -(q : ℤ)) :
    Supported (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) 17 q := by
  refine ⟨curve17a1.quadraticTwistOf t n, ?_, 4, ?_⟩
  · rw [baseChange_quadraticTwistOf]; rfl
  · rw [Δ_quadraticTwistOf, h, Δ_curve17a1]; ring

private theorem outside {V : WeierstrassCurve ℤ} (hp : p.Prime) (hq : q.Prime)
    {e : ℕ} (hd : V.Δ = -((p : ℤ)^e * (q : ℤ)^6))
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ twoPlaces p q) :
    ¬ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ V.Δ := by
  let r := Rat.HeightOneSpectrum.primesEquiv v
  have hr := Nat.prime_iff_prime_int.mp r.property
  rw [hd, dvd_neg]
  intro h
  apply hv
  rcases hr.dvd_or_dvd h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq r.property hp).mp
      (Int.natCast_dvd_natCast.mp (hr.dvd_of_dvd_pow h)))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq r.property hq).mp
      (Int.natCast_dvd_natCast.mp (hr.dvd_of_dvd_pow h)))

variable {W : WeierstrassCurve ℚ}

theorem Supported.good (s : Supported W p q) (hp : p.Prime) (hq : q.Prime) :
    ∀ v, v ∉ twoPlaces p q → HasGoodReductionAt W v := by
  obtain ⟨V, rfl, e, hd⟩ := s
  exact fun v hv ↦ hasGoodReductionAt_of_not_dvd V v (outside hp hq hd hv)

theorem Supported.local_all (s : Supported W p q) (hp : p.Prime) (hq : q.Prime)
    {K : Type} [Field K] [NumberField K]
    (h : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∈ twoPlaces p q →
      GoodOrVanishingAtPow W ℓ w) :
    ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W ℓ w := by
  obtain ⟨V, rfl, e, hd⟩ := s
  intro w
  by_cases hw : w.under (𝓞 ℚ) ∈ twoPlaces p q
  · exact h w hw
  exact Or.inl (hasGoodReduction_over_K_of_not_dvd V w (outside hp hq hd hw))

variable [W.IsElliptic] {A : ℤ}

/-- Witnesses for one prime. No hypothesis on rational points, residual image,
or places away from p and q is needed from the caller. -/
inductive DeepInput (s : Supported W p q) (hp : p.Prime) (hq : q.Prime)
    (A : ℤ) (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∈ twoPlaces p q →
      GoodOrVanishingAtPow W ℓ w)
    {y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W ℓ (twoPlaces p q) (s.good hp hq) (-1) y)
    (hdiv : ∀ Q : (W⁄K).toAffine.Point, ℓ ^ ((A / 2).natAbs.factorization ℓ + 1) • Q ≠ y)

variable {s : Supported W p q} {hp : p.Prime} {hq : q.Prime}

theorem DeepInput.bound (h : FamilyData W A) [hl : Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    (d : DeepInput s hp hq A ℓ) :
    selmerSize W (testOrder (predicted A) ℓ) ∣ ℓ ^ (predicted A).factorization ℓ := by
  cases d with
  | mk hK hd σ hloc pts hdiv =>
    have hb := kolyvagin_deep_over_rat_of_sign_neg_one hK hd σ W h2
      (s.local_all hp hq hloc) (h.image ℓ h2) (twoPlaces_finite p q) pts hdiv
    rw [selmerSize_eq h.points (show Odd (testOrder (predicted A) ℓ) from
      (hl.out.odd_of_ne_two h2).pow), testOrder, predicted_valuation]
    exact hb.2 _

theorem FamilyData.upper_of_deep (h : FamilyData W A)
    (d : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ ≠ 2 → DeepInput s hp hq A ℓ) :
    Finite W.sha ∧ Nat.card W.sha ∣ predicted A :=
  h.upper fun ℓ hl h2 ↦ by
    let : Fact ℓ.Prime := ⟨hl⟩
    exact (d ℓ h2).bound h h2

theorem FamilyData.strong_iff_lower_of_deep (h : FamilyData W A)
    (d : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ ≠ 2 → DeepInput s hp hq A ℓ) :
    FormalConjectures.StrongBSD W.toAffine ↔
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ (A / 2).natAbs →
        ℓ ^ (predicted A).factorization ℓ ∣ selmerSize W (testOrder (predicted A) ℓ) :=
  h.strong_iff_lower fun ℓ hl h2 ↦ by
    let : Fact ℓ.Prime := ⟨hl⟩
    exact (d ℓ h2).bound h h2

end TauTrack.Corners.InertTwists
