/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.DeepBounds
public import TauTrack.Corners.BSD99.LocalThree99

/-!
# Descent at the twisting prime

Use the I₀* argument of Corners/BSD99/LocalThree99 for every integral curve
with good reduction at q. Change the generator of the quadratic order so
both trace and norm are multiples of q. The six powers in the discriminant
then force the residue cubic to be separable.
-/

@[expose] public section

open WeierstrassCurve TauCeti IsDedekindDomain NumberField ValuativeRel IsLocalRing
open TauTrack.Corners.BSD99 TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField

namespace TauTrack.Corners.InertTwists

private theorem cubic_delta (V : WeierstrassCurve ℤ) (r : ℤ)
    (h1 : r ∣ V.a₁) (h2 : r ∣ V.a₂) (h3 : r^2 ∣ V.a₃)
    (h4 : r^2 ∣ V.a₄) (h6 : r^3 ∣ V.a₆) :
    r^7 ∣ V.Δ - 16 * (Cubic.mk 1 V.a₂ V.a₄ V.a₆).discr := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨c,hc⟩ := h3
  obtain ⟨d,hd⟩ := h4
  obtain ⟨e,he⟩ := h6
  simp only [Δ, b₂, b₄, b₆, b₈, Cubic.discr, ha, hb, hc, hd, he]
  ring_nf
  repeat' first
    | apply dvd_add
    | apply dvd_neg.mpr
    | apply dvd_mul_of_dvd_left
    | apply pow_dvd_pow r; decide

variable {q : ℕ} [hq : Fact q.Prime] {t n : ℤ}

private theorem twist_seven (V : WeierstrassCurve ℤ) (h : t^2 - 4*n = -(q : ℤ))
    (hd : ¬ (q : ℤ) ∣ V.Δ) : ¬ (q : ℤ)^7 ∣ (V.quadraticTwistOf t n).Δ := by
  rw [Δ_quadraticTwistOf, h, (show Even 6 by decide).neg_pow]
  rw [show (q : ℤ)^7 = (q : ℤ)^6 * q by ring, mul_dvd_mul_iff_left
    (pow_ne_zero 6 (by exact_mod_cast hq.out.ne_zero : (q : ℤ) ≠ 0))]
  exact hd

theorem twist_terminal (V : WeierstrassCurve ℤ) (h4 : q % 4 = 3)
    (h : t^2 - 4*n = -(q : ℤ)) (hd : ¬ (q : ℤ) ∣ V.Δ) :
    ∃ C : VariableChange ℤ, (C • V.quadraticTwistOf t n).IsTateTerminal (q : ℤ) (.IStar 0) := by
  let b := t * ((q : ℤ) / 2)
  obtain ⟨C,hC⟩ := V.exists_smul_quadraticTwistOf_eq t n b isUnit_one
  let m := b^2 + b*t + n
  have ht : t + 2*b = (q : ℤ) * t := by
    have hq' : (q : ℤ) = 1 + 2 * ((q : ℤ) / 2) := by omega
    unfold b
    linear_combination -t * hq'
  have hm : ((q : ℤ) * t)^2 - 4*m = -(q : ℤ) := by
    rw [← ht]
    unfold m
    linear_combination h
  have hqm : (q : ℤ) ∣ m := by
    have hd4 : (q : ℤ) ∣ 4*m := ⟨q*t^2 + 1, by linear_combination -hm⟩
    apply ((Nat.prime_iff_prime_int.mp hq.out).dvd_or_dvd hd4).resolve_left
    have h2 : ¬ q ∣ 2 := fun hh ↦ by
      have := (Nat.prime_two.dvd_iff_eq hq.out.ne_one).mp hh
      omega
    exact_mod_cast (show ¬ q ∣ 4 from fun hh ↦ h2 (hq.out.dvd_of_dvd_pow (n := 2) hh))
  simp only [one_mul, one_pow, ht] at hC
  refine ⟨C, ?_⟩
  rw [hC, isTateTerminal_IStar_zero]
  have hf : ¬ (q : ℤ)^7 ∣ (V.quadraticTwistOf (q*t) m).Δ := twist_seven V hm hd
  obtain ⟨a,ha⟩ := hqm
  have h1 : (q : ℤ) ∣ (V.quadraticTwistOf (q*t) m).a₁ := by
    simp only [a₁_quadraticTwistOf]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h2 : (q : ℤ) ∣ (V.quadraticTwistOf (q*t) m).a₂ := by
    rw [a₂_quadraticTwistOf, hm, ha]; exact ⟨-V.a₂ - a*V.a₁^2, by ring⟩
  have h3 : (q : ℤ)^2 ∣ (V.quadraticTwistOf (q*t) m).a₃ := by
    rw [a₃_quadraticTwistOf, hm]; exact ⟨-t*V.a₃, by ring⟩
  have h4' : (q : ℤ)^2 ∣ (V.quadraticTwistOf (q*t) m).a₄ := by
    rw [a₄_quadraticTwistOf, hm, ha]; exact ⟨V.a₄ + 2*a*V.a₁*V.a₃, by ring⟩
  have h6 : (q : ℤ)^3 ∣ (V.quadraticTwistOf (q*t) m).a₆ := by
    rw [a₆_quadraticTwistOf, hm, ha]; exact ⟨-V.a₆ - a*V.a₃^2, by ring⟩
  refine ⟨h1,h2,h3,h4',h6, fun hc ↦ hf ?_⟩
  exact (dvd_sub_left (dvd_mul_of_dvd_right hc 16)).mp (cubic_delta _ _ h1 h2 h3 h4' h6)

variable {K : Type} [Field K] [NumberField K]

/-- The original twist has a singular point at (0,0) modulo q.
The local theorem applies to every odd modulus, including powers of q. -/
theorem twist_vanish (V : WeierstrassCurve ℤ) (h4 : q % 4 = 3)
    (h : t^2 - 4*n = -(q : ℤ)) (hd : ¬ (q : ℤ) ∣ V.Δ)
    (hK : Module.finrank ℚ K = 2) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    {m : ℕ} (hm : Nat.Coprime 2 m) (w : HeightOneSpectrum (𝓞 K))
    (hw : (Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) : ℕ) = q) :
    DescentClassesVanishAt ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) m w := by
  have hw' : (q : 𝓀[w.adicCompletion K]) = 0 := by
    let r := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ))
    let _ := w.finitePadicExtension
    have : Fact (r : ℕ).Prime := ⟨r.2⟩
    have : CharP 𝓀[w.adicCompletion K] (r : ℕ) := charP_residueField (w.adicCompletion K) _
    rw [← hw]
    exact CharP.cast_eq_zero _ (r : ℕ)
  obtain ⟨C,hC⟩ := twist_terminal V h4 h hd
  have h7 := twist_seven V h hd
  have hbase : (V.quadraticTwistOf t n).baseChange ℚ =
      (V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ) := by rw [baseChange_quadraticTwistOf]; rfl
  rw [← hbase]
  refine descentClassesVanishAt_of_isTateTerminal_IStar_zero hK _ hu
    (fun hz ↦ h7 (hz.symm ▸ dvd_zero _))
    (fun hx ↦ h7 ((pow_dvd_pow _ (by decide : 7 ≤ 12)).trans hx))
    C hC 0 0 ?_ ?_ ?_ hm w hw'
  · simp only [a₆_quadraticTwistOf, h, mul_zero]
    exact ⟨(q : ℤ)^2*V.a₆ + q*n*V.a₃^2, by ring⟩
  · simp only [a₃_quadraticTwistOf, h, mul_zero, zero_add]
    exact ⟨-t*V.a₃, by ring⟩
  · simp only [a₄_quadraticTwistOf, h, mul_zero, sub_zero]
    exact ⟨q*V.a₄ + 2*n*V.a₁*V.a₃, by ring⟩

/-- For the twists the only remaining local input in an unramified
auxiliary field is at the original level. -/
theorem DeepInput.of_twist {p ℓ : ℕ} [hl : Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    (hp : p.Prime) (h4 : q % 4 = 3) (hi : ¬ IsSquare (p : ZMod q))
    (V : WeierstrassCurve ℤ) {e : ℕ} (hd : V.Δ = -((p : ℤ)^e))
    (h : t^2 - 4*n = -(q : ℤ))
    [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (s : Supported ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) p q)
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (hdK : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K),
      (Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ)) : ℕ) = p →
      GoodOrVanishingAtPow ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) ℓ w)
    {y : (((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ))⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdK σ ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ))
      ℓ (twoPlaces p q) (s.good hp hq.out) (-1) y)
    {A : ℤ} (hdiv : ∀ Q : (((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ))⁄K).toAffine.Point,
      ℓ ^ ((A / 2).natAbs.factorization ℓ + 1) • Q ≠ y) :
    DeepInput s hp hq.out A ℓ := by
  refine .mk hK hdK σ ?_ pts hdiv
  intro w hw
  rcases hw with hw | hw
  · exact hloc w hw
  have hgood : ¬ (q : ℤ) ∣ V.Δ := by
    rw [hd, dvd_neg]
    intro hbad
    have heq := (Nat.prime_dvd_prime_iff_eq hq.out hp).mp
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow hbad))
    subst p
    exact hi (by simp)
  refine Or.inr (Or.inr (Or.inr fun N ↦ twist_vanish V h4 h hgood hK hu ?_ w hw))
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬ 2 ∣ ℓ from fun hd' ↦ h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl.out).mp hd').symm)).pow_right N

end TauTrack.Corners.InertTwists
