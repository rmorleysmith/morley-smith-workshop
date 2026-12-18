/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.TraceParity

/-!
# The η² shear at the auxiliary primes for p = 3
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension


open IsLocalRing ValuativeRel TauTrack.Tones

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {W : WeierstrassCurve ℚ} [W.IsElliptic]

set_option maxHeartbeats 800000
set_option maxRecDepth 5000

/-- At coefficient prime three and depth at least two, the auxiliary
prime is odd, so rational two-torsion forces the shear phase to be real.
The signs in the two twists then have the same phase. -/
theorem auxiliary_shear_three (hc : Nat.card W.toAffine.Point = 2)
    {N : ℕ} (hn : 2 ≤ N) (q : KolyvaginPlacePow K W 3 N) (hv : HasGoodReductionAt W q.v) :
    let a := frobeniusTraceAt W q.v hv
    let z := etaChar (pencilShear a)
    6 ∣ a ∧ etaChar (pencilShear (-a)) = z ∧
      ((z = 1 ∧ normMoment 12 z = 66) ∨ (z = -1 ∧ normMoment 12 z = -6)) := by
  intro a z
  let : IsIntegral 𝒪[q.v.adicCompletion ℚ] (ratAdicBaseChange W q.v) := hv.choose
  have : (integralModel 𝒪[q.v.adicCompletion ℚ] (ratAdicBaseChange W q.v)).IsElliptic :=
    hv.choose_spec
  have h := @pow_dvd_card_add_one_and_trace_of_kolyvaginPlacePow ℚ K _ _ _ _ _ _ W 3 _
    (by decide) N (by omega) q _ _
  rw [natCard_residueField_rat_eq_primesEquiv] at h
  have ho : Odd (Rat.HeightOneSpectrum.primesEquiv q.v : ℕ) := by
    have h9 := (pow_dvd_pow 3 hn).trans h.1
    rcases (Rat.HeightOneSpectrum.primesEquiv q.v).property.eq_two_or_odd with he | he
    · rw [he] at h9
      exact (by decide : ¬ (3:ℕ)^2 ∣ 2+1) h9 |>.elim
    exact Nat.odd_iff.mpr he
  have h3 : (3 : ℤ) ∣ a := by
    have ht : ((3^N : ℕ) : ℤ) ∣ a := h.2
    apply dvd_trans _ ht
    exact_mod_cast (dvd_pow_self 3 (show N ≠ 0 by omega))
  have h2 : (2 : ℤ) ∣ a := even_trace_at hc _ hv ho
  have h6 : 6 ∣ a := by omega
  have he : etaChar (pencilShear (-a)) = z :=
    (etaChar_pencilShear_eq_iff _ _).mpr (by rw [Int.modEq_iff_dvd]; omega)
  refine ⟨h6,he,?_⟩
  by_cases ha : 12 ∣ a
  · have hz : z = etaChar (pencilShear 0) :=
      (etaChar_pencilShear_eq_iff _ _).mpr (Int.modEq_zero_iff_dvd.mpr ha)
    rw [hz]
    exact .inl ⟨by rw [etaChar_pencilShear,zpow_zero],shear_moment_trivial⟩
  have hr := shear_moment_reversal a ha
  rw [he] at hr
  change normMoment 12 z + normMoment 12 z = -12 at hr
  have hm : normMoment 12 z = -6 := by linear_combination hr / 2
  have h1 : (z-1) * normMoment 12 z = 12 := shear_moment a ha
  rw [hm] at h1
  exact .inr ⟨by linear_combination -h1 / 6,hm⟩

end TauTrack.Corners.InertTwists
