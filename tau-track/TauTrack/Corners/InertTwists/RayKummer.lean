/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RaySupport

/-!
# The ray gives a nonzero multiplicative Kummer class at the prescribed place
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

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open IntermediateField

variable {F : Type} [Field F] [NumberField F]

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
    {w r s : HeightOneSpectrum (𝓞 F)} {M : Modulus F} {a : Fˣ}

/-- Doubling the prescribed prime loses no information modulo an odd prime. -/
theorem SupportedRay.target (ray : SupportedRay W p w M r s a) : rayOrd w a = 2 := by
  have hr : r ≠ w := fun h => ray.separate.1 (by rw [h])
  have hs : s ≠ w := fun h => ray.separate.2.1 (by rw [h])
  simp [ray.divisor,hr,hs]

theorem SupportedRay.local_kummer (ray : SupportedRay W p w M r s a) (h2 : p ≠ 2) :
    kummerMap (w.adicCompletion F) p (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
      (Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom a) ≠ 1 := by
  intro e
  obtain ⟨b,hb⟩ := (kummerMap_eq_one_iff _ _).mp e
  have hd : (p : ℤ) ∣ 2 := by
    rw [← ray.target,rayOrd,← w.valuedAdicCompletion_eq_valuation']
    change (p : ℤ) ∣ -WithZero.log (Valued.v
      ((Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom a : (w.adicCompletion F)ˣ) :
        w.adicCompletion F))
    rw [← hb,Units.val_pow_eq_pow_val,map_pow,WithZero.log_pow,Int.nsmul_eq_mul]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast hd))

theorem SupportedRay.global_kummer (ray : SupportedRay W p w M r s a) (h2 : p ≠ 2) :
    kummerMap F p (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit a ≠ 1 := by
  intro e
  obtain ⟨b,hb⟩ := (kummerMap_eq_one_iff _ _).mp e
  apply ray.local_kummer h2
  apply (kummerMap_eq_one_iff _ _).mpr
  exact ⟨Units.map (algebraMap F (w.adicCompletion F)).toMonoidHom b,by rw [← hb,map_pow]⟩

end TauTrack.Corners.InertTwists
