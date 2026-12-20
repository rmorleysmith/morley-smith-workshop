/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayValue
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Basic

/-!
# The ray generator and all its finite orders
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

open scoped nonZeroDivisors

/-- The exponent of w in the principal fractional ideal of x. -/
def rayOrd (w : HeightOneSpectrum (𝓞 F)) (x : Fˣ) : ℤ :=
  -WithZero.log (w.valuation F (x : F))

private theorem count_prime (w v : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F w (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) =
      if v = w then 1 else 0 := by
  split
  · subst v
    exact FractionalIdeal.count_self F w
  · exact FractionalIdeal.count_maximal_coprime F w ‹_›

/-- Equality with the square in the ray group supplies a generator with
orders 2, −1, −1 at three distinct primes, and zero elsewhere. -/
theorem ray_generator (m : Modulus F) {w r s : HeightOneSpectrum (𝓞 F)}
    {hw : w ∉ m.support} {hr : r ∉ m.support} {hs : s ∉ m.support}
    (eq : idealClass m (rayPrime m w hw) ^ 2 =
      idealClass m (rayPrime m r hr) * idealClass m (rayPrime m s hs)) :
    ∃ x : Fˣ, IsCongrOne m x ∧ ∀ u : HeightOneSpectrum (𝓞 F),
      rayOrd u x = (if w = u then 2 else 0) - (if r = u then 1 else 0) -
        (if s = u then 1 else 0) := by
  let f := NumberFieldArithmetic.integralIdealsAwayHom F m.support
  let I := f (rayPrime m w hw)
  let J := f (rayPrime m r hr)
  let L := f (rayPrime m s hs)
  have trivial : rayClassMk m (I^2 / (J*L)) = 1 := by
    rw [map_div,map_pow,map_mul,div_eq_one]
    exact eq
  obtain ⟨x,hx,ex⟩ := mem_ray_iff.mp (rayClassMk_eq_one_iff.mp trivial)
  refine ⟨x,hx,fun u => ?_⟩
  have id : ((toPrincipalIdeal (𝓞 F) F x) : FractionalIdeal (𝓞 F)⁰ F) =
      (w.asIdeal : FractionalIdeal (𝓞 F)⁰ F)^2 /
      ((r.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * (s.asIdeal : FractionalIdeal (𝓞 F)⁰ F)) := by
    rw [ex,Subgroup.coe_div,Subgroup.coe_pow,Subgroup.coe_mul,Units.val_div_eq_div_val,
      Units.val_pow_eq_pow_val,Units.val_mul]
    simp only [I,J,L,f,NumberFieldArithmetic.coe_integralIdealsAwayHom]
    rfl
  have nz (v : HeightOneSpectrum (𝓞 F)) :
      (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot
  rw [rayOrd,← FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation F,id,
    FractionalIdeal.count_div F u (pow_ne_zero _ (nz w)) (mul_ne_zero (nz r) (nz s)),
    FractionalIdeal.count_pow,FractionalIdeal.count_mul F u (nz r) (nz s),
    count_prime,count_prime,count_prime]
  split_ifs <;> norm_num

end TauTrack.Corners.InertTwists
