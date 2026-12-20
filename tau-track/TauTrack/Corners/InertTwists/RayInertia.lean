/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Kummer
public import TauTrack.Corners.InertTwists.RayTransport

/-!
# Valuations detect ramification of the elliptic class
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

open IsNonarchimedeanLocalField
variable {E : WeierstrassCurve F} [E.IsElliptic] {p : ℕ} [hp : Fact p.Prime]

/-- Inertia sees the exact divisor modulo p. This applies at all
finite places of F away from p. -/
theorem RaySplit.unramified (d : RaySplit E p) (a : Fˣ)
    (v : HeightOneSpectrum (𝓞 F))
    (hv : ¬ (Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ)) : ℕ) ∣ p) :
    E.torsionRes (localization v) p (d.seed a) ∈
      unramifiedH1 (v.adicCompletion F) ((E⁄(v.adicCompletion F)).TorsionCoeff p) ↔
    (p : ℤ) ∣ rayOrd v a := by
  let L := v.adicCompletion F
  let := HeightOneSpectrum.finitePadicExtension v
  let ℓ := Rat.HeightOneSpectrum.primesEquiv (v.under (𝓞 ℚ))
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hchar : CharP 𝓀[L] (ℓ : ℕ) := charP_residueField (v.adicCompletion F) (ℓ : ℕ)
  have hℓ : ¬ ringChar 𝓀[L] ∣ p := by rwa [ringChar.eq 𝓀[L] (ℓ : ℕ)]
  let b := Units.map (algebraMap F L).toMonoidHom a
  have ord : (normalizedValuation L b).toAdd = rayOrd v a := by
    change WithZero.log ((normalizedValuation L b) : WithZero (Multiplicative ℤ)) = _
    rw [← normalizedValuationWithZero_coe,
      HeightOneSpectrum.normalizedValuationWithZero_adicCompletion,WithZero.log_inv,
      rayOrd,← v.valuedAdicCompletion_eq_valuation']
    rfl
  have unit : IsUnit (p : L) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  rw [← ord,← kummerMap_mem_unramifiedH1_iff L unit hℓ b]
  obtain ⟨f,j,hf,hj⟩ := d.local_maps a v
  constructor
  · intro h
    exact hf ▸ f.explicitCoeff1_mem_unramifiedH1 continuous_of_discreteTopology h
  intro h
  exact hj ▸ j.explicitCoeff1_mem_unramifiedH1 continuous_of_discreteTopology h

end TauTrack.Corners.InertTwists
