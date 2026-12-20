/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormUnitClass
import TauTrack.Corners.InertTwists.CompleteTower

/-!
# One auxiliary field, one finite set of exceptional primes

A complete source fixes K before the descent prime. Away from the prime
divisors of its class number, the secondary class of the doubled points
is the class number times the descent from one powered transversal. The
test works uniformly in the precision and the nonempty support.
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

open TauCeti.Multiquadratic MonoidAlgebra IsLocalRing ValuativeRel
namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  (D : ReadySource hK hd N q E W)

variable [IsGalois ℚ K]

open SecondTrace

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 5000

theorem secondary_doubled (hc : D.Complete) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    {p n d : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hcl : p ∉ (Nat.card (ClassGroup (𝓞 K))).primeFactors)
    (hn : 1 ≤ n) (hle : d ≤ n) (hρ : RhoBarSurjective W p)
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hb : D.excluded ⊆ B)
    (s : Finset (KolyvaginPlacePowAway K W p n B)) (hs : s.Nonempty) :
    let H := deepHeegnerSystem hK hd hp2 hn (D.doubled hc σ₀ p hb)
    have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    have hmN : IsUnit ((p ^ d : ℕ) : K) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero d hp.out.ne_zero)).isUnit
    let hA : ∀ a : ((W⁄K)⁄(ringClassFieldOf K
          (kolyvaginConductor (s.map (kolyvaginPlacePowAwayEmb hn))))).toAffine.Point,
          p ^ d • a = 0 → a = 0 :=
      fun a ha ↦ nsmul_pow_eq_zero_of_nsmul_eq_zero
        (torsion_eq_zero_of_isAbelianGalois hp2 hK hρ hpK
          (ringClassFieldOf K (kolyvaginConductor (s.map (kolyvaginPlacePowAwayEmb hn))))) d a ha
    ∀ h : normPoint H s s.card ∈ nsmulRange (p^d),
    let c := secondary H s hp.out (by have := hp.out.two_le; omega) hle h hA hmN
    ∃ inv : ∀ g : AbelianGal K (ringClassFieldOf K (kolyvaginConductor
      (s.map (kolyvaginPlacePowAwayEmb hn)))), g • powerTrace H s - powerTrace H s ∈ nsmulRange (p^d),
      c = Nat.card (ClassGroup (𝓞 K)) • ((H.level s).descentDatum hA inv).kappa hmN ∧
      (c ≠ 0 ↔ powerTrace H s ∉ nsmulRange (p^d)) := by
  intro H hpK hmN hA h c
  have odd : 2 < p := by have := hp.out.two_le; omega
  have eq : (H.R s).card = Nat.card (ClassGroup (𝓞 K)) :=
    card_deep hK hd hp2 hn (D.doubled hc σ₀ p hb) s
  have hu : (H.R s).card.Coprime p := by
    rw [eq]
    exact (hp.out.coprime_iff_not_dvd.mpr (fun dvd => hcl
      (Nat.mem_primeFactors.mpr ⟨hp.out,dvd,Nat.card_pos.ne'⟩))).symm
  refine ⟨powerTrace_fixed H s hp.out odd hle hs hu h,?_,?_⟩
  · have he := powerTrace_compare H s hp.out odd hle hs hu h
    rw [eq] at he
    exact class_congr H s hmN _ (datum H s hp.out odd hle h hA) _ he
  · exact (not_congr (secondary_zero H s hp.out odd hle h hA hmN)).trans
      (not_congr (powerTrace_iff H s hp.out odd hle hs hu h))

end ReadySource
end TauTrack.Corners.InertTwists
