/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.OldPrimes

/-!
# The dilation charge of the doubled local pairing
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension


section Dilation

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (F : V →ₗ[R] V →ₗ[R] R)

/-- No inverse of the orbit length and no division by two. -/
def pairingCharge (z : V × V) := F z.1 z.2

def doubledForm (z w : V × V) := F z.1 w.2 - F w.1 z.2

def dilationField (z : V × V) : V × V := (z.1,-z.2)

theorem pairingCharge_units (u : Rˣ) (z : V × V) :
    pairingCharge F ((u : R) • z.1,(↑(u⁻¹) : R) • z.2) = pairingCharge F z := by
  simp [pairingCharge,← mul_assoc]

/-- The coefficient of t is contraction with the dilation field.
This polynomial identity works over finite coefficient rings. -/
theorem pairingCharge_variation (z v : V × V) (t : R) :
    pairingCharge F (z + t • v) =
      pairingCharge F z + t * doubledForm F (dilationField z) v + t^2 * pairingCharge F v := by
  simp [pairingCharge,doubledForm,dilationField]
  ring

/-- Infinitesimal Noether identity. The first variation of H is
represented by v and annihilates the symmetry direction at z. -/
theorem pairingCharge_noether (z v : V × V) (dH : V × V →ₗ[R] R)
    (ham : ∀ w, dH w = doubledForm F v w) (symm : dH (dilationField z) = 0) (t : R) :
    pairingCharge F (z + t • v) = pairingCharge F z + t^2 * pairingCharge F v := by
  have h : doubledForm F (dilationField z) v = 0 := by
    rw [ham,doubledForm,sub_eq_zero] at symm
    exact sub_eq_zero.mpr symm.symm
  rw [pairingCharge_variation,h,mul_zero,add_zero]

end Dilation

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m b : ℕ}
    {B : Set (HeightOneSpectrum (𝓞 ℚ))}

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def supportForm (b : ℕ) (s : Finset P) :
    UpperH K W p b →ₗ[ZMod (p^(b+1))] UpperH K W p b →ₗ[ZMod (p^(b+1))] ZMod (p^(b+1)) :=
  ∑ i ∈ s, (localPairingAtPow W p (b+1) i.1).compl₁₂
    (locAtPow W p (b+1) i.1) (locAtPow W p (b+1) i.1)

theorem support_charge (s : Finset P) (x y : UpperH K W p b) :
    pairingCharge (R := ZMod (p^(b+1))) (V := UpperH K W p b)
      (supportForm (K := K) (W := W) (p := p) b s) (x,y) = ∑ i ∈ s, crossTerm x y i := by
  simp only [pairingCharge,supportForm,LinearMap.sum_apply,LinearMap.compl₁₂_apply,crossTerm]

open private pairing_eq from TauTrack.Corners.InertTwists.OldPrimes

/-- The value zero comes from global reciprocity, independently of
the infinitesimal identity. -/
theorem reciprocity_charge {s : Finset P} {x y : UpperH K W p b}
    (ax : AwayAt s x) (ay : AwayAt s y) : pairingCharge (R := ZMod (p^(b+1))) (V := UpperH K W p b)
      (supportForm (K := K) (W := W) (p := p) b s) (x,y) = 0 := by
  have e := sum_localTateWeilPairing_pow_eq_zero_of_isSelmerAway (E := W⁄K)
    (pow_ne_zero (b+1) hp.out.ne_zero) (fun v => localization v)
    (s.image (fun u : P => u.1.w)) (a := y) (b := x) ay ax
  rw [Finset.sum_image (fun a _ d _ h => Subtype.ext (KolyvaginPlacePow.w_injective h))] at e
  rw [support_charge]
  exact (Finset.sum_congr rfl fun u _ => pairing_eq W u.1 x y).trans e

theorem charge_balance {s : Finset P} {r : P} (hr : r ∉ s) {x y : UpperH K W p b}
    (ax : AwayAt (insert r s) x) (ay : AwayAt (insert r s) y) :
    pairingCharge (R := ZMod (p^(b+1))) (V := UpperH K W p b)
      (supportForm (K := K) (W := W) (p := p) b s) (x,y) = -crossTerm x y r := by
  have h := reciprocity_charge ax ay
  rw [support_charge, Finset.sum_insert hr,add_comm (crossTerm x y r)] at h
  rw [support_charge]
  exact eq_neg_of_add_eq_zero_left h

end TauTrack.Corners.InertTwists
