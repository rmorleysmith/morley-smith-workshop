/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayInertia
public import TauTrack.Corners.InertTwists.RayDepth

/-!
# Exact finite ramification support of the elliptic class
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

local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "down" => HeightOneSpectrum.under (B := 𝓞 F) (𝓞 ℚ)

def rayAt (p : ℕ) [hp : Fact p.Prime] : P :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp.out⟩

theorem away_rayAt {u : P} (h : u ≠ rayAt p) :
    ¬ (Rat.HeightOneSpectrum.primesEquiv u : ℕ) ∣ p := by
  let q := Rat.HeightOneSpectrum.primesEquiv u
  intro hd
  have eq : q = ⟨p,hp.out⟩ := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 hp.out).mp hd)
  exact h ((Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply u).symm.trans
    (congrArg Rat.HeightOneSpectrum.primesEquiv.symm eq))

omit [W.IsElliptic] in
theorem place_ne_rayAt {K : Type} [Field K] [NumberField K] {m : ℕ}
    (i : KolyvaginPlacePow K W p (m+1)) : i.v ≠ rayAt p := by
  intro he
  have eq : i.w.under (𝓞 ℚ) = rayAt p :=
    (HeightOneSpectrum.under_eq_iff_liesOver.mpr i.liesOver).trans he
  apply i.isKolyvagin.not_dvd
  have heq := (congrArg Rat.HeightOneSpectrum.primesEquiv eq).trans
    (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p,hp.out⟩)
  exact dvd_of_eq (congrArg Subtype.val heq)

/-- At the primes above p the input is actually zero. At every
other place unramifiedness is a valuation test. -/
theorem SupportedRay.ramification (ray : SupportedRay W p w M r s a)
    (h2 : p ≠ 2) (d : RaySplit (W⁄F) p)
    (hw : down w ≠ rayAt p) (hr : down r ≠ rayAt p) (hs : down s ≠ rayAt p)
    (deep : ∀ v, down v = rayAt p → rayDepth p v ≤ M.exponent v)
    (v : HeightOneSpectrum (𝓞 F)) :
    (W⁄F).torsionRes (localization v) p (d.seed a) ∈
      unramifiedH1 (v.adicCompletion F) (((W⁄F)⁄(v.adicCompletion F)).TorsionCoeff p) ↔
    v ∉ ({w,r,s} : Finset _) := by
  by_cases ht : down v = rayAt p
  · rw [(d.local_zero a v).mpr (local_kummer_of_congr ray.congr v (deep v ht))]
    have nw : v ≠ w := fun e => hw (e ▸ ht)
    have nr : v ≠ r := fun e => hr (e ▸ ht)
    have ns : v ≠ s := fun e => hs (e ▸ ht)
    simp [nw,nr,ns]
  rw [d.unramified a v (away_rayAt ht)]
  have nd : ¬(p : ℤ) ∣ 1 := fun h => hp.out.not_dvd_one (by exact_mod_cast h)
  have nd2 : ¬(p : ℤ) ∣ 2 := fun h =>
    h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast h))
  have wr : w ≠ r := fun h => ray.separate.1 (congrArg down h)
  have ws : w ≠ s := fun h => ray.separate.2.1 (congrArg down h)
  have rs : r ≠ s := fun h => ray.separate.2.2 (congrArg down h)
  by_cases vw : v = w
  · subst v; simp [ray.target,nd2]
  by_cases vr : v = r
  · subst v; simp [ray.divisor,wr,rs.symm,nd]
  by_cases vs : v = s
  · subst v; simp [ray.divisor,ws,rs,nd]
  simp [ray.divisor,vw,vr,vs,Ne.symm vw,Ne.symm vr,Ne.symm vs]

end TauTrack.Corners.InertTwists
