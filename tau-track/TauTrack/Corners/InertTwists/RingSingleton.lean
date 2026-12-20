/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LocalOrder

/-!
# The actual singleton classes of the ring class tower

Use the depth-(m+1) Heegner system from KolyvaginDeep/Main. The sign
of the bottom class is negative. Every singleton has positive sign.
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

def ringClassKappa (s : Finset (KolyvaginPlacePowAway K W p (m+1) B)) :
    UpperH K W p m :=
  let H := deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  have hu : IsUnit ((p^(m+1) : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero)).isUnit
  H.kappa (fun t a ha => nsmul_pow_eq_zero_of_nsmul_eq_zero
    (torsion_eq_zero_of_isAbelianGalois h2 hK hρ hpK
      (ringClassFieldOf K (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb
        (Nat.succ_pos m)))))) (m+1) a ha) hu s

def StrictPrimitive (ℓ : KolyvaginPlacePowAway K W p (m+1) B) : Prop :=
  let x := ringClassKappa pts h2 hρ {ℓ}
  p^m • x ≠ 0 ∧ p • locAtPow W p (m+1) ℓ.1 x = 0

theorem singleton_fixed {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (ℓ : KolyvaginPlacePowAway K W p (m+1) B) :
    galoisConj ℚ K σ W (p^(m+1)) g (ringClassKappa pts h2 hρ {ℓ}) =
      ringClassKappa pts h2 hρ {ℓ} := by
  let C := deepHeegnerConj hK hd h2 (Nat.succ_pos m) hρ pts hg
  unfold ringClassKappa
  dsimp only
  rw [C.galoisConj_kappa]
  simp

theorem singleton_away (hv : ∀ w : HeightOneSpectrum (𝓞 K),
    DescentClassesVanishAt W (p^(m+1)) w) (ℓ : KolyvaginPlacePowAway K W p (m+1) B) :
    IsSelmerAway (W⁄K) (p^(m+1)) {ℓ.1.w} (ringClassKappa pts h2 hρ {ℓ}) := by
  have he := deepHeegnerSystem_isSelmerAway hK hd h2 (Nat.succ_pos m) hρ hv pts {ℓ}
  rw [Finset.image_singleton, Finset.coe_singleton] at he
  exact he

theorem bottom_ne (hY : ∀ Q, p^(m+1) • Q ≠ Y) :
    ringClassKappa (m := m) pts h2 hρ ∅ ≠ 0 := by
  unfold ringClassKappa
  dsimp only
  rw [HeegnerSystem.kappa_empty_ne_zero_iff _ _ _
    (deepHeegnerSystem_basePointCoeff_yK hK hd h2 (Nat.succ_pos m) pts)]
  exact hY

private theorem div_bound {V : Type*} [AddCommGroup V] [Module (ZMod (p^(m+1))) V]
    {x : V} (hx : x ≠ 0) : divExp p (m+1) x ≤ m := by
  have hn := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1)
    x)).not.mpr hx
  unfold divExp
  omega

set_option maxHeartbeats 900000 in
theorem singleton_singular
    (r : KolyvaginPlacePowAway K W p (m+1) B)
    (hr : locAtPow W p (m+1) r.1 (ringClassKappa pts h2 hρ ∅) ≠ 0) :
    singularAt r.1 (ringClassKappa pts h2 hρ {r}) ≤ m := by
  have he := deepHeegnerSystem_singDiv_le hK hd h2 (Nat.succ_pos m) hρ pts {r}
    (Finset.mem_singleton_self r)
  rw [Finset.erase_singleton] at he
  exact le_trans he (div_bound hr)

end TauTrack.Corners.InertTwists
