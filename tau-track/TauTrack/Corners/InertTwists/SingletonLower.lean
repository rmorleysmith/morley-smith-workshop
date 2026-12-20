/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.CrossPairing
public import TauTrack.Corners.InertTwists.SingletonLocal
public import TauTrack.Corners.InertTwists.LocalOrder

/-!
# A lower Selmer bound from one strict primitive class

The first class may be arbitrary. A singleton derivative at a second
prime will supply the other class. The two places are kept distinct.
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

omit [W.IsElliptic] in
theorem fixed_local (hK : Module.finrank ℚ K = 2) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (ℓ : KolyvaginPlacePow K W p (m+1)) {x : UpperH K W p m}
    (hx : galoisConj ℚ K σ W (p^(m+1)) g x = x) :
    localConjAtPow W p (m+1) ℓ (locAtPow W p (m+1) ℓ x) =
      locAtPow W p (m+1) ℓ x := by
  have hf : inertiaDegree (ℓ.v.adicCompletion ℚ) (ℓ.w.adicCompletion K) ≠ 1 := by
    rw [ℓ.isKolyvagin.inertiaDegree_eq]; decide
  have he := torsionRes_galoisConj_frobLift σ ℓ.v ℓ.w W (p^(m+1)) hK hg hf x
  rw [hx] at he
  exact he.symm

set_option synthInstance.maxHeartbeats 36000 in
set_option maxHeartbeats 410000 in
theorem lower_of_singletons (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    {ℓ r : KolyvaginPlacePow K W p (m+1)} (hne : ℓ.w ≠ r.w)
    (hl : HasGoodReductionAt W ℓ.v) (hr : HasGoodReductionAt W r.v)
    {x y : UpperH K W p m}
    (hx : galoisConj ℚ K σ W (p^(m+1)) g x = x)
    (hy : galoisConj ℚ K σ W (p^(m+1)) g y = y)
    (hax : IsSelmerAway (W⁄K) (p^(m+1)) {ℓ.w} x)
    (hay : IsSelmerAway (W⁄K) (p^(m+1)) {r.w} y)
    (ho : ordExp p x = m+1)
    (hz : p • locAtPow W p (m+1) ℓ x = 0)
    (hox : ordExp p (locAtPow W p (m+1) r x) = m+1)
    (hs : singularAt r y ≤ m) :
    p^(2*m) ∣ selmerSize W (p^m) := by
  have hlx := fixed_local hK hg r hx
  have hly := fixed_local hK hg r hy
  have hxy := singleton_reciprocity (ℓ := ℓ) (r := r) hne hax hay
  have hk := congrArg (fun z : ZMod (p^(m+1)) => p • z) hxy
  rw [smul_add, ← LinearMap.smul_apply, ← map_nsmul, hz,
    map_zero, LinearMap.zero_apply, zero_add, smul_zero] at hk
  have hxU := (condition_iff_unramified r hr x).mp
    (hax (Sum.inl r.w) (by simpa using hne.symm))
  have hyU := (condition_iff_unramified ℓ hl y).mp
    (hay (Sum.inl ℓ.w) (by simpa using hne))
  have hn : 1 ≤ m+1 := Nat.succ_pos _
  obtain ⟨hb,hu⟩ := right_singular
    (lagrangianInvolutionDeep_at_kolyvaginPlacePow h2 hn le_rfl r)
    hxU hlx hly hox hs hk
  have hpr := left_primitive
    (lagrangianInvolutionDeep_at_kolyvaginPlacePow h2 hn le_rfl ℓ)
    hz hyU (fixed_local hK hg ℓ hy) (fun e => hb (by rwa [e,zero_add] at hxy))
  obtain ⟨a,ha⟩ := lift_fixed_multiple hK h2 hρ hg hx
    (singleton_selmer ℓ hl hax (by rw [hz]; exact Submodule.zero_mem _))
  obtain ⟨b,hb'⟩ := lift_fixed_multiple hK h2 hρ hg hy (singleton_selmer r hr hay hu)
  exact lower_of_separated ℓ ho hz hpr ha hb'

end TauTrack.Corners.InertTwists
