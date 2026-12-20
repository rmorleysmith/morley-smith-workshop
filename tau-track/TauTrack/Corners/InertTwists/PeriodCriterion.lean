/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PeriodSplit

/-!
# Full period and the isomorphism type of a strict Selmer group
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

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k d : ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


local notation "H₀" => deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts

/-- At a positive gap from the ceiling, one full period is equivalent
to two equal cyclic factors with no remaining summand. The test can
be repeated with any finite avoidance set. -/
theorem full_period_iff (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s) (gap : k+1+(b+1) = m+1)
    (avoid : Finset P) :
    (∃ i ∉ s ∪ avoid, ¬ normReturns pts h2 (insert i s) i (p^m)) ↔
      Nonempty ((ZMod (p^(b+1)) × ZMod (p^(b+1))) ≃+ strictGroup σ s (-δ)) := by
  constructor
  · rintro ⟨i,hi,moving⟩
    obtain ⟨_,_,_,_,e,_⟩ := full_period_split pts h2 hρ hB hv fs es ms gap
      (fun h => hi (Finset.mem_union_left _ h)) moving avoid
    exact ⟨e⟩
  rintro ⟨e⟩
  by_contra! all
  have kill := (strict_period_test pts h2 hρ hB hv fs es ms avoid b).mpr
    (by rwa [show k+1+b = m by omega])
  let x := e (1,0)
  have hx : p^b • x = 0 := Subtype.ext (kill x.val x.property)
  have hz : p^b • ((1,0) : ZMod (p^(b+1)) × ZMod (p^(b+1))) = 0 :=
    e.injective (by rw [map_nsmul,map_zero]; exact hx)
  have h1 : p^b • (1 : ZMod (p^(b+1))) = 0 := congrArg Prod.fst hz
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,ZMod.addOrderOf_one,
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at h1
  omega

/-- A test stated solely with the first allowed coefficient. -/
theorem full_coefficient_iff (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s) (gap : k+1+(b+1) = m+1)
    (avoid : Finset P) :
    (∃ i ∉ s ∪ avoid, normPoint H₀ (insert i s) (s.card+1) ∉ nsmulRange p) ↔
      Nonempty ((ZMod (p^(b+1)) × ZMod (p^(b+1))) ≃+ strictGroup σ s (-δ)) := by
  rw [← full_period_iff pts h2 hρ hB hv fs es ms gap avoid]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have his : i ∉ s := fun h => hi (Finset.mem_union_left _ h)
  have eq := ring_norm_depth pts h2 hρ (insert i s) (Nat.succ_pos m)
  rw [pow_one,Nat.add_sub_cancel,Finset.card_insert_of_notMem his] at eq
  rw [eq,norm_period_power pts h2 hρ (Finset.mem_insert_self i s)]

end TauTrack.Corners.InertTwists
