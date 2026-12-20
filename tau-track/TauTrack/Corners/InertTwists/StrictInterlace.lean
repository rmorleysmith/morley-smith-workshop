/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictCoordinate

/-!
# Cyclic interlacing at arbitrary coefficient depth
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


attribute [local instance] strict_finite
local notation "Π₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1

omit [IsTotallyComplex K] [W.IsElliptic] in
theorem strict_kill {δ : ℤ} {s : Finset P} (x : strictGroup σ s δ) : p^(m+1) • x = 0 :=
  Subtype.ext (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x.val)

omit [IsTotallyComplex K] in
theorem strict_exponent {δ : ℤ} {s : Finset P} :
    expExp p (strictGroup σ s δ) ≤ d ↔ ∀ x, StrictAt σ s δ x → p^d • x = 0 := by
  rw [expExp_le_iff]
  constructor
  · intro h x hx
    let y : strictGroup σ s δ := ⟨x,hx⟩
    exact congrArg Subtype.val ((pow_nsmul_eq_zero_iff_ordExp_le (strict_kill y) d).mpr (h y))
  intro h x
  exact ordExp_le_of_pow_nsmul (show p^d • x = 0 from Subtype.ext (h x.val x.property))

include hK in
/-- Every set of n primes leaves at least the (n+1)-st cyclic
exponent, for either sign. No maximality of the support is needed. -/
theorem strict_interlace (h2 : p ≠ 2)
    (good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v)
    (s : Finset P) {δ : ℤ} (hd : δ * δ = 1) :
    invFactorExp p (strictGroup σ (∅ : Finset P) δ) s.card ≤ expExp p (strictGroup σ s δ) := by
  let A := strictGroup σ (∅ : Finset P) δ
  let _ : Module (ZMod (p^(m+1))) A := AddCommGroup.zmodModule (fun x : A => strict_kill x)
  let es : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  choose f hf using fun i : s => strict_coordinate (hK := hK) (σ := σ) h2 i.val (good _ i.val.2) hd
  let φ : A →+ (Fin s.card → ZMod (p^(m+1))) :=
    { toFun := fun x j => f (es j) x
      map_zero' := by ext j; simp
      map_add' := fun x y => by ext j; simp }
  refine (invFactorExp_le_expExp_ker_pi_zmod (p := p) (N := m+1) φ).trans ?_
  rw [expExp_le_iff]
  intro x
  have hx : StrictAt σ s δ x.val.val := by
    refine ⟨x.val.property.1,x.val.property.2.1,fun i hi => ?_⟩
    have h0 : f (es (es.symm ⟨i,hi⟩)) x.val = 0 := congrFun x.property (es.symm ⟨i,hi⟩)
    rw [Equiv.apply_symm_apply] at h0
    exact (hf ⟨i,hi⟩ x.val).mp h0
  apply ordExp_le_of_pow_nsmul
  exact Subtype.ext (Subtype.ext ((strict_exponent.mp le_rfl) _ hx))

end TauTrack.Corners.InertTwists
