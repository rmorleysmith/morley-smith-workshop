/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RationalRelax

public import TauTrack.Corners.InertTwists.OddSelmer

/-!
# A single residual class suffices at every working depth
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
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1

/-- A condition over the rationals with coefficients of exponent p.
Only the primes in A may fail the local Kummer condition. -/
def RationalRelaxed (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ)
    (A : Set (HeightOneSpectrum (𝓞 ℚ))) : Prop :=
  ∃ x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p), x ≠ 0 ∧ IsSelmerAway W p A x

/-- A single residual witness suffices for all supports containing its
exceptional primes, at every level at which the primes are admissible. -/
theorem visible_of_residual {w : Finset P} {A : Set (HeightOneSpectrum (𝓞 ℚ))}
    (sub : A ⊆ (w.image (fun i => i.1.v) : Finset _))
    (rel : RationalRelaxed W p A) : VisibleSupport pts h2 hρ w := by
  have aux : ∃ x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff (p^1)),
      x ≠ 0 ∧ IsSelmerAway W (p^1) A x := by rw [pow_one]; exact rel
  obtain ⟨x,ne,hx⟩ := aux
  have le : 1 ≤ m+1 := Nat.succ_pos m
  refine visible_of_rational pts h2 hρ (x := h1PowIncl (p := p) W le x)
    (fun e => ne (h1PowIncl_injective_of_torsion_eq_zero W le (no_rational_torsion W h2 hρ)
      (e.trans (map_zero _).symm))) ?_
  intro v hv
  have hz := hx v (fun h => hv (Set.image_mono sub h))
  unfold toPointH1 at hz ⊢
  rwa [toPointH1_h1PowIncl W le x]

end TauTrack.Corners.InertTwists
