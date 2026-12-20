/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RelaxedDescent

/-!
# Transporting witnesses through the rational residual group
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


include hK in
/-- A nonzero fixed class gives a rational residual witness. The
working depth and the quadratic field disappear from the conclusion. -/
theorem residual_of_fixed {C : Set (HeightOneSpectrum (𝓞 K))}
    {A : Set (HeightOneSpectrum (𝓞 ℚ))} (sub : ∀ w ∈ C, w.under (𝓞 ℚ) ∈ A)
    {x : UpperH K W p m} (ne : x ≠ 0) (away : IsSelmerAway (W⁄K) (p^(m+1)) C x)
    (fixed : ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p) : RationalRelaxed W p A := by
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have odd := (hp.out.odd_of_ne_two h2).pow (n := m+1)
  obtain ⟨y,hy⟩ := fixed_torsion_lift hK σ W odd hg x (fixed g hg)
  apply residual_of_relaxed h2 hρ (reflect_away hK σ W odd (x := y) sub (by rwa [hy]))
  exact fun e => ne (by rw [← hy,e,map_zero])

/-- No primitivity assumption on the auxiliary singleton. -/
theorem residual_of_singleton (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {r : P} (ne : κ {r} ≠ 0) : RationalRelaxed W p {r.1.v} := by
  apply residual_of_fixed (hK := hK) (σ := σ) _ ne
    (singleton_away pts h2 hρ hv r) (fun _ hg => singleton_fixed pts h2 hρ hg r) h2 hρ
  rintro w hw
  rw [Set.mem_singleton_iff.mp hw]
  exact HeightOneSpectrum.under_eq_iff_liesOver.mpr r.1.liesOver

/-- Local detection of the auxiliary bottom is sufficient. -/
theorem residual_of_bottom (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {r : P} (det : L r.1 (κ ∅) ≠ 0) : RationalRelaxed W p {r.1.v} := by
  apply residual_of_singleton pts h2 hρ hv
  intro e
  have eq := (edge_order pts h2 hρ (Finset.mem_singleton_self r)).1
  rw [Finset.erase_singleton,e,map_zero,(ordExp_eq_zero_iff
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)).mpr rfl] at eq
  exact det ((ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _)).mp eq.symm)

end TauTrack.Corners.InertTwists
