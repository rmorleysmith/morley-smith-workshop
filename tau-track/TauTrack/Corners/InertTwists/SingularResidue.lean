/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LocalTraceLine

/-!
# The residual singular line for one conjugation sign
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

set_option maxHeartbeats 1800000

/-- Use the local Tate pairing with a generator of the unramified
line to compare two singular classes. Only the second class needs
to be nonzero in the quotient. -/
theorem singular_residue {p m : ℕ} [hp : Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod (p^(m+1))) V]
    {F : V →ₗ[ZMod (p^(m+1))] V →ₗ[ZMod (p^(m+1))] ZMod (p^(m+1))}
    {τ : V →ₗ[ZMod (p^(m+1))] V} {U : Submodule (ZMod (p^(m+1))) V}
    (lag : LagrangianInvolutionDeep p (m+1) F τ U)
    {δ : ZMod (p^(m+1))} (hd : δ * δ = 1) {x y : V}
    (fx : τ x = δ • x) (fy : τ y = δ • y)
    (kx : p • x = 0) (ky : p • y = 0) (hy : y ∉ U) :
    ∃ c : ℤ, x - c • y ∈ U := by
  obtain ⟨u,hu,fu,ou,-⟩ := lag.cyclic_eigen δ hd
  have detect (v : V) (fv : τ v = δ • v) (h : F u v = 0) : v ∈ U := by
    have le := lag.ordExp_le_singDiv_of_pairing_eq_zero hd hu fu fv h
    rw [ou] at le
    change m+1 ≤ m+1 - singOrd p U v at le
    have H := (pow_nsmul_mem_iff_singOrd_le (p := p) (N := m+1) U v 0).mpr (by omega)
    simpa only [pow_zero,one_smul] using H
  have span (v : ZMod (p^(m+1))) : ∃ a : ℕ, v = a • (1 : ZMod (p^(m+1))) :=
    ⟨v.val,by rw [Nat.smul_one_eq_cast,ZMod.natCast_zmod_val]⟩
  obtain ⟨c,hc⟩ := cyclic_residue (p := p) (m := m) (ZMod.addOrderOf_one _)
    (span (F u y)) (by rw [← map_nsmul,ky,map_zero]) (fun h => hy (detect y fy h))
    (span (F u x)) (by rw [← map_nsmul,kx,map_zero])
  refine ⟨c,detect _ ?_ ?_⟩
  · rw [map_sub,map_zsmul,fx,fy,smul_sub,smul_comm δ]
  rw [map_sub,map_zsmul,hc,sub_self]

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


open private local_signed from TauTrack.Corners.InertTwists.SignedRise

include hK in
omit [IsTotallyComplex K] in
theorem local_fixed_residue (h2 : p ≠ 2) (r : P)
    {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    {x y : UpperH K W p m} (fx : galoisConj ℚ K σ W (p^(m+1)) g x = x)
    (fy : galoisConj ℚ K σ W (p^(m+1)) g y = y)
    (kx : p • x = 0) (ky : p • y = 0) (hy : L r.1 y ∉ unramifiedAtPow W p (m+1) r.1) :
    ∃ c : ℤ, L r.1 (x - c • y) ∈ unramifiedAtPow W p (m+1) r.1 := by
  have lag := lagrangianInvolutionDeep_at_kolyvaginPlacePow (M := m+1) (N := m+1)
    h2 (Nat.succ_pos m) le_rfl r.1
  obtain ⟨c,hc⟩ := singular_residue lag (δ := ((1 : ℤ) : ZMod (p^(m+1)))) (by simp)
    (local_signed (b := m) (δ := 1) (x := x) hK hg r (by rw [one_zsmul,fx]))
    (local_signed (b := m) (δ := 1) (x := y) hK hg r (by rw [one_zsmul,fy]))
    (by rw [← map_nsmul,kx,map_zero]) (by rw [← map_nsmul,ky,map_zero]) hy
  exact ⟨c,by rw [map_sub,map_zsmul]; exact hc⟩

end TauTrack.Corners.InertTwists
