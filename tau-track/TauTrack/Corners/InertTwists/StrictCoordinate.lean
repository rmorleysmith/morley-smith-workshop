/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictInformation
public import TauTrack.KolyvaginDeep.Structure

/-!
# A cyclic coordinate for each signed localization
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



/- The coordinate construction follows KolyvaginDeep/Structure,
invFactorExp_selmer_eigen_le. Here the full coefficient depth is
retained even when twice the bottom divisibility exceeds it. -/
private theorem cyclic_coordinate {A V : Type*} [AddCommGroup A] [AddCommGroup V]
    {N : ℕ} [Module (ZMod (p^N)) V] (f : A →+ V) {u₀ : V}
    (hu₀ord : ordExp p u₀ = N)
    (hcoeff : ∀ x : A, ∃ c : ZMod (p^N), f x = c • u₀) :
    ∃ g : A →+ ZMod (p^N), ∀ x : A, g x = 0 ↔ f x = 0 := by
  have hu₀_N := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) u₀
  choose g hg using hcoeff
  have hunique : ∀ c₁ c₂ : ZMod (p ^ N), c₁ • u₀ = c₂ • u₀ → c₁ = c₂ := fun c₁ c₂ h ↦ by
    have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
    have hsub : (c₁ - c₂) • u₀ = 0 := by rw [sub_smul, h, sub_self]
    have hval : ((c₁ - c₂).val : ℕ) • u₀ = 0 := by
      rwa [← Nat.cast_smul_eq_nsmul (ZMod (p ^ N)), ZMod.natCast_zmod_val]
    have hdvd : p ^ N ∣ (c₁ - c₂).val := by
      have := addOrderOf_dvd_of_nsmul_eq_zero hval
      rwa [addOrderOf_eq_pow_ordExp hu₀_N, hu₀ord] at this
    have h0 : (c₁ - c₂).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (c₁ - c₂).val_lt
    exact sub_eq_zero.mp (ZMod.val_injective (p ^ N) (by simpa using h0))
  let gHom : A →+ ZMod (p ^ N) :=
    { toFun := g
      map_zero' := hunique _ _ (by rw [zero_smul]; exact (hg 0).symm.trans (map_zero _))
      map_add' := fun a b ↦ hunique _ _ (by
        rw [add_smul, ← hg a, ← hg b, ← map_add]; exact (hg (a + b)).symm) }
  refine ⟨gHom, fun x ↦ ⟨fun h0 ↦ by change g x = 0 at h0; rw [hg x, h0, zero_smul],
    fun h0 ↦ hunique (g x) 0 (by rw [zero_smul, ← hg x, h0])⟩⟩

open private local_signed from TauTrack.Corners.InertTwists.SignedRise

include hK in
theorem strict_coordinate (h2 : p ≠ 2) (i : P) (hi : HasGoodReductionAt W i.1.v)
    {δ : ℤ} (hd : δ * δ = 1) :
    ∃ f : strictGroup σ (∅ : Finset P) δ →+ ZMod (p^(m+1)),
      ∀ x, f x = 0 ↔ L i.1 x.val = 0 := by
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have lag := lagrangianInvolutionDeep_at_kolyvaginPlacePow (M := m+1) (N := m+1)
      h2 (Nat.succ_pos m) le_rfl i.1
  obtain ⟨u,_,_,ho,gen⟩ := lag.cyclic_eigen (δ : ZMod (p^(m+1))) (by rw [← Int.cast_mul,hd,Int.cast_one])
  apply cyclic_coordinate (N := m+1) (p := p) (V := LocalH1Pow W p (m+1) i.1)
    (strictLoc σ (∅ : Finset P) δ i) ho
  intro x
  have hs := x.property.1
  rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at hs
  exact gen (L i.1 x.val) ((condition_iff_unramified i.1 hi x.val).mp (hs _))
    (local_signed (b := m) (δ := δ) (x := x.val) hK hg i (x.property.2.1 g hg))

end TauTrack.Corners.InertTwists
