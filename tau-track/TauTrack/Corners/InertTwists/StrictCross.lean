/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictGain

/-!
# Reciprocity forces the reverse reading between two children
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

/-- At a positive gain, the balancing site is unique. All original
sites have order at most the parent order on *both* children. -/
theorem strict_reverse
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (es : ordExp p (κ s) = k+1)
    (ms : MaxThrough pts h2 hρ s)
    {i r : P} (hi : i ∉ s) (hr : r ∉ insert i s)
    (er : ordExp p (L r.1 (κ s)) = k+1)
    (oi : ordExp p (κ (insert i s)) ≤ k+1+(b+1))
    (or' : ordExp p (κ (insert r s)) ≤ k+1+(b+1))
    (ei : ordExp p (L r.1 (p^(k+1) • κ (insert i s))) = b+1) :
    ordExp p (L i.1 (p^(k+1) • κ (insert r s))) = b+1 := by
  have hrs : r ∉ s := fun h => hr (Finset.mem_insert_of_mem h)
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hd : -δ * -δ = 1 := by rcases fs with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> decide
  rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _)] at ei ⊢
  have full : ordExp p (L r.1 (κ (insert i s))) = (k+1+b)+1 := by omega
  have sub : insert r s ⊆ insert r (insert i s) :=
    Finset.insert_subset_insert r (Finset.subset_insert _ _)
  have ay := (ring_away pts h2 hρ hv _).mono sub 1
  rw [one_smul] at ay
  obtain ⟨j,hj,-,hj'⟩ := rise_local hK h2 hρ hg (local_order_le r.1 full) hr
    (good _ r.2) hd oi or' (signed_derivative pts h2 hρ hg (fs.insert hi))
    (signed_derivative pts h2 hρ hg (fs.insert hrs)) (ring_away pts h2 hρ hv _) ay
    (bounded_through pts h2 hρ ms es (Finset.card_insert_le _ _)) full
    ((grow_singular pts h2 hρ hrs).2 k er)
  rcases Finset.mem_insert.mp hj with rfl | hj
  · have := (local_le_global j _).trans or'
    omega
  have hz := bounded_through pts h2 hρ ms es (t := insert r s) (Finset.card_insert_le _ _)
    j (Finset.mem_insert_of_mem hj)
  have := ordExp_le_of_pow_nsmul hz
  omega

end TauTrack.Corners.InertTwists
