/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceLine
public import TauTrack.Corners.InertTwists.FixedOrder

/-!
# The first rise inside a prescribed support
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

variable {b k : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)

open private neg_multiple from TauTrack.Corners.InertTwists.ExchangeObstruction

theorem bottom_residual (he : ordExp p (κ ∅) = 1) :
    κ ∅ ∈ negSlice σ W p m 1 ∧ κ ∅ ≠ 0 := by
  have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ ∅)
  refine ⟨⟨?_,(pow_nsmul_eq_zero_iff_ordExp_le hk 1).mpr he.le,
    fun _ hg => bottom_sign pts h2 hρ hg m⟩,
    (ordExp_eq_zero_iff hk).not.mp (by rw [he]; decide)⟩
  unfold ringClassKappa
  dsimp only
  rw [HeegnerSystem.kappa_empty_eq_kummerMap _ _ _
    (deepHeegnerSystem_basePointCoeff_yK hK hd h2 (Nat.succ_pos m) pts)]
  exact (W⁄K).kummerMap_mem_selmerGroup _ _ _

/-- A first rise relative only to inclusion. No global record is required. -/
theorem support_rise (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1))
    {w : Finset P} (hw : ordExp p (κ w) = b+1) (hb : 0 < b)
    (low : ∀ t ⊂ w, ordExp p (κ t) ≤ 1) :
    Even w.card ∧ ∀ i ∈ w, L i.1 (κ ∅) = 0 := by
  have bd : BoundedAt (b-1) w (κ w) := by
    intro i hi
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order pts h2 hρ hi).1]
    exact (local_le_global i _).trans ((low _ (Finset.erase_ssubset hi)).trans (by omega))
  have ax := branch_selmer good (ring_away pts h2 hρ hv _) bd
  rw [Nat.sub_add_cancel hb] at ax
  have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ w)
  have nx := (pow_nsmul_eq_zero_iff_ordExp_le hk b).not.mpr (by omega)
  rcases Nat.even_or_odd w.card with ew | ow
  · have hx : p^b • κ w ∈ negSlice σ W p m 1 := by
      refine ⟨ax,?_,fun g hg => ?_⟩
      · rw [← mul_smul,← pow_add,Nat.add_comm 1 b]
        exact (pow_nsmul_eq_zero_iff_ordExp_le hk _).mpr hw.le
      rw [map_nsmul,even_sign pts h2 hρ hg ew,neg_multiple]
    obtain ⟨a,ha⟩ := negative_span small hx nx (bottom_residual pts h2 hρ he).1
    refine ⟨ew,fun i hi => ?_⟩
    have hz := bd i hi
    rw [Nat.sub_add_cancel hb] at hz
    rw [ha,map_zsmul,map_nsmul,hz,smul_zero]
  exact (nx (fixed_zero_of_flat pts h2 hρ hB hv he flat ax
    (fun _ hg => by rw [map_nsmul,odd_fixed pts h2 hρ hg ow]))).elim

end TauTrack.Corners.InertTwists
