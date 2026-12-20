/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LocalTraceLine
public import TauTrack.Corners.InertTwists.StrictGain

/-!
# The negative size bound as a one-prime condition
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

/-- If i detects the bottom, the negative p-layer is small exactly
when no nonzero negative Selmer class vanishes at i. -/
theorem negative_strict_iff (he : ordExp p (κ ∅) = 1)
    {i : P} (hi : L i.1 (κ ∅) ≠ 0) :
    (¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) ↔
    ∀ x, StrictAt σ {i} (-1) x → x = 0 := by
  obtain ⟨hz,nz⟩ := bottom_residual pts h2 hρ he
  have kz : p • κ ∅ = 0 := by simpa only [pow_one] using hz.2.1
  constructor
  · intro small x hx
    by_contra nx
    have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ((ordExp_eq_zero_iff hk).not.mpr nx)
    have hy : x ∈ negSlice σ W p m (m+1) :=
      ⟨hx.1,hk,fun g hg => by rw [hx.2.1 g hg,neg_one_zsmul]⟩
    have hz' : κ ∅ ∈ negSlice σ W p m (m+1) :=
      ⟨hz.1,pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _,hz.2.2⟩
    obtain ⟨c,hc⟩ := negative_layer small hy hb hz'
      ((pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := m+1) _) _).mpr (he.le.trans (Nat.succ_pos b)))
    exact hi (by rw [hc,map_zsmul,hx.2.2 i (Finset.mem_singleton_self i),smul_zero])
  intro kill
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hline : negSlice σ W p m 1 = AddSubgroup.zmultiples (κ ∅) := by
    refine le_antisymm ?_ (AddSubgroup.zmultiples_le_of_mem hz)
    intro y hy
    obtain ⟨c,hc⟩ := local_negative_span (hK := hK) h2 i (good _ i.2) hg hz hi hy
    have h := (negSlice σ W p m 1).sub_mem hy ((negSlice σ W p m 1).zsmul_mem hz c)
    have hs : StrictAt σ {i} (-1) (y - c • κ ∅) := by
      refine ⟨h.1,fun a ha => by rw [neg_one_zsmul,h.2.2 a ha],fun j hj => ?_⟩
      rw [Finset.mem_singleton.mp hj,map_sub,map_zsmul,hc,sub_self]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨c,(sub_eq_zero.mp (kill _ hs)).symm⟩
  rw [hline,Nat.card_zmultiples,addOrderOf_eq_prime kz nz]
  exact fun h => (Nat.not_succ_le_self 1)
    ((Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (show p^2 ∣ p^1 by rwa [pow_one]))

end TauTrack.Corners.InertTwists
