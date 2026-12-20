/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.BlockedShadow

/-!
# Every replacement would drop below the peak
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

local notation "H" => UpperH K W p m
variable {F : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {t i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m}
theorem blocked_replacements (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {i : P} (mi : MaxThrough pts h2 hρ {i})
    (lt : d < b) (kill : ∀ x, StrictAt σ {i} (-1) x → p^(b-(d+1)) • x = 0)
    {w : Finset P} (ew : Even w.card) (mw : MaxThrough pts h2 hρ w)
    (hw : ordExp p (κ w) = b+1)
    (prior : ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ d+1) :
    (∀ j ∈ w, L j.1 (κ ∅) = 0) ∧
    (∀ r : P, L r.1 (κ ∅) ≠ 0 → ordExp p (L r.1 (κ w)) = b+1) ∧
    (∀ r : P, L r.1 (κ ∅) ≠ 0 → ∀ j ∈ w, ordExp p (κ (insert r (w.erase j))) ≤ b) := by
  have bd (s : Finset P) (hs : s.card ≤ w.card) : BoundedAt d s (κ s) :=
    record_bounded pts h2 hρ (fun t ht => prior t (ht.trans_le hs))
  have silent (s : Finset P) (hs : s.card = w.card) (es : ordExp p (κ s) = b+1)
      (j : P) (hj : j ∈ s) : L j.1 (κ ∅) = 0 := by
    by_contra nd
    obtain ⟨a,ha⟩ := blocked_shadow pts h2 hρ hB hv he hz ez mi lt kill
      (by rwa [hs] : Even s.card) (bd s hs.le) es.le
    have hpj := bd s hs.le j hj
    have zloc : p^b • L j.1 (κ s) = 0 :=
      (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := m+1) _) _).mpr ((ordExp_le_of_pow_nsmul hpj).trans lt)
    have hb := (bottom_residual pts h2 hρ he).1.2.1
    rw [pow_one] at hb
    have ord := addOrderOf_eq_prime (show p • L j.1 (κ ∅) = 0 by
      rw [← map_nsmul,hb,map_zero]) nd
    rw [← map_nsmul,ha,map_zsmul,← addOrderOf_dvd_iff_zsmul_eq_zero,ord] at zloc
    have nz := (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) (κ s)) b).not.mpr (by omega)
    apply nz
    rw [ha,← addOrderOf_dvd_iff_zsmul_eq_zero,
      addOrderOf_eq_prime hb (bottom_residual pts h2 hρ he).2]
    exact zloc
  refine ⟨silent w rfl hw,?_,?_⟩
  · intro r hr
    obtain ⟨a,ha⟩ := blocked_shadow pts h2 hρ hB hv he hz ez mi lt kill ew (bd _ le_rfl) hw.le
    have hb := (bottom_residual pts h2 hρ he).1.2.1
    rw [pow_one] at hb
    have ord := addOrderOf_eq_prime (show p • L r.1 (κ ∅) = 0 by
      rw [← map_nsmul,hb,map_zero]) hr
    refine le_antisymm ((local_le_global r _).trans hw.le) (Nat.lt_of_not_ge fun le => ?_)
    have hl := (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr le
    rw [← map_nsmul,ha,map_zsmul,← addOrderOf_dvd_iff_zsmul_eq_zero,ord] at hl
    have nz := (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) (κ w)) b).not.mpr (by omega)
    apply nz
    rw [ha,← addOrderOf_dvd_iff_zsmul_eq_zero,
      addOrderOf_eq_prime hb (bottom_residual pts h2 hρ he).2]
    exact hl
  intro r hr j hj
  by_contra! lt
  have hrw : r ∉ w := fun a => hr (silent w rfl hw r a)
  have hc : (insert r (w.erase j)).card = w.card := by
    rw [Finset.card_insert_of_notMem (fun a => hrw (Finset.mem_of_mem_erase a)),
      Finset.card_erase_add_one hj]
  exact hr (silent _ hc (le_antisymm ((mw _ hc.le).trans hw.le) lt)
    r (Finset.mem_insert_self _ _))

end TauTrack.Corners.InertTwists
