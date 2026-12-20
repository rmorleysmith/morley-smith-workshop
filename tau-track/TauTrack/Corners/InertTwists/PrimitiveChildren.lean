/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.BoundedShadow
public import TauTrack.Corners.InertTwists.SilentSingletons

/-!
# What failure of the quadratic bound forces on a primitive even support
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

local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

/-- This applies automatically to a primitive pair. For larger
even supports it also asks that smaller sizes have not improved
on the singleton maximum. -/
theorem primitive_children (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {i : P} (mi : MaxThrough pts h2 hρ {i}) (ei : ordExp p (κ {i}) = d+1)
    (short : ¬ p^(m+1+2*m) ∣ Nat.card S)
    {w : Finset P} (ew : Even w.card) (hw : ordExp p (κ w) = m+1)
    (prior : ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ d+1) :
    ResidualChildren pts h2 hρ w m := by
  have bd (s : Finset P) (hs : s.card ≤ w.card) : BoundedAt d s (κ s) := by
    intro j hj
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order pts h2 hρ hj).1]
    exact (local_le_global j _).trans (prior _ ((Finset.card_erase_lt_of_mem hj).trans_le hs))
  have silent (s : Finset P) (hs : s.card = w.card) (es : ordExp p (κ s) = m+1)
      (j : P) (hj : j ∈ s) : L j.1 (κ ∅) = 0 := by
    by_contra nd
    exact short (quadratic_of_detection pts h2 hρ hB hv he hz ez mi ei
      (by rwa [hs] : Even s.card) (bd s hs.le) es hj nd)
  refine residual_children_of_replacement pts h2 hρ hv ew (silent w rfl hw) ?_ ?_
    (fun _ _ => pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)
  · intro r hr
    obtain ⟨a,ha⟩ := bounded_shadow pts h2 hρ hB hv he hz ez mi ei short ew (bd _ le_rfl) hw.le
    have hb := (bottom_residual pts h2 hρ he).1.2.1
    rw [pow_one] at hb
    have ord := addOrderOf_eq_prime (show p • L r.1 (κ ∅) = 0 by
      rw [← map_nsmul,hb,map_zero]) hr
    refine le_antisymm (ordExp_le_zmod (N := m+1) _) (Nat.lt_of_not_ge fun le => ?_)
    have hl := (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr le
    rw [← map_nsmul,ha,map_zsmul,← addOrderOf_dvd_iff_zsmul_eq_zero,ord] at hl
    have nz := (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) (κ w)) m).not.mpr (by omega)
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
  exact hr (silent _ hc (le_antisymm (ordExp_le_zmod (N := m+1) _) lt)
    r (Finset.mem_insert_self _ _))

theorem peak_singleton (hB : B.Finite)
        (he : ordExp p (κ ∅) = 1) :
    ∃ i : P, MaxThrough pts h2 hρ {i} ∧ ∃ d, ordExp p (κ {i}) = d+1 := by
  obtain ⟨s,hc,ms⟩ := exists_level_max (m := m) pts h2 hρ hB 1
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
  exact ⟨i,ms,Nat.exists_eq_succ_of_ne_zero (by have := ms ∅ (by simp); omega)⟩

end TauTrack.Corners.InertTwists
