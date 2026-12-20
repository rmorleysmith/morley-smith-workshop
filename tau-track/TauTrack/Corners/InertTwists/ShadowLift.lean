/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SilentLift

/-!
# The last layer of a derivative supplies a singular lift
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

open private restrict_away from TauTrack.Corners.InertTwists.ExchangeObstruction

/-- A failed exchange at every old prime clears all the old localizations
of this multiple, without requiring the multiple to be globally killed by p. -/
theorem shadow_lift (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w : Finset P} (ht : t ∈ w) (ew : Even w.card)
    (hr : r ∉ w) (er : ordExp p (L r.1 (κ w)) = b+1)
    (swap : ∀ j ∈ w, ordExp p (κ (insert r (w.erase j))) ≤ b) :
    ∃ y, SilentLift σ t ∅ r y ∧ p • L r.1 y = 0 := by
  let y := p^b • κ (insert r w)
  have old (j : P) (hj : j ∈ w) : L j.1 y = 0 := by
    have hjr : j ≠ r := fun eq => hr (eq ▸ hj)
    have hj' : j ∈ insert r w := Finset.mem_insert_of_mem hj
    unfold y
    rw [map_nsmul,pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order pts h2 hρ hj').1,Finset.erase_insert_of_ne hjr.symm]
    exact (local_le_global j _).trans (swap j hj)
  have ay : AwayAt {r} y := by
    apply restrict_away good ((ring_away pts h2 hρ hv (insert r w)).mono (Finset.Subset.refl _) (p^b))
    intro j hj h
    exact old _ ((Finset.mem_insert.mp hj).resolve_left (by simpa using h))
  have fy : FixedReading σ y := by
    intro g hg
    unfold y
    rw [map_nsmul,one_zsmul,odd_fixed pts h2 hρ hg (by
      rw [Finset.card_insert_of_notMem hr]; exact ew.add_odd (by decide : Odd 1))]
  have ky : p • L r.1 y = 0 := by
    unfold y
    rw [map_nsmul,← mul_smul,← pow_succ',pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),
      (edge_order pts h2 hρ (Finset.mem_insert_self r w)).1,Finset.erase_insert hr,er]
  have strict : StrictAt σ (∅ : Finset P) 1 (p • y) := by
    have hy : BoundedAt 0 {r} y := by
      intro a ha
      rw [Finset.mem_singleton.mp ha,Nat.zero_add,pow_one]; exact ky
    refine ⟨by simpa only [Nat.zero_add,pow_one] using branch_selmer good ay hy,?_,by simp⟩
    intro g hg
    rw [map_nsmul,fy g hg,one_zsmul,one_zsmul]
  have sing : L r.1 y ∉ unramifiedAtPow W p (m+1) r.1 := by
    unfold y
    rw [map_nsmul]
    exact (grow_singular pts h2 hρ hr).2 b er
  exact ⟨y,⟨fy,ay,old t ht,strict,⟨_,ky,by rw [sub_self]; exact Submodule.zero_mem _⟩,sing⟩,ky⟩

end TauTrack.Corners.InertTwists
