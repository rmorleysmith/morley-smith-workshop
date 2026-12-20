/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceShortfall

/-!
# A numerical shortfall forces bounded negative records onto the trace line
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

/-- The only possible last residue of an even derivative with
small boundary is the bottom line, unless both signs together
already supply the desired count. -/
theorem bounded_shadow (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {i : P} (mi : MaxThrough pts h2 hρ {i}) (ei : ordExp p (κ {i}) = d+1)
    (short : ¬ p^(m+1+2*k) ∣ Nat.card S)
    {w : Finset P} (ew : Even w.card) (bound : BoundedAt d w (κ w))
    (cap : ordExp p (κ w) ≤ k+1) :
    ∃ a : ℤ, p^k • κ w = a • κ ∅ := by
  obtain ⟨lt,line⟩ := shortfall_line pts h2 hρ hB hv he hz ez mi ei short
  have hx : StrictAt σ (∅ : Finset P) (-1) (p^(d+1) • κ w) := by
    refine ⟨branch_selmer good (ring_away pts h2 hρ hv _) bound,fun g hg => ?_,by simp⟩
    rw [map_nsmul,signed_derivative pts h2 hρ hg (show AtSign w (-1) from .inl ⟨ew,rfl⟩),
      smul_comm]
  have mem := line _ hx
  rw [← mul_smul,← pow_add,Nat.sub_add_cancel lt] at mem
  obtain ⟨c,hc⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
  have sp : ∃ a : ℕ, p^k • κ w = a • z := by
    refine ⟨(c : ZMod (p^(m+1))).val,?_⟩
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p^(m+1))) _ z,ZMod.natCast_zmod_val,
      Int.cast_smul_eq_zsmul,hc]
  have zk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) z
  have zo : addOrderOf z = p^(m+1) := by
    rw [addOrderOf_eq_pow_ordExp zk,le_antisymm (ordExp_le_zmod (N := m+1) _)
      ((trace_full pts h2 hρ hB hv he ez mi).ge.trans (local_le_global i z))]
  have bot : addOrderOf (κ ∅) = p^1 := by
    rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),he]
  have ky : p^1 • p^k • κ w = 0 := by
    rw [← mul_smul,← pow_add,Nat.add_comm 1 k]
    exact (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr cap
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (cyclic_layer (p := p) zo (Nat.succ_pos m) ⟨p^m,ez.symm⟩ bot sp ky)
  exact ⟨a,ha.symm⟩

/-- Any one place seeing the bottom can certify the count.
The support can have arbitrary even size. -/
theorem quadratic_of_detection (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {i : P} (mi : MaxThrough pts h2 hρ {i}) (ei : ordExp p (κ {i}) = d+1)
    {w : Finset P} (ew : Even w.card) (bound : BoundedAt d w (κ w))
    (hw : ordExp p (κ w) = k+1) {j : P} (hj : j ∈ w) (det : L j.1 (κ ∅) ≠ 0) :
    p^(m+1+2*k) ∣ Nat.card S := by
  by_contra short
  have lt := (shortfall_line pts h2 hρ hB hv he hz ez mi ei short).1
  obtain ⟨a,ha⟩ := bounded_shadow pts h2 hρ hB hv he hz ez mi ei short ew bound hw.le
  have nz := (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) (κ w)) k).not.mpr (by omega)
  have hl : L j.1 (p^k • κ w) = 0 := by
    rw [map_nsmul,pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _)]
    exact (ordExp_le_of_pow_nsmul (bound j hj)).trans lt
  have hb := (bottom_residual pts h2 hρ he).1.2.1
  rw [pow_one] at hb
  have ord := addOrderOf_eq_prime (show p • L j.1 (κ ∅) = 0 by
    rw [← map_nsmul,hb,map_zero]) det
  rw [ha,map_zsmul,← addOrderOf_dvd_iff_zsmul_eq_zero,ord] at hl
  apply nz
  rw [ha,← addOrderOf_dvd_iff_zsmul_eq_zero,
    addOrderOf_eq_prime hb (bottom_residual pts h2 hρ he).2]
  exact hl

end TauTrack.Corners.InertTwists
