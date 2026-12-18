/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.BlockedShadow
import TauTrack.Corners.InertTwists.ExchangeObstruction

/-!
# The divided trace at a bottom detector
-/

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
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 100000

local notation "L" => locAtPow W p (m+1)

local notation "H" => UpperH K W p m
local notation "G" => strictGroup σ (∅ : Finset P) 1
local notation "M₀" => peak (m := m) pts h2 hρ
variable {s t w : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m} {u e : ℕ}


open private restrict_away from TauTrack.Corners.InertTwists.ExchangeObstruction

/-- A negative derivative already small at every other support prime
must be small at a detector too. The divided trace tests its singular part. -/
theorem last_detector (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (hz : StrictAt σ (∅ : Finset P) (-1) z) (ez : p^m • z = κ ∅)
    (ew : Even w.card) (hr : r ∈ w) (det : L r.1 (κ ∅) ≠ 0)
    (bd : ∀ j ∈ w, j ≠ r → p^k • L j.1 (κ w) = 0) :
    p^k • L r.1 (κ w) = 0 := by
  have full : ordExp p (L r.1 z) = m+1 := by
    rw [← ez,map_nsmul] at det
    have lt := (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) (L r.1 z)) m).not.mp det
    exact le_antisymm (ordExp_le_zmod (N := m+1) _) (Nat.lt_of_not_ge lt)
  let v := p^k • κ w
  have av : AwayAt (insert r (∅ : Finset P)) v := by
    apply restrict_away good ((ring_away pts h2 hρ hv w).mono (Finset.Subset.refl _) (p^k))
    intro j hj ne
    rw [map_nsmul,bd j hj (by simpa using ne)]
  have az : AwayAt (∅ : Finset P) z := by
    have mem := hz.1
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at mem
    exact fun t _ => mem t
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have fv : galoisConj ℚ K σ W (p^(m+1)) g v = (-1 : ℤ) • v := by
    unfold v
    rw [map_nsmul,signed_derivative pts h2 hρ hg (show AtSign w (-1) from .inl ⟨ew,rfl⟩),
      smul_comm]
  rw [← unramified_iff_zero pts h2 hρ hr k,← map_nsmul]
  by_contra hn
  obtain ⟨j,hj,-⟩ := rise_local hK h2 hρ hg le_rfl (Finset.notMem_empty r)
    (good _ r.2) (by decide : (-1 : ℤ)*(-1)=1)
    (ordExp_le_zmod (p := p) (N := m+1) z) (ordExp_le_zmod (p := p) (N := m+1) v)
    (hz.2.1 g hg) fv az av (by intro j hj; simp at hj : BoundedAt 0 ∅ z) full
    (by rw [pow_zero,one_smul]; exact hn)
  exact Finset.notMem_empty j hj

/-- A sufficiently large negative derivative whose readings are all
small is seen at full order by every bottom detector. -/
theorem negative_detected (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅) (mi : MaxThrough pts h2 hρ {i})
    (kill : ∀ v, StrictAt σ {i} (-1) v → p^e • v = 0)
    (ew : Even w.card) (bd : BoundedAt d w (κ w))
    (large : d+1+e ≤ b) (ord : ordExp p (κ w) = b+1)
    (det : L r.1 (κ ∅) ≠ 0) : ordExp p (L r.1 (κ w)) = b+1 := by
  have more (v) (hv' : StrictAt σ {i} (-1) v) : p^(b-(d+1)) • v = 0 := by
    apply (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr
    exact (ordExp_le_of_pow_nsmul (kill v hv')).trans (by omega)
  obtain ⟨a,ha⟩ := blocked_shadow pts h2 hρ hB hv he hz ez mi
    (by omega : d < b) more ew bd ord.le
  have hb := (bottom_residual pts h2 hρ he).1.2.1
  rw [pow_one] at hb
  have localOrd := addOrderOf_eq_prime (show p • L r.1 (κ ∅) = 0 by
    rw [← map_nsmul,hb,map_zero]) det
  refine le_antisymm ((local_le_global r _).trans ord.le) (Nat.lt_of_not_ge fun le => ?_)
  have hl := (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _) _).mpr le
  rw [← map_nsmul,ha,map_zsmul,← addOrderOf_dvd_iff_zsmul_eq_zero,localOrd] at hl
  have nz := (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) (κ w)) b).not.mpr (by omega)
  apply nz
  rw [ha,← addOrderOf_dvd_iff_zsmul_eq_zero,
    addOrderOf_eq_prime hb (bottom_residual pts h2 hρ he).2]
  exact hl

end TauTrack.Corners.InertTwists
