/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FixedOrder

/-!
# The singletons determine the rational Selmer exponent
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

/-- A uniform upper bound on singleton orders is equivalent to an
annihilator of the entire rational Selmer group. -/
theorem singleton_exponent (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1) (k : ℕ) :
    (∀ i : P, ordExp p (κ {i}) ≤ k+1) ↔
      ∀ s : W.selmerGroup (placeEmb (K := ℚ)) (p^(m+1)), p^k • s = 0 := by
  let f := W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^(m+1))
  constructor
  · intro hs s
    apply Subtype.ext
    apply torsionRes_sepEquiv_injective_pow hK σ W h2 (m+1)
    change f (p^k • s.val) = f 0
    rw [map_nsmul,map_zero,pow_nsmul_eq_zero_iff_ordExp_le
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    by_contra! hk
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
    obtain ⟨i,hi⟩ := singleton_above_fixed pts h2 hρ hB hv he (x := f s.val)
      (fun g _ => galoisConj_torsionRes_sepEquiv σ W _ g s.val)
      (torsionRes_sepEquiv_mem_selmerGroup_pow σ W _ s.2) hb
    have := hs i
    omega
  intro hs i
  have bd : BoundedAt 0 {i} (κ {i}) := by
    intro j hj
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order pts h2 hρ hj).1]
    apply (local_le_global j _).trans
    rw [Finset.mem_singleton.mp hj,Finset.erase_singleton,he]
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have ax := branch_selmer good (ring_away pts h2 hρ hv _) bd
  obtain ⟨s,hs'⟩ := fixed_selmer_lift hK σ W (hp.out.odd_of_ne_two h2).pow hg _ ax
    (by rw [map_nsmul,singleton_fixed pts h2 hρ hg])
  have hz : p^k • s.val = 0 := congrArg Subtype.val (hs s)
  rw [← pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),pow_succ p k,mul_smul]
  rw [pow_one] at hs'
  rw [← hs',← map_nsmul,hz,map_zero]

end TauTrack.Corners.InertTwists
