/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LiftDetect

/-!
# An unramified correction does not affect the old term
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

open private small_lift from TauTrack.Corners.InertTwists.SmallLocal
open private bilinear_zero from TauTrack.Corners.InertTwists.OldPrimes

omit [IsGalois ℚ K] [IsTotallyComplex K] in
theorem lift_term_zero (hb : b ≤ m) (i : P)
    {u v : UpperH K W p b} (hx : h1PowIncl (W⁄K) (Nat.succ_le_succ hb) u = x)
    (part : ∃ e : LocalH1Pow W p (m+1) i.1, p • e = 0 ∧
      L i.1 x - e ∈ unramifiedAtPow W p (m+1) i.1)
    (uv : locAtPow W p (b+1) i.1 v ∈ unramifiedAtPow W p (b+1) i.1)
    (hv : p^b • locAtPow W p (b+1) i.1 v = 0) :
    crossTerm u v i = 0 := by
  obtain ⟨e,ke,ue⟩ := part
  have he := Nat.succ_le_succ hb
  have k : p^(b+1) • e = 0 := by rw [pow_succ p b,mul_smul,ke,smul_zero]
  obtain ⟨a,ha⟩ := small_lift i.1 he k
  have ka : p • a = 0 := by
    apply h1PowIncl_local_injective he i.1
    rw [map_nsmul,ha,ke,map_zero]
  have un : locAtPow W p (b+1) i.1 u - a ∈ unramifiedAtPow W p (b+1) i.1 := by
    apply (h1PowIncl_local_mem_unramified_iff he i.1 _).mpr
    rw [map_sub,ha,← lower_loc hb hx]
    exact ue
  have van := bilinear_zero (b := b) (localPairingAtPow W p (b+1) i.1) ka
    (small_local_divisible (M := b) (i.1.ofLe he) rfl hv)
  let := HeightOneSpectrum.finitePadicExtension i.1.w
  let q := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) i.1.w)
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hn : ¬ (q : ℕ) ∣ p^(b+1) := fun hd => i.1.isKolyvagin.not_dvd (q.2.dvd_of_dvd_pow hd)
  have orth : localPairingAtPow W p (b+1) i.1
      (locAtPow W p (b+1) i.1 u - a) (locAtPow W p (b+1) i.1 v) = 0 :=
    localPairing_eq_zero_of_mem_unramified ((W⁄K)⁄(i.1.w.adicCompletion K)) q hn
      (Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)).isUnit un uv
  rwa [map_sub,LinearMap.sub_apply,van,sub_zero] at orth

end TauTrack.Corners.InertTwists
