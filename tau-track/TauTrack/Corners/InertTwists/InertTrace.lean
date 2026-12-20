/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.GenusHalf

/-!
# The first conductor step at an inert twisting prime

Use the ordinary Hecke trace before twisting. Its scalar is a_q. The
number of elements in either half of the upper orbit is h(q+1)/2.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain ComplexConjugate
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open scoped MatrixGroups Manifold
open TauTrack.HeegnerDenom


namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  {A : ℤ}
  (D : ReadySource hK hd N q E W)

local instance (f : ℕ) [NeZero f] : Fintype (ClassGal K f) := classFintype K f

local notation "G" => ClassGal K (q*1)
local notation "L" => ringClassFieldOf K (q*1)
local notation "X" => D.orbit (q*1) (D.level_away D.hN1)

omit [IsTotallyComplex K] [IsGalois ℚ K] in
private theorem inert_place (hw : (Ideal.span {(q : 𝓞 K)}).IsPrime) :
    ∃ w : HeightOneSpectrum (𝓞 K), w.asIdeal = Ideal.span {(q : 𝓞 K)} :=
  ⟨⟨_, hw, by rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero⟩,rfl⟩

omit [IsGalois ℚ K] in
theorem count_half (hw : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (h4 : q % 4 = 3) (h2 : N ≠ 2) (hi : ¬ IsSquare (N : ZMod q)) :
    2 * HalfOrbit.part D.fixes (fun _ => (1 : ℕ)) = (q+1) * Nat.card (ClassGal K 1) := by
  obtain ⟨w,hw'⟩ := inert_place hw
  let l := ringClassFieldOf_le hK (show 1 ∣ q*1 from one_dvd _)
  have hk : Nat.card (abelianGalProj l).ker = q + 1 :=
    (inertKernel hK hd 1 (q*1) q (by simp) (Fact.out : q.Prime).not_dvd_one w hw').1
  rw [HalfOrbit.count D.fixes D.fixes_mul (D.moves_artin h4 h2 hi), ← Nat.card_eq_fintype_card,
    ← hk]
  exact (Subgroup.card_ker_mul_card_of_surjective (abelianGalProj_surjective l)).symm

omit [IsGalois ℚ K] in
theorem trace_at_inert (hw : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (a : ℤ) (hecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (q : ℤ),
      D.B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) =
        a • D.B.pointC τ) :
    D.plusSum + D.minusSum = a • D.lower := by
  obtain ⟨w,hw'⟩ := inert_place hw
  have ht := trace_cmPoint hK hd D.B D.ψ D.H D.hN1 D.hnd1 1 (q*1) q (by simp)
    (Fact.out : q.Prime).not_dvd_one w hw' D.hN1 (D.level_away D.hN1) a hecke
  have hs := absolute_relTrace (E⁄K) (ringClassFieldOf_le hK (show 1 ∣ q*1 from one_dvd _))
    (D.upper 1 D.hN1)
  unfold PrimeSource.upper at hs
  rw [ht] at hs
  simp_rw [smul_comm _ a, ← Finset.smul_sum, map_zsmul] at hs
  rw [plusSum, minusSum, HalfOrbit.total, lower, orbit, orbit]
  simp only [cmOrbit, ← map_sum]
  exact hs.symm

variable {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic]

omit [IsGalois ℚ K] in
theorem trace_at_twist_prime (D : ReadySource hK hd N q (V⁄ℚ) W)
    (hw : (Ideal.span {(q : 𝓞 K)}).IsPrime) :
    D.plusSum + D.minusSum = (V.map (Int.castRingHom (ZMod q))).frobeniusTrace • D.lower := by
  let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨q,(Fact.out : q.Prime)⟩
  have hv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = q :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨q,Fact.out⟩)
  have hn : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ N := by
    rw [hv]; exact fun he => D.hNq (he ▸ dvd_refl _)
  apply D.trace_at_inert hw
  have hh := D.hecke v hn
  simp_rw [TauTrack.HeegnerBridge.Instances.frobeniusTraceAt_baseChange_eq V v (D.good v hn)] at hh
  have hev : Rat.HeightOneSpectrum.primesEquiv v = ⟨q,Fact.out⟩ := Subtype.ext hv
  rw [hev] at hh
  exact hh

end ReadySource

end TauTrack.Corners.InertTwists
