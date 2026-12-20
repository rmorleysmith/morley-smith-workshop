/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.InertTrace
public import TauTrack.Corners.InertTwists.TraceTwo
public import TauTrack.Corners.InertTwists.TraceInertia

/-!
# The Fricke translation obstructs torsion of the half trace

The exact defect is h·(q+1−a_q)/2 times the rational cusp point.
If the half trace were torsion, inertia would kill its double. On the
original curve the resulting two-torsion is fixed by conjugation.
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

theorem half_defect (hw : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (h4 : q % 4 = 3) (h2 : N ≠ 2) (hi : ¬ IsSquare (N : ZMod q))
    {T : E.toAffine.Point} (hc : D.B.atCusp T)
    {k : ℤ} (he : D.plusSum + D.minusSum = (2*k) • D.lower)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) :
    D.reflection σ (D.halfTrace k) - D.halfTrace k =
      cuspLift E K 1 (((((q : ℤ)+1)/2-k) * (Nat.card (ClassGal K 1) : ℤ)) • T) := by
  let n := HalfOrbit.part D.fixes (fun _ => (1 : ℕ))
  have hr : D.reflection σ D.plusSum = -D.minusSum + (n : ℤ) • cuspLift E K 1 T := by
    rw [Nat.cast_smul_eq_nsmul]
    exact HalfOrbit.reflect D.fixes D.fixes_mul X (D.reflection σ)
      (D.moves_artin h4 h2 hi) (D.reflect_orbit hc σ _ _)
  have hn : (n : ℤ) = ((q : ℤ)+1)/2 * (Nat.card (ClassGal K 1) : ℤ) := by
    have H : 2 * (n : ℤ) = ((q : ℤ)+1) * (Nat.card (ClassGal K 1) : ℤ) := by
      exact_mod_cast D.count_half hw h4 h2 hi
    have hq : (q : ℤ)+1 = 2 * (((q : ℤ)+1)/2) := by omega
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
    rw [H, ← mul_assoc, ← hq]
  rw [halfTrace, HalfOrbit.defect _ _ _ _ _ _ _ _ he hr (D.reflect_lower hc σ),
    hn, map_zsmul, sub_mul]

theorem infinite_of_defect (h : LocalFamily q W A) (htwo : TwoFixed E)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (hq2 : q ≠ 2)
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {U : (E⁄K).PointCoeff}
    (hp : ∃ P : (W⁄K).toAffine.Point, (W⁄K).basePointCoeff P = D.d.e U ∧
      (2 : ℕ) • P = D.basePoint)
    (hn : D.reflection σ U - U ≠ 0) : ¬ IsOfFinAddOrder D.basePoint := by
  rintro hy
  obtain ⟨P,hP,hdbl⟩ := hp
  obtain ⟨m,hm,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
  have hf : IsOfFinAddOrder P := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m * 2, by omega, by rw [mul_smul, hdbl, he]⟩
  have hU : (2 : ℕ) • U = 0 := by
    apply D.d.e.injective
    rw [map_nsmul, ← hP, ← map_nsmul, D.torsion_twice h hq2 hu P hf, map_zero, map_zero]
  apply hn
  apply sub_eq_zero.mpr
  apply htwo hK hd.1 σ _ U _ hU
  intro g
  apply D.d.e.injective
  rw [D.d.action, ← hP, smul_basePointCoeff]
  split
  · rfl
  · rw [two_nsmul] at hU
    rw [hP, ← map_neg, (neg_eq_iff_add_eq_zero.mpr hU)]

end ReadySource

end TauTrack.Corners.InertTwists
