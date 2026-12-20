/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FrickeTrace

/-!
# The signed genus sum has a canonical half when the ordinary trace is even

Here evenness comes with an invariant half, supplied later by the inert
Hecke relation. We work on the original curve until the last step.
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

def radical : L :=
  ⟨D.α, ringClassFieldOf_le hK (dvd_mul_right q 1) D.mem⟩

def fixes (a : G) : Prop := a.val D.radical = D.radical

omit [IsGalois ℚ K] in
theorem radical_cases (a : G) :
    a.val D.radical = D.radical ∨ a.val D.radical = -D.radical := by
  have he : D.radical^2 = -(q : L) := by
    apply Subtype.ext
    simpa [radical] using D.sq
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, he, map_neg, map_natCast]

omit [IsGalois ℚ K] in
theorem radical_neg : -D.radical ≠ D.radical := by
  intro h
  have h0 : D.radical = 0 := by
    apply (mul_eq_zero.mp (show 2 * D.radical = 0 by linear_combination -h)).resolve_left
    exact two_ne_zero
  have hz : D.α = 0 := congrArg Subtype.val h0
  have hs := D.sq
  rw [hz, zero_pow (by decide)] at hs
  exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)) hs.symm

omit [IsGalois ℚ K] in
theorem fixes_mul (a b : G) : D.fixes (a*b) ↔ (D.fixes a ↔ D.fixes b) := by
  change a.val (b.val D.radical) = D.radical ↔ (_ ↔ _)
  rcases D.radical_cases b with hb|hb <;> rcases D.radical_cases a with ha|ha <;>
    simp [fixes, hb, ha, D.radical_neg]

omit [IsGalois ℚ K] in
theorem moves_artin (h4 : q % 4 = 3) (h2 : N ≠ 2) (hi : ¬ IsSquare (N : ZMod q)) :
    ¬ D.fixes (D.artin (q*1) (D.level_away D.hN1)) := by
  have he := artin_star_cls'_neg hK D.ψ D.H (q*1) (D.level_away D.hN1) h4 h2 hi
    (ringClassFieldOf_le hK (dvd_mul_right q 1) D.mem) D.sq
  exact fun h => D.radical_neg (he.symm.trans h)

def plusSum := HalfOrbit.part D.fixes X
def minusSum := HalfOrbit.other D.fixes X
def halfTrace (k : ℤ) := D.plusSum - k • D.lower

omit [IsGalois ℚ K] in
theorem signed_sum :
    (W⁄K).basePointCoeff D.basePoint = D.d.e (D.plusSum - D.minusSum) := by
  rw [plusSum, minusSum, HalfOrbit.signed]
  refine D.basePoint_genusSum.trans ?_
  congr 1
  rw [genusSum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [apply_ite (abelianGaloisLevel (E⁄K) L).incl, map_neg]
  split <;> rename_i hi
  · rw [ite_eq_left (show D.fixes i from hi)]
    rfl
  · rw [ite_eq_right (show ¬ D.fixes i from hi)]
    rfl

omit [IsGalois ℚ K] in
theorem lower_fixed (a : AbsoluteGaloisGroup K) : a • D.lower = D.lower := by
  let P := cmPoint hK hd D.B D.ψ D.H D.hN1 D.hnd1 1 D.hN1
  obtain ⟨Q,hQ⟩ := exists_basePointCoeff_eq_incl_sum (E⁄K) (ringClassFieldOf K 1) P
  rw [map_sum] at hQ
  change (E⁄K).basePointCoeff Q = D.lower at hQ
  rw [← hQ, smul_basePointCoeff]

omit [IsGalois ℚ K] in
theorem plus_action (a : AbsoluteGaloisGroup K) :
    a • D.plusSum = if a D.α = D.α then D.plusSum else D.minusSum := by
  let b := (abelianGaloisLevel (E⁄K) L).res a
  have he : D.fixes b ↔ a D.α = D.α := by
    unfold fixes
    rw [← Subtype.val_inj]
    exact (congrArg (· = D.α) (AlgEquiv.restrictNormal_commutes a L D.radical)).to_iff
  have ht := HalfOrbit.translate D.fixes D.fixes_mul X (a := b) (fun i => a • X i) (by
    intro i
    unfold orbit cmOrbit
    rw [← GaloisLevel.incl_smul, mul_smul])
  rw [he] at ht
  rw [plusSum, HalfOrbit.part, Finset.smul_sum]
  by_cases hh : a D.α = D.α <;>
    simpa only [HalfOrbit.part, plusSum, minusSum, smul_ite, smul_zero, hh, ↓reduceIte] using ht

omit [IsGalois ℚ K] in
theorem half_descent {k : ℤ} (he : D.plusSum + D.minusSum = (2*k) • D.lower) :
    ∃ P : (W⁄K).toAffine.Point, (W⁄K).basePointCoeff P = D.d.e (D.halfTrace k) ∧
      (2 : ℕ) • P = D.basePoint := by
  rw [mul_smul, two_zsmul] at he
  have ha (a : AbsoluteGaloisGroup K) :
      a • D.halfTrace k = if a D.α = D.α then D.halfTrace k else -D.halfTrace k := by
    rw [halfTrace, smul_sub, D.plus_action, smul_comm a k, D.lower_fixed]
    split
    · rfl
    · rw [show D.minusSum = k • D.lower + k • D.lower - D.plusSum by rw [← he]; abel]
      abel
  have hf : ∃ P : (W⁄K).toAffine.Point, (W⁄K).basePointCoeff P = D.d.e (D.halfTrace k) := by
    apply (W⁄K).mem_H0_pointCoeff_iff.mp
    intro a
    have hb := D.d.action a (D.halfTrace k)
    rw [ha] at hb
    split at hb
    · exact hb.symm
    · rw [map_neg] at hb
      exact neg_injective hb.symm
  obtain ⟨P,hP⟩ := hf
  refine ⟨P,hP,(W⁄K).basePointCoeff_injective ?_⟩
  rw [map_nsmul, hP, D.signed_sum, ← map_nsmul, two_nsmul, halfTrace,
    show D.minusSum = k • D.lower + k • D.lower - D.plusSum by rw [← he]; abel]
  congr 1
  abel

end ReadySource

end TauTrack.Corners.InertTwists
