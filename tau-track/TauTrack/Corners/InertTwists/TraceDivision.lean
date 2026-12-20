/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceIndex

/-!
# Odd division on the actual point

The free coordinates detect odd divisibility over K because the residual
image rules out odd torsion there. This step does not divide the points
of a Heegner system compatibly, only the individual bottom sums.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open WeierstrassCurve.Affine TauTrack.KolyvaginDeep

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  {A : ℤ}
  (D : ReadySource hK hd N q E W)

omit [IsTotallyComplex K] [IsGalois ℚ K] [Fact q.Prime] in
private theorem divide_torsion (h : LocalFamily q W A) (hK : Module.finrank ℚ K = 2)
    {m : ℤ} (hm : Odd m.natAbs) {T : (W⁄K).toAffine.Point} (ht : IsOfFinAddOrder T) :
    ∃ P, m • P = T := by
  have hc : IsCoprime m (addOrderOf T : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    apply Nat.coprime_of_dvd
    intro p hp hpm hpt
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)
    let : Fact p.Prime := ⟨hp⟩
    have he : (addOrderOf T / p) • T = 0 := by
      apply torsion_over_K_eq_zero hK h2 (h.image p h2)
      rw [← mul_smul, Nat.mul_div_cancel' hpt, addOrderOf_nsmul_eq_zero]
    have hdv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
    exact (Nat.not_le.mpr (Nat.div_lt_self ht.addOrderOf_pos hp.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd ht.addOrderOf_pos hpt) hp.pos) hdv)
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨a • T, ?_⟩
  have he := congrArg (fun z : ℤ => z • T) hab
  rw [add_smul, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, addOrderOf_nsmul_eq_zero,
    smul_zero, add_zero, one_smul] at he
  rwa [smul_comm]

omit [IsTotallyComplex K] [IsGalois ℚ K] [Fact q.Prime] in
theorem LocalFamily.odd_division (h : LocalFamily q W A) (hK : Module.finrank ℚ K = 2)
    {m : ℤ} (hm : Odd m.natAbs) (y : (W⁄K).toAffine.Point) :
    (∃ P, m • P = y) ↔ ∀ φ : (W⁄K).toAffine.Point →+ ℤ, m ∣ φ y := by
  constructor
  · rintro ⟨P,rfl⟩ φ
    exact ⟨φ P, by rw [map_zsmul, smul_eq_mul]⟩
  intro hdv
  let F := (W⁄K).toAffine
  let T := Submodule.torsion ℤ F.Point
  let b := Module.finBasis ℤ (PointModTorsion F)
  choose u hu using fun i => hdv ((b.coord i).comp T.mkQ).toAddMonoidHom
  obtain ⟨P,hP⟩ := T.mkQ_surjective (∑ i, u i • b i)
  have ht : y - m • P ∈ T.toAddSubgroup := by
    apply (Submodule.Quotient.mk_eq_zero T).mp
    change T.mkQ (y - m • P) = 0
    rw [map_sub, map_zsmul T.mkQ, hP, sub_eq_zero, Finset.smul_sum]
    conv_lhs => rw [← b.sum_repr (T.mkQ y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_smul]
    exact congrArg (fun z : ℤ => z • b i) (hu i)
  rw [show T.toAddSubgroup = AddCommGroup.torsion F.Point from Submodule.torsion_int] at ht
  obtain ⟨Q,hQ⟩ := divide_torsion h hK hm (T := y - m • P) ht
  exact ⟨Q + P, by rw [smul_add, hQ, sub_add_cancel]⟩

theorem ReadySource.height_division (h : LocalFamily q W A) (hc : D.Complete)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) {m : ℤ} (hm : Odd m.natAbs) :
    (∃ P, m • P = D.basePoint) ↔ ∃ z : ℤ, D.heightRatio = (m : ℝ)^2 * (z : ℝ)^2 := by
  obtain ⟨φ,he,hφ⟩ := D.height_index h hc hu
  rw [h.odd_division hK hm, he]
  constructor
  · intro hdv
    obtain ⟨z,hz⟩ := hdv φ
    exact ⟨z,by rw [hz, Int.cast_mul, mul_pow]⟩
  · rintro ⟨z,hz⟩ ψ
    have hdv : m^2 ∣ (φ D.basePoint)^2 := ⟨z^2, by exact_mod_cast hz⟩
    exact dvd_trans ((IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdv) (hφ ψ)

end TauTrack.Corners.InertTwists
