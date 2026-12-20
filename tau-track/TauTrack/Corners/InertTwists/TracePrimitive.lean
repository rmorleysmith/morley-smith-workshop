/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.GenusHalf
public import TauTrack.Corners.InertTwists.TraceInertia
public import TauTrack.Corners.InertTwists.TraceTwo

/-!
# Primitivity at two from the reflected half trace

For a point of W(K), untwist and subtract it from its reflection on E.
This difference vanishes on torsion by rationality of the original
two-torsion over K. It still transforms under the same quadratic
character, by dihedrality. Thus whenever the difference is torsion
it is killed by two. A nonzero torsion difference detects an odd free
coordinate, even when the point group has nontrivial torsion.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open WeierstrassCurve.Affine

namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  {A : ℤ}
  (D : ReadySource hK hd N q E W)

variable (σ : K →ₐ[ℚ] SeparableClosure ℚ)

private def untwistK : (W⁄K).toAffine.Point →+ (E⁄K).PointCoeff :=
  D.d.e.symm.toAddMonoidHom.comp (W⁄K).basePointCoeff

private def reflectDiff : (W⁄K).toAffine.Point →+ (E⁄K).PointCoeff :=
  (D.reflection σ).comp D.untwistK - D.untwistK

omit [IsGalois ℚ K] in
private theorem untwistK_action (a : AbsoluteGaloisGroup K) (P : (W⁄K).toAffine.Point) :
    a • D.untwistK P = if a D.α = D.α then D.untwistK P else -D.untwistK P := by
  apply D.d.e.injective
  rw [D.d.action, apply_ite D.d.e, map_neg]
  have he : D.d.e (D.untwistK P) = (W⁄K).basePointCoeff P := D.d.e.apply_symm_apply _
  rw [he, smul_basePointCoeff]

private theorem conjugate_fixes_iff (a : AbsoluteGaloisGroup K) :
    conjGal ℚ K σ (complexConj σ D.ψ) a D.α = D.α ↔ a D.α = D.α := by
  let L := ringClassFieldOf K q
  let x : L := ⟨D.α,D.mem⟩
  have he (b : AbsoluteGaloisGroup K) :
      b D.α = D.α ↔ (AlgEquiv.restrictNormalHom L b) x = x := by
    conv_rhs => rw [← Subtype.val_inj]
    exact (congrArg (· = D.α) (AlgEquiv.restrictNormal_commutes b L x)).to_iff.symm
  rw [he, he a, res_conjGal_ringClassFieldOf σ hK q (complexConj_not_mem_fixingSubgroup σ D.ψ)]
  let b := AlgEquiv.restrictNormalHom L a
  change b.symm x = x ↔ b x = x
  rw [b.symm_apply_eq, eq_comm]

private theorem reflectDiff_action (a : AbsoluteGaloisGroup K) (P : (W⁄K).toAffine.Point) :
    a • D.reflectDiff σ P =
      if a D.α = D.α then D.reflectDiff σ P else -D.reflectDiff σ P := by
  change a • (D.reflection σ (D.untwistK P) - D.untwistK P) =
    if a D.α = D.α then D.reflection σ (D.untwistK P) - D.untwistK P
    else -(D.reflection σ (D.untwistK P) - D.untwistK P)
  unfold reflection
  rw [smul_sub, ← conjPoint_smul, D.untwistK_action, D.untwistK_action]
  by_cases ha : a D.α = D.α <;> simp [D.conjugate_fixes_iff, ha]
  abel

private theorem reflectDiff_torsion (h : LocalFamily q W A) (hi : TwoFixed E)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (hq2 : q ≠ 2)
    {P : (W⁄K).toAffine.Point} (ht : IsOfFinAddOrder P) :
    D.reflectDiff σ P = 0 := by
  have h2 : (2 : ℕ) • D.untwistK P = 0 := by
    rw [← map_nsmul, D.torsion_twice h hq2 hu P ht, map_zero]
  have hf : ∀ a : AbsoluteGaloisGroup K, a • D.untwistK P = D.untwistK P := by
    intro a
    rw [D.untwistK_action]
    split
    · rfl
    · exact (eq_neg_iff_add_eq_zero.mpr (by rwa [← two_nsmul])).symm
  exact sub_eq_zero.mpr (hi hK hd.1 σ (complexConj σ D.ψ) _ hf h2)

private theorem twice_reflectDiff (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (hq2 : q ≠ 2)
    {P : (W⁄K).toAffine.Point} (ht : IsOfFinAddOrder (D.reflectDiff σ P)) :
    (2 : ℕ) • D.reflectDiff σ P = 0 := by
  obtain ⟨Q,hQ⟩ : ∃ Q, (W⁄K).basePointCoeff Q = D.d.e (D.reflectDiff σ P) := by
    apply (W⁄K).mem_H0_pointCoeff_iff.mp
    intro a
    have hb := D.d.action a (D.reflectDiff σ P)
    rw [D.reflectDiff_action] at hb
    split at hb
    · exact hb.symm
    · rw [map_neg] at hb
      exact neg_injective hb.symm
  have hQt : IsOfFinAddOrder Q := by
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨n,hn,(W⁄K).basePointCoeff_injective ?_⟩
    rw [map_nsmul, hQ, ← map_nsmul, he, map_zero, map_zero]
  apply D.d.e.injective
  rw [map_nsmul, ← hQ, ← map_nsmul, D.torsion_twice h hq2 hu Q hQt, map_zero, map_zero]

omit [IsTotallyComplex K] [IsGalois ℚ K] in
private theorem even_mod_torsion (P : (W⁄K).toAffine.Point)
    (he : ∀ φ : (W⁄K).toAffine.Point →+ ℤ, (2 : ℤ) ∣ φ P) :
    ∃ Q, IsOfFinAddOrder (P - (2 : ℕ) • Q) := by
  let F := (W⁄K).toAffine
  let T := Submodule.torsion ℤ F.Point
  let b := Module.finBasis ℤ (PointModTorsion F)
  choose u hu using fun i => he ((b.coord i).comp T.mkQ).toAddMonoidHom
  obtain ⟨Q,hQ⟩ := T.mkQ_surjective (∑ i, u i • b i)
  have ht : P - (2 : ℤ) • Q ∈ T.toAddSubgroup := by
    apply (Submodule.Quotient.mk_eq_zero T).mp
    change T.mkQ (P - (2 : ℤ) • Q) = 0
    rw [map_sub, map_zsmul T.mkQ, hQ, sub_eq_zero, Finset.smul_sum]
    conv_lhs => rw [← b.sum_repr (T.mkQ P)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_smul]
    exact congrArg (fun z : ℤ => z • b i) (hu i)
  rw [show T.toAddSubgroup = AddCommGroup.torsion F.Point from Submodule.torsion_int,
    two_zsmul, ← two_nsmul] at ht
  exact ⟨Q, ht⟩

private theorem reflectDiff_even (h : LocalFamily q W A) (hi : TwoFixed E)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (hq2 : q ≠ 2)
    {P : (W⁄K).toAffine.Point} (ht : IsOfFinAddOrder (D.reflectDiff σ P))
    (he : ∀ φ : (W⁄K).toAffine.Point →+ ℤ, (2 : ℤ) ∣ φ P) :
    D.reflectDiff σ P = 0 := by
  obtain ⟨Q,hQ⟩ := even_mod_torsion P he
  have heq := D.reflectDiff_torsion σ h hi hu hq2 hQ
  rw [map_sub, map_nsmul, sub_eq_zero] at heq
  rw [heq] at ht ⊢
  apply D.twice_reflectDiff σ h hu hq2
  obtain ⟨n,hn,hn'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨n * 2, by omega, by rw [mul_smul, hn']⟩

/-- A nonzero torsion difference under reflection forces the half point
to have odd free coordinate. The generating coordinate of the full
bottom point consequently has 2-adic valuation exactly one. -/
theorem height_primitive (h : LocalFamily q W A) (hc : D.Complete) (hi : TwoFixed E)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (hq2 : q ≠ 2)
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {U : (E⁄K).PointCoeff}
    (hp : ∃ P : (W⁄K).toAffine.Point, (W⁄K).basePointCoeff P = D.d.e U ∧
      (2 : ℕ) • P = D.basePoint)
    (ht : IsOfFinAddOrder (D.reflection σ U - U)) (hn : D.reflection σ U - U ≠ 0) :
    ∃ b : ℤ, Odd b ∧ D.heightRatio = 4 * (b : ℝ)^2 ∧
      ∃ φ : (W⁄K).toAffine.Point →+ ℤ, φ D.basePoint = 2 * b := by
  obtain ⟨P,hP,h2P⟩ := hp
  have he : D.reflectDiff σ P = D.reflection σ U - U := by
    have hp' : D.untwistK P = U := by
      change D.d.e.symm ((W⁄K).basePointCoeff P) = U
      rw [hP, AddEquiv.symm_apply_apply]
    change D.reflection σ (D.untwistK P) - D.untwistK P = _
    rw [hp']
  obtain ⟨φ,hφ,hdiv⟩ := D.height_index h hc hu
  have hf : φ D.basePoint = 2 * φ P := by rw [← h2P, map_nsmul, nsmul_eq_mul]; simp
  refine ⟨φ P, ?_, ?_, φ, hf⟩
  · apply Int.not_even_iff_odd.mp
    intro hev
    apply hn
    rw [← he] at ht ⊢
    refine D.reflectDiff_even σ h hi hu hq2 ht (fun ψ => ?_)
    have hs := hdiv ψ
    rw [hf, ← h2P, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
      mul_dvd_mul_iff_left (two_ne_zero : (2 : ℤ) ≠ 0)] at hs
    exact (even_iff_two_dvd.mp hev).trans hs
  · rw [hφ,hf]
    push_cast
    ring

end ReadySource

end TauTrack.Corners.InertTwists
