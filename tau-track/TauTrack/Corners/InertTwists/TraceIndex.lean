/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceMatching

/-!
# The integral index measured by each complete source

A single infinite-order trace gives rank one over its auxiliary field by
KolyvaginDeep, applied at 3 with the depth read from any nonzero coordinate.
On the free quotient every coordinate of the point is a multiple of its
basis coordinate. Its square is exactly the canonical height divided by
the regulator (compare BSDLadder/BSD37LeadingCoeff). A torsion trace has
index zero by convention, without a rank assumption.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open WeierstrassCurve.Affine TauTrack.KolyvaginDeep

theorem coordinate_torsion {G : Type} [AddCommGroup G] {x : G}
    (hx : IsOfFinAddOrder x) (φ : G →+ ℤ) : φ x = 0 := by
  obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hx
  have h := congrArg φ he
  rw [map_zsmul, smul_eq_mul, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hn

namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  {A : ℤ}
  (D : ReadySource hK hd N q E W)

theorem rank_of_trace (h : LocalFamily q W A) (hc : D.Complete)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (hy : ¬ IsOfFinAddOrder D.basePoint) :
    Module.finrank ℤ (W⁄K).toAffine.Point = 1 := by
  let : Module.Finite ℤ (W⁄K).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr (Affine.fg_point_of_numberField (W := (W⁄K).toAffine))
  obtain ⟨φ,hφ⟩ := coordinate_of_infinite_order hy
  have hdiv := trace_bound φ hφ (dvd_refl _) Nat.prime_three
  let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hk : ((2 : ℤ) : ZMod 3) ≠ 0 := by decide
  exact (kolyvagin_deep_over_K_of_vanishing hK hd σ W (p := 3) (by decide)
    (fun w k => h.all_places hK hu _ ((by decide : Nat.Coprime 2 3).pow_right k) w)
    (h.image 3 (by decide)) D.finite_excluded (by decide : (-1 : ℤ) * -1 = 1)
    (D.doubled hc σ 3 (Set.Subset.refl _))
    (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk hdiv)).1

/-- Normalization is over K, on the original bottom point before doubling. -/
def heightRatio : ℝ := D.basePoint.canonicalHeight / (W⁄K).toAffine.regulator

theorem height_index (h : LocalFamily q W A) (hc : D.Complete)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) :
    ∃ φ : (W⁄K).toAffine.Point →+ ℤ,
      D.heightRatio = (φ D.basePoint : ℝ)^2 ∧
      ∀ ψ : (W⁄K).toAffine.Point →+ ℤ, φ D.basePoint ∣ ψ D.basePoint := by
  by_cases ht : IsOfFinAddOrder D.basePoint
  · exact ⟨0, by simp [heightRatio, Point.canonicalHeight_eq_zero_of_isOfFinAddOrder ht],
      fun ψ => by rw [coordinate_torsion ht ψ]; exact dvd_zero _⟩
  let F := (W⁄K).toAffine
  let T := Submodule.torsion ℤ F.Point
  have hr : Module.finrank ℤ (PointModTorsion F) = 1 :=
    (finrank_quotient_eq_of_le_torsion (M' := T) le_rfl).trans (D.rank_of_trace h hc hu ht)
  let b := Module.basisUnique Unit hr
  let φ := ((b.coord ()).comp T.mkQ).toAddMonoidHom
  obtain ⟨P,hP⟩ := T.mkQ_surjective (b ())
  have hy : T.mkQ D.basePoint = φ D.basePoint • b () := by
    simpa only [Fintype.sum_unique] using! (b.sum_repr (T.mkQ D.basePoint)).symm
  refine ⟨φ,?_,?_⟩
  · have he : D.basePoint.canonicalHeight =
        (φ D.basePoint : ℝ)^2 * F.regulator := by
      rw [regulator_eq_abs_det_neronTateGramMatrix _ b, Matrix.det_unique,
        neronTateGramMatrix_apply, abs_of_nonneg (neronTatePairingModTorsion_self_nonneg _),
        ← neronTatePairing_self, ← neronTatePairingModTorsion_mk]
      change neronTatePairingModTorsion F (T.mkQ D.basePoint) (T.mkQ D.basePoint) = _
      rw [hy, map_smul (neronTatePairingModTorsion F), LinearMap.smul_apply, map_smul, zsmul_eq_mul, zsmul_eq_mul]
      change _ = _ * neronTatePairingModTorsion F (b ()) (b ())
      ring
    exact (div_eq_iff (regulator_pos F).ne').mpr he
  · intro ψ
    have hm : D.basePoint - φ D.basePoint • P ∈ T.toAddSubgroup := by
      apply (Submodule.Quotient.mk_eq_zero T).mp
      change T.mkQ (D.basePoint - φ D.basePoint • P) = 0
      rw [map_sub, hy, map_zsmul T.mkQ, hP, sub_self]
    rw [show T.toAddSubgroup = AddCommGroup.torsion F.Point from Submodule.torsion_int] at hm
    have hz := coordinate_torsion (x := D.basePoint - φ D.basePoint • P) hm ψ
    rw [map_sub, map_zsmul, smul_eq_mul, sub_eq_zero] at hz
    exact ⟨ψ P,hz⟩

end ReadySource

end TauTrack.Corners.InertTwists
