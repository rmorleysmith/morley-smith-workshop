/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistMap

/-!
# Twist descent in affine coordinates

Write the abstract level map in the integral coordinates used in the
Frobenius congruence. Changing the sign of the root negates the output
point, including the correction to the ordinate for a long Weierstrass model.
-/

@[expose] public section

open WeierstrassCurve TauTrack.Kolyvagin
open scoped Classical

noncomputable section

namespace TauTrack.Corners.InertTwists.TwistMap

variable {K : Type} [Field K] {α : SeparableClosure K}
  {L : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K L] [IsAbelianGalois K L]

private theorem atLevel_some_of_coeff {V W : WeierstrassCurve K} (d : TwistMap V W α)
    (ha : α ∈ L) (x y : L) (hx : (V⁄L).toAffine.Nonsingular x y) (X Y : L)
    (h : ∃ h', d.e (V.pointCoeffEquiv (.some (L.val x) (L.val y)
      ((V.toAffine.baseChange_nonsingular L.val.injective x y).mpr hx))) =
      W.pointCoeffEquiv (.some (L.val X) (L.val Y) h')) :
    ∃ h', d.atLevel ha (.some x y hx) = .some X Y h' := by
  obtain ⟨h', hh⟩ := h
  refine ⟨(W.toAffine.baseChange_nonsingular L.val.injective X Y).mp h', ?_⟩
  apply (abelianGaloisLevel W L).incl_injective
  rw [incl_atLevel]
  exact hh

private theorem coeff_some_mpr {V W W' : WeierstrassCurve K} (e : W = W')
    (d : TwistMap V W' α) (P : V.PointCoeff) (X Y : SeparableClosure K)
    (h : ∃ h', d.e P = W'.pointCoeffEquiv (.some X Y h')) :
    ∃ h', (Eq.mpr (congrArg (fun A => TwistMap V A α) e) d).e P =
      W.pointCoeffEquiv (.some X Y h') := by
  subst W'
  exact h

private theorem some_congr {k : Type} [Field k] {V : WeierstrassCurve k}
    {x y : k} (hx : V.toAffine.Nonsingular x y) (X Y : k) (hX : x = X) (hY : y = Y) :
    ∃ h', (Affine.Point.some x y hx : V.toAffine.Point) = .some X Y h' := by
  subst X Y
  exact ⟨hx, rfl⟩

variable [CharZero K]

/-- The affine formula of the actual descended twist map over a level containing α. -/
theorem atLevel_ofRoot_some (V : WeierstrassCurve ℤ) {t n : ℤ} (hu : α ≠ 0)
    (hsq : α^2 = algebraMap ℚ (SeparableClosure K) ((t : ℚ)^2 - 4*(n : ℚ)))
    (ha : α ∈ L) (x y : L) (hx : (((V⁄ℚ)⁄K)⁄L).toAffine.Nonsingular x y) :
    ∃ h', (ofRoot (V⁄ℚ) hu hsq).atLevel ha (.some x y hx) =
      .some ((⟨α, ha⟩ : L)^2*x)
        ((⟨α, ha⟩ : L)^3*y - (⟨α, ha⟩ : L)^2*((t - (⟨α, ha⟩ : L))/2)*(V.a₁*x+V.a₃)) h' := by
  apply atLevel_some_of_coeff
  unfold ofRoot
  apply coeff_some_mpr (baseChange_quadraticTwistOf _ _ _)
  simp only [TwistTransport.coeffIso, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    AddEquiv.apply_eq_iff_eq, TwistTransport.pointIso, AddEquiv.cast_apply]
  have hh : (↑(Units.mk0 α hu) : SeparableClosure K)^2 =
      algebraMap K (SeparableClosure K) (algebraMap ℚ K (t : ℚ)^2 - 4*algebraMap ℚ K (n : ℚ)) := by
    simpa [map_ofNat] using hsq
  rw [Affine.Point.cast_some (TwistTransport.untwist _ hh).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]
  apply some_congr
  · simp [TwistTransport.change]
  · simp [TwistTransport.change, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rw [show ((2 : L) : SeparableClosure K) = 2 from map_ofNat L.val 2]
    ring

/-- Negation of the output amounts to using the opposite root in both coordinates. -/
theorem neg_atLevel_ofRoot_some (V : WeierstrassCurve ℤ) {t n : ℤ} (hu : α ≠ 0)
    (hsq : α^2 = algebraMap ℚ (SeparableClosure K) ((t : ℚ)^2 - 4*(n : ℚ)))
    (ha : α ∈ L) (x y : L) (hx : (((V⁄ℚ)⁄K)⁄L).toAffine.Nonsingular x y) :
    ∃ h', -(ofRoot (V⁄ℚ) hu hsq).atLevel ha (.some x y hx) =
      .some ((-(⟨α, ha⟩ : L))^2*x)
        ((-(⟨α, ha⟩ : L))^3*y - (-(⟨α, ha⟩ : L))^2*((t - (-(⟨α, ha⟩ : L)))/2)*(V.a₁*x+V.a₃)) h' := by
  obtain ⟨h', he⟩ := atLevel_ofRoot_some V hu hsq ha x y hx
  rw [he, Affine.Point.neg_some]
  apply some_congr
  · simp
  · have hs : (⟨α, ha⟩ : L)^2 = (t : L)^2 - 4*(n : L) := by
      apply L.val.injective
      simp only [map_pow, map_sub, map_mul, map_intCast, map_ofNat]
      simpa [map_ofNat] using hsq
    generalize (⟨α, ha⟩ : L) = a at hs ⊢
    simp [Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_ofNat]
    rw [← hs]
    ring

end TauTrack.Corners.InertTwists.TwistMap
