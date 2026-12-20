/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.BSD99.RhoBar99
public import TauTrack.NeumannSetzer.Descent
public import TauTrack.GenusOneBSD.PrimeLevelInvariants

/-!
# Large residual image on quadratic twists

Generalize the explicit descent datum in Corners/BSD99/RhoBar99. Over the separable
closure a square root of t² − 4n untwists the equation. Its two signs give a
character on the absolute Galois group. The same character intertwines the action
on torsion of every order. The quarter-turn on prime torsion absorbs the sign in
the surjectivity argument, even at primes dividing the twist discriminant.

References: Serre (1972), Silverman X.2 and X.5. The base cases use the workshop's
prime-power discriminant criterion.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.Corners.BSD99
open TauTrack.NeumannSetzer

namespace TauTrack.Corners.InertTwists

local notation "S" => SeparableClosure ℚ
open scoped Classical
noncomputable section

variable (E : WeierstrassCurve ℚ) {t n : ℚ} {α : Sˣ}

private theorem sign_cases (h : (α : S)^2 = algebraMap ℚ S (t^2 - 4*n))
    (σ : AbsoluteGaloisGroup ℚ) : σ (α : S) = α ∨ σ (α : S) = -(α : S) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, h, σ.commutes]

def rootSign (h : (α : S)^2 = algebraMap ℚ S (t^2 - 4*n)) : AbsoluteGaloisGroup ℚ →* ℤˣ where
  toFun σ := if σ (α : S) = α then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hne : -(α : S) ≠ α := by
      intro he
      have h0 : (2 : S) * α = 0 := by linear_combination -he
      exact (mul_ne_zero two_ne_zero α.ne_zero) h0
    rcases sign_cases h τ with hτ|hτ <;> rcases sign_cases h σ with hσ|hσ <;>
      simp [AlgEquiv.mul_apply, hτ, hσ, hne]

def change (t : ℚ) (α : Sˣ) : VariableChange S :=
  (E⁄S).quadraticTwistOfVariableChange 1 0 α ((algebraMap ℚ S t - α) / 2)

theorem untwist (h : (α : S)^2 = algebraMap ℚ S (t^2 - 4*n)) :
    change E t α • ((E.quadraticTwistOf t n)⁄S) = (E⁄S) := by
  rw [baseChange_quadraticTwistOf, change]
  have hu := (E⁄S).quadraticTwistOfVariableChange_smul 1 0 α ((algebraMap ℚ S t - α) / 2)
  rw [show (α : S)*1 + 2*((algebraMap ℚ S t - α)/2) = algebraMap ℚ S t by ring,
      show ((algebraMap ℚ S t - α)/2)^2 + (α : S)*((algebraMap ℚ S t - α)/2)*1 +
        (α : S)^2 * 0 = algebraMap ℚ S n by
          rw [map_sub, map_pow, map_mul, map_ofNat] at h
          linear_combination -h / 4, quadraticTwistOf_one_zero] at hu
  exact hu

variable (h : (α : S)^2 = algebraMap ℚ S (t^2 - 4*n))

def pointIso (h : (α : S)^2 = algebraMap ℚ S (t^2 - 4*n)) :
    (E⁄S).toAffine.Point ≃+ ((E.quadraticTwistOf t n)⁄S).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve S ↦ V.toAffine.Point)
      (untwist E h).symm).trans
    (Affine.Point.addEquivVariableChange ((E.quadraticTwistOf t n)⁄S) (change E t α))

theorem pointIso_map (σ : AbsoluteGaloisGroup ℚ) (P : (E⁄S).toAffine.Point) :
    pointIso E h (Affine.Point.map σ.toAlgHom P) =
      (rootSign h σ : ℤ) • Affine.Point.map σ.toAlgHom (pointIso E h P) := by
  rcases P with _ | ⟨x, y, hx⟩
  · simp [← Affine.Point.zero_def]
  · simp only [pointIso, AddEquiv.trans_apply, AddEquiv.cast_apply, Affine.Point.map_some]
    rw [Affine.Point.cast_some (untwist E h).symm,
      Affine.Point.cast_some (untwist E h).symm, Affine.Point.coe_addEquivVariableChange,
      Affine.Point.equivVariableChange_some, Affine.Point.equivVariableChange_some]
    by_cases hs : σ (α : S) = α
    · rw [show rootSign h σ = 1 by simp [rootSign,hs], Units.val_one, one_zsmul,
        Affine.Point.map_some, Affine.Point.some.injEq]
      simp [change, map_ofNat, WeierstrassCurve.baseChange, WeierstrassCurve.map, hs]
    · have hσ := (sign_cases h σ).resolve_left hs
      rw [show rootSign h σ = -1 by simp [rootSign,hs], Units.val_neg, Units.val_one, neg_one_zsmul,
        Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq]
      simp [change, map_ofNat, hσ, Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      simp at h
      rw [← h]
      ring

def coeffIso (h : (α : S)^2 = algebraMap ℚ S (t^2 - 4*n)) : E.PointCoeff ≃+ (E.quadraticTwistOf t n).PointCoeff :=
  (E.pointCoeffEquiv.symm.trans (pointIso E h)).trans (E.quadraticTwistOf t n).pointCoeffEquiv

theorem coeffIso_smul (σ : AbsoluteGaloisGroup ℚ) (P : E.PointCoeff) :
    coeffIso E h (σ • P) = (rootSign h σ : ℤ) • (σ • coeffIso E h P) := by
  obtain ⟨P, rfl⟩ := E.pointCoeffEquiv.surjective P
  simp only [coeffIso, AddEquiv.trans_apply, smul_pointCoeffEquiv,
    AddEquiv.symm_apply_apply, pointIso_map, map_zsmul]

def torsionIso (h : (α : S)^2 = algebraMap ℚ S (t^2 - 4*n)) (m : ℕ) : E.TorsionCoeff m ≃+ (E.quadraticTwistOf t n).TorsionCoeff m :=
  AddEquiv.torsionByCongr (coeffIso E h) m

theorem torsionIso_smul (m : ℕ) (σ : AbsoluteGaloisGroup ℚ) (P : E.TorsionCoeff m) :
    torsionIso E h m (σ • P) = (rootSign h σ : ℤ) • (σ • torsionIso E h m P) := by
  apply Subtype.ext
  simp only [torsionIso, AddEquiv.torsionByCongr_apply_coe, coe_smul_torsionCoeff,
    AddSubgroup.coe_zsmul, coeffIso_smul]

variable [E.IsElliptic] [(E.quadraticTwistOf t n).IsElliptic]

/-- A quadratic twist preserves full residual image at any prime. -/
theorem rho_twist {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hr : RhoBarSurjective E ℓ) :
    RhoBarSurjective (E.quadraticTwistOf t n) ℓ := by
  have hd := ((E.isElliptic_quadraticTwistOf_iff t n).mp inferInstance).1.ne_zero
  obtain ⟨a,ha⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap ℚ S (t^2 - 4*n)) 2
  have ha0 : a ≠ 0 := fun hz ↦ (map_ne_zero (algebraMap ℚ S)).mpr hd
    (ha.symm.trans (by simp [hz]))
  let u := Units.mk0 a ha0
  have hu : (u : S)^2 = algebraMap ℚ S (t^2 - 4*n) := ha
  have hpu : IsUnit (ℓ : ℚ) := (Nat.cast_ne_zero.mpr hℓ.out.ne_zero).isUnit
  exact exists_smul_eq_of_twist (rootSign hu) (torsionIso E hu ℓ) (torsionIso_smul E hu ℓ)
    (rotation E ℓ hpu) (rotation_rotation E ℓ hpu) hr

end

/-- All odd primes at once, including primes of bad reduction. -/
def FullOddImage (E : WeierstrassCurve ℚ) : Prop :=
  ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ ≠ 2 → RhoBarSurjective E ℓ

open TauTrack.BSDLadder.Level17

theorem fullOdd17 {t n : ℚ} [(E17Q.quadraticTwistOf t n).IsElliptic] :
    FullOddImage (E17Q.quadraticTwistOf t n) :=
  fun _ _ h ↦ rho_twist E17Q (TauTrack.GenusOneBSD.rhoBarSurjective_17a1 h)

attribute [local instance] isElliptic_nsE1

theorem fullOddNS {k : ℤ} {N : ℕ} (hp : N.Prime) (he : (N : ℤ) = (4*k+1)^2 + 64)
    {t n : ℚ} [((nsE1 k).quadraticTwistOf t n).IsElliptic] :
    FullOddImage ((nsE1 k).quadraticTwistOf t n) := by
  intro ℓ hℓ h2
  let : Fact N.Prime := ⟨hp⟩
  apply rho_twist
  exact TauTrack.LocalTamagawa.rhoBarSurjective_of_natAbs_disc (nsCurve1 k)
    (N := N) (k := 2) (ns_ne_two he) (by rw [Δ_nsCurve1 he]; simp)
    (isCoprime_c₄_Δ_nsCurve1 he) h2
    (fun h ↦ h2 ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).mp h))
    (frobeniusTrace_nsCurve1_two_ne_three k hℓ.out h2)

end TauTrack.Corners.InertTwists
