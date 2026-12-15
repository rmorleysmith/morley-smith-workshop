/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.Descent
import TauTrack.BSDBridge.StrongBSDCurves

/-!
# The twist of `17a1` by `−8`: rank one and `Ш[p] = 0` at every odd prime

`M17 : y² = x³ − 44x + 7120` (`Saturation17.lean`) is the quadratic twist of `17a1` by `−8`
(equivalently by `−2`): the change of variables `(X, Y) ↦ (X − 2, Y)` carries it to
`quadTwist curve17a1 (−2)` (`changeM17_smul`), and over `K = ℚ(√−2)` the twist becomes isomorphic to
`17a1` (`quadTwistVarChange_smul`). It is a minimal model of conductor `1088 = 2⁶ · 17`
(PARI data in `scripts/numerics/twist_family_check.py`).

Kolyvagin's theorem over `K` for `17a1`, with the class-number-one Heegner system
`ringClassHeegnerPoints17Base` and the non-divisibility `yK17_not_mem_nsmul`, gives
`rank 17a1(K) = 1` and `Ш(17a1/K)[p] = 0` at every odd prime `p` (good-reduction local condition
for `p ≠ 17`, the split node `(7, 13, 12)` for `p = 17`). The descent of `Descent.lean` moves this
to the twist.

## Main results

* `changeK17_smul`: the change of variables over `K` with `C • M17_K = 17a1_K`.
* `finrank_point_K_E17Q_eq_one`, `sha_K_E17Q_eq_bot`: `rank 17a1(K) = 1`, `Ш(17a1/K)[p] = 0` for
  every odd prime `p`.
* `finrank_point_twist17_eq_one`: **`rank M17(ℚ) = 1`**.
* `sha_twist17_eq_bot`: **`Ш(M17/ℚ)[p] = 0` for every odd prime `p`**.
* `finiteIndex_zmultiples_Pm17`: **`Pm17 = (−3, 85)` generates a subgroup of finite index** in
  `M17(ℚ)`.
* `finrank_point_quadTwist17_eq_one`, `sha_quadTwist17_eq_bot`: the same for the model
  `quadTwist curve17a1 (−2)` itself.
-/

namespace TauTrack.TwistFamily

open WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.HeegnerBridge.Instances
  TauTrack.HeegnerBridge.BaseOne TauTrack.GenusOneBSD TauTrack.BSDLadder Module NumberField

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2
  TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-! ### The isomorphism over `K = ℚ(√−2)` -/

/-- `ω² = −2` in `Kneg2`, with `−2` an integer cast. -/
theorem omega_sq_neg2_int' : (QuadraticAlgebra.omega : Kneg2) ^ 2 = ((-2 : ℤ) : Kneg2) := by
  push_cast
  exact TauTrack.Index11.omega_sq_neg2

/-- The model change `(X, Y) ↦ (X − 2, Y)` of `changeM17_smul`, over `K`. -/
theorem changeM17_smul_K :
    ((⟨1, -2, 0, 0⟩ : VariableChange ℚ).map (algebraMap ℚ Kneg2)) •
        (((quadTwist Level17.curve17a1 (-2))⁄ℚ)⁄Kneg2) = ((M17⁄ℚ)⁄Kneg2) := by
  have h := map_variableChange (W := (quadTwist Level17.curve17a1 (-2))⁄ℚ)
    (⟨1, -2, 0, 0⟩ : VariableChange ℚ) (algebraMap ℚ Kneg2)
  rw [changeM17_smul] at h
  exact h

/-- The change of variables over `K` carrying the twist model `M17` to `17a1`. -/
noncomputable def changeK17 : VariableChange Kneg2 :=
  quadTwistVarChange Level17.curve17a1 (D := -2) (by norm_num) omega_sq_neg2_int' *
    ((⟨1, -2, 0, 0⟩ : VariableChange ℚ).map (algebraMap ℚ Kneg2))⁻¹

/-- **`M17` and `17a1` are isomorphic over `ℚ(√−2)`.** -/
theorem changeK17_smul : changeK17 • ((M17⁄ℚ)⁄Kneg2) = Level17.E17Q⁄Kneg2 := by
  rw [changeK17, mul_smul, ← changeM17_smul_K, inv_smul_smul,
    quadTwistVarChange_smul]

/-! ### Kolyvagin over `K` for `17a1` -/

private theorem jacobiSym_discr_Kneg2_17' : jacobiSym (NumberField.discr Kneg2) 17 = 1 := by
  rw [discr_Kneg2]; norm_num

/-- **Kolyvagin over `K` for `17a1`**: `rank 17a1(K) = 1` and `Ш(17a1/K)[p] = 0` at every odd
prime `p`. -/
theorem kolyvagin_K_17a1 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    finrank ℤ (Level17.E17Q⁄Kneg2).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy (Level17.E17Q⁄Kneg2).sha p = ⊥ := by
  let σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  by_cases hp17 : p = 17
  · subst hp17
    exact kolyvagin_rank_and_sha_over_K_of_local finrank_Kneg2 hdiscr_Kneg2 σ₀ Level17.E17Q
      (by norm_num) (descentClassesVanishAt_E17Q finrank_Kneg2)
      (rhoBarSurjective_17a1 (by norm_num)) localCondition_E17Q_at_17
      finite_badPrimes17Base (by norm_num) (ringClassHeegnerPoints17Base σ₀ 17)
      (yK17_not_mem_nsmul (by norm_num) (by norm_num))
  · exact kolyvagin_rank_and_sha_over_K_of_good finrank_Kneg2 hdiscr_Kneg2 σ₀ Level17.E17Q hp2
      (rhoBarSurjective_17a1 hp2)
      (localCondition_E17Q finrank_Kneg2 jacobiSym_discr_Kneg2_17' hp2 hp17)
      finite_badPrimes17Base (by norm_num) (ringClassHeegnerPoints17Base σ₀ p)
      (yK17_not_mem_nsmul hp.out hp2)

/-- **`rank 17a1(ℚ(√−2)) = 1`.** -/
theorem finrank_point_K_E17Q_eq_one : finrank ℤ (Level17.E17Q⁄Kneg2).toAffine.Point = 1 :=
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  (kolyvagin_K_17a1 (p := 3) (by norm_num)).1

/-- **`Ш(17a1/ℚ(√−2))[p] = 0` for every odd prime `p`.** -/
theorem sha_K_E17Q_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    AddSubgroup.torsionBy (Level17.E17Q⁄Kneg2).sha p = ⊥ :=
  (kolyvagin_K_17a1 hp2).2

/-! ### The twist -/

/-- **Rank one and `Ш[p] = 0` for the `−8` twist of `17a1`**, at every odd prime `p`. -/
theorem twist17_rank_and_sha {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    finrank ℤ (M17⁄ℚ).toAffine.Point = 1 ∧ AddSubgroup.torsionBy (M17⁄ℚ).sha p = ⊥ ∧
      ∀ Q : (M17⁄ℚ).toAffine.Point, p • Q = 0 → Q = 0 :=
  finrank_eq_one_and_sha_eq_bot_of_twist finrank_Kneg2 IsSepClosed.lift changeK17
    changeK17_smul hp2 (kolyvagin_K_17a1 hp2).1
    (torsion_over_K_eq_zero finrank_Kneg2 hp2 (rhoBarSurjective_17a1 hp2))
    (kolyvagin_K_17a1 hp2).2 not_isOfFinAddOrder_Pm17

/-- **`rank M17(ℚ) = 1`**: the twist of `17a1` by `−8` (conductor `1088`) has rank one. -/
theorem finrank_point_twist17_eq_one : finrank ℤ (M17⁄ℚ).toAffine.Point = 1 :=
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  (twist17_rank_and_sha (p := 3) (by norm_num)).1

/-- **`Ш(M17/ℚ)[p] = 0` for every odd prime `p`.** -/
theorem sha_twist17_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    AddSubgroup.torsionBy (M17⁄ℚ).sha p = ⊥ :=
  (twist17_rank_and_sha hp2).2.1

/-- **`Pm17 = (−3, 85)`, the minus part of the Heegner point, generates a subgroup of finite
index in `M17(ℚ)`.** -/
theorem finiteIndex_zmultiples_Pm17 : (AddSubgroup.zmultiples Pm17).FiniteIndex :=
  finiteIndex_zmultiples_of_finrank_eq_one finrank_point_twist17_eq_one not_isOfFinAddOrder_Pm17

/-! ### The same for the model `quadTwist curve17a1 (−2)` -/

/-- `rank (quadTwist curve17a1 (−2))(ℚ) = 1`. -/
theorem finrank_point_quadTwist17_eq_one :
    finrank ℤ ((quadTwist Level17.curve17a1 (-2))⁄ℚ).toAffine.Point = 1 := by
  rw [← finrank_point_twist17_eq_one]
  exact equivM17.symm.toIntLinearEquiv.finrank_eq

/-- `Ш(quadTwist curve17a1 (−2)/ℚ)[p] = 0` for every odd prime `p`. -/
theorem sha_quadTwist17_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    AddSubgroup.torsionBy ((quadTwist Level17.curve17a1 (-2))⁄ℚ).sha p = ⊥ :=
  haveI := isElliptic_quadTwist Level17.curve17a1 (D := -2) (by norm_num)
  torsionBy_sha_eq_bot_of_smul_eq _ changeM17_smul (sha_twist17_eq_bot hp2)

end TauTrack.TwistFamily
