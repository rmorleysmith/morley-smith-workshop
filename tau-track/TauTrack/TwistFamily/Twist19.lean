/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.Descent
import TauTrack.BSDBridge.StrongBSDCurves

/-!
# The twist of `19a1` by `−8`: rank one, a generator, and `Ш[p] = 0` for `p ≥ 5`

`M19 : y² = x³ − 2x² − 36x + 118` (`Saturation19.lean`) is the quadratic twist of `19a1` by `−8`:
the scaling `(X, Y) ↦ (4X, 8Y)` carries it to `quadTwist curve19a1 (−2)` (`changeM19_smul`). It is a
minimal model of conductor `1216 = 2⁶ · 19` with trivial rational torsion.

Kolyvagin's theorem over `K = ℚ(√−2)` for `19a1`, with the Heegner system
`ringClassHeegnerPoints19Base` and `yK19_not_mem_nsmul`, gives `rank 19a1(K) = 1` and
`Ш(19a1/K)[p] = 0` at every prime `p ≥ 5` (good-reduction local condition for `p ≠ 19`, the split node
`(5, 9, 4)` for `p = 19`). At `p = 3` the residual representation of `19a1` is not surjective
(`19a1` has a rational point of order `3`), so Kolyvagin's theorem does not apply there.

## Main results

* `changeK19_smul`: the change of variables over `K` with `C • M19_K = 19a1_K`.
* `finrank_point_K_E19Q_eq_one`, `sha_K_E19Q_eq_bot`: `rank 19a1(K) = 1`, `Ш(19a1/K)[p] = 0` for
  `p ≥ 5`.
* `finrank_point_twist19_eq_one`: **`rank M19(ℚ) = 1`**.
* `sha_twist19_eq_bot`: **`Ш(M19/ℚ)[p] = 0` for every prime `p ≥ 5`**.
* `two_nsmul_ne_G19`: `G19 = (9, 19)` is not divisible by `2` (`#M19(𝔽₃) = 6`, `3 · G19 ≢ 0`).
* `zmultiples_G19_eq_top`: **`M19(ℚ) = ℤ · G19`**: `G19` generates the Mordell–Weil group.
* `finrank_point_quadTwist19_eq_one`, `sha_quadTwist19_eq_bot`: the same for
  `quadTwist curve19a1 (−2)`.
-/

namespace TauTrack.TwistFamily

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauTrack.Kolyvagin
  TauTrack.HeegnerBridge.Instances TauTrack.HeegnerBridge.BaseOne TauTrack.GenusOneBSD
  TauTrack.BSDLadder Module NumberField

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2
  TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-! ### The isomorphism over `K = ℚ(√−2)` -/

/-- The scaling `(X, Y) ↦ (4X, 8Y)` of `changeM19_smul`, over `K`. -/
theorem changeM19_smul_K :
    ((⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩ : VariableChange ℚ).map (algebraMap ℚ Kneg2)) •
        (((quadTwist Level19.curve19a1 (-2))⁄ℚ)⁄Kneg2) = ((M19⁄ℚ)⁄Kneg2) := by
  have h := map_variableChange (W := (quadTwist Level19.curve19a1 (-2))⁄ℚ)
    (⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩ : VariableChange ℚ) (algebraMap ℚ Kneg2)
  rw [changeM19_smul] at h
  exact h

/-- The change of variables over `K` carrying the twist model `M19` to `19a1`. -/
noncomputable def changeK19 : VariableChange Kneg2 :=
  quadTwistVarChange Level19.curve19a1 (D := -2) (by norm_num) omega_sq_neg2_int *
    ((⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩ : VariableChange ℚ).map (algebraMap ℚ Kneg2))⁻¹

/-- **`M19` and `19a1` are isomorphic over `ℚ(√−2)`.** -/
theorem changeK19_smul : changeK19 • ((M19⁄ℚ)⁄Kneg2) = Level19.E19Q⁄Kneg2 := by
  rw [changeK19, mul_smul, ← changeM19_smul_K, inv_smul_smul, quadTwistVarChange_smul]

/-! ### Kolyvagin over `K` for `19a1` -/

private theorem jacobiSym_discr_Kneg2_19' : jacobiSym (NumberField.discr Kneg2) 19 = 1 := by
  rw [discr_Kneg2]; norm_num

/-- **Kolyvagin over `K` for `19a1`**: `rank 19a1(K) = 1` and `Ш(19a1/K)[p] = 0` at every prime
`p ∉ {2, 3}`. -/
theorem kolyvagin_K_19a1 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    finrank ℤ (Level19.E19Q⁄Kneg2).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy (Level19.E19Q⁄Kneg2).sha p = ⊥ := by
  let σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  by_cases hp19 : p = 19
  · subst hp19
    exact kolyvagin_rank_and_sha_over_K_of_local finrank_Kneg2 hdiscr_Kneg2 σ₀ Level19.E19Q
      (by norm_num) (descentClassesVanishAt_E19Q finrank_Kneg2)
      (rhoBarSurjective_19a1 (by norm_num) (by norm_num)) localCondition_E19Q_at_19
      finite_badPrimes19Base (by norm_num) (ringClassHeegnerPoints19Base σ₀ 19)
      (yK19_not_mem_nsmul (by norm_num) (by norm_num))
  · exact kolyvagin_rank_and_sha_over_K_of_good finrank_Kneg2 hdiscr_Kneg2 σ₀ Level19.E19Q hp2
      (rhoBarSurjective_19a1 hp2 hp3)
      (localCondition_E19Q finrank_Kneg2 jacobiSym_discr_Kneg2_19' hp2 hp3 hp19)
      finite_badPrimes19Base (by norm_num) (ringClassHeegnerPoints19Base σ₀ p)
      (yK19_not_mem_nsmul hp.out hp2)

/-- **`rank 19a1(ℚ(√−2)) = 1`.** -/
theorem finrank_point_K_E19Q_eq_one : finrank ℤ (Level19.E19Q⁄Kneg2).toAffine.Point = 1 :=
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  (kolyvagin_K_19a1 (p := 5) (by norm_num) (by norm_num)).1

/-- **`Ш(19a1/ℚ(√−2))[p] = 0` for every prime `p ≥ 5`.** -/
theorem sha_K_E19Q_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    AddSubgroup.torsionBy (Level19.E19Q⁄Kneg2).sha p = ⊥ :=
  (kolyvagin_K_19a1 hp2 hp3).2

/-! ### The twist -/

/-- **Rank one and `Ш[p] = 0` for the `−8` twist of `19a1`**, at every prime `p ∉ {2, 3}`. -/
theorem twist19_rank_and_sha {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    finrank ℤ (M19⁄ℚ).toAffine.Point = 1 ∧ AddSubgroup.torsionBy (M19⁄ℚ).sha p = ⊥ ∧
      ∀ Q : (M19⁄ℚ).toAffine.Point, p • Q = 0 → Q = 0 :=
  finrank_eq_one_and_sha_eq_bot_of_twist finrank_Kneg2 IsSepClosed.lift changeK19
    changeK19_smul hp2 (kolyvagin_K_19a1 hp2 hp3).1
    (torsion_over_K_eq_zero finrank_Kneg2 hp2 (rhoBarSurjective_19a1 hp2 hp3))
    (kolyvagin_K_19a1 hp2 hp3).2 not_isOfFinAddOrder_G19

/-- **`rank M19(ℚ) = 1`**: the twist of `19a1` by `−8` (conductor `1216`) has rank one. -/
theorem finrank_point_twist19_eq_one : finrank ℤ (M19⁄ℚ).toAffine.Point = 1 :=
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  (twist19_rank_and_sha (p := 5) (by norm_num) (by norm_num)).1

/-- **`Ш(M19/ℚ)[p] = 0` for every prime `p ≥ 5`.** -/
theorem sha_twist19_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    AddSubgroup.torsionBy (M19⁄ℚ).sha p = ⊥ :=
  (twist19_rank_and_sha hp2 hp3).2.1

/-! ### `G19` generates `M19(ℚ)` -/

private theorem fact_prime_three_tw : Fact (Nat.Prime 3) := ⟨by norm_num⟩
attribute [local instance] fact_prime_three_tw

theorem isElliptic_M19_zmod_three : (M19.map (Int.castRingHom (ZMod 3))).IsElliptic := by
  rw [isElliptic_iff]; decide +kernel

/-- `#M19(𝔽₃) = 6`. -/
theorem card_M19_zmod_three :
    Nat.card (M19.map (Int.castRingHom (ZMod 3))).toAffine.Point = 2 * 3 := by
  have := isElliptic_M19_zmod_three
  rw [TauTrack.Index11.card_point_zmod]; decide +kernel

private theorem nonsingular_G19_zmod_three :
    (M19.map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular
      ((9 : ℤ) : ZMod 3) ((19 : ℤ) : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- `3 · (G19 mod 3) ≠ 0` in `M19(𝔽₃)`: the reduction of `G19` has order `6`. -/
private theorem three_nsmul_G19_zmod_three_ne_zero :
    3 • (Point.some _ _ nonsingular_G19_zmod_three) ≠
      (0 : (M19.map (Int.castRingHom (ZMod 3))).toAffine.Point) := by
  intro h
  have h2 : 2 • Point.some _ _ nonsingular_G19_zmod_three =
      -Point.some _ _ nonsingular_G19_zmod_three := by
    have h' : 2 • Point.some _ _ nonsingular_G19_zmod_three +
        Point.some _ _ nonsingular_G19_zmod_three = 0 := by
      rw [← succ_nsmul]; exact h
    exact eq_neg_of_add_eq_zero_left h'
  have hy : ((19 : ℤ) : ZMod 3) ≠ (M19.map (Int.castRingHom (ZMod 3))).toAffine.negY
      ((9 : ℤ) : ZMod 3) ((19 : ℤ) : ZMod 3) := by
    simp only [Affine.negY, map_a₁, map_a₃]
    decide
  rw [two_nsmul, Point.add_self_of_Y_ne hy, Point.neg_some, Point.some.injEq] at h2
  revert h2
  decide +kernel

/-- **`G19 = (9, 19)` is not divisible by `2` in `M19(ℚ)`**: `#M19(𝔽₃) = 2 · 3` and
`3 · (G19 mod 3) ≠ 0`. -/
theorem two_nsmul_ne_G19 (S : (M19⁄ℚ).toAffine.Point) : 2 • S ≠ G19 :=
  TauTrack.Index11.nsmul_ne_some_of_card M19 3 (by rw [Δ_M19]; norm_num)
    nonsingular_G19 nonsingular_G19_zmod_three (p := 2) (m := 3) card_M19_zmod_three
    three_nsmul_G19_zmod_three_ne_zero S

/-- **`G19 = (9, 19)` generates `M19(ℚ)`**: `M19(ℚ) = ℤ · G19 ≅ ℤ`. -/
theorem zmultiples_G19_eq_top : AddSubgroup.zmultiples G19 = ⊤ := by
  refine zmultiples_eq_top_of_forall_prime_nsmul_ne finrank_point_twist19_eq_one
    (fun x hx ↦ ?_) fun q hq S ↦ ?_
  · have hmem : x ∈ AddCommGroup.torsion (M19⁄ℚ).toAffine.Point :=
      (AddCommGroup.mem_torsion _).mpr hx
    rw [torsion_M19_eq_bot] at hmem
    exact hmem
  · rcases eq_or_ne q 2 with rfl | hq2
    · exact two_nsmul_ne_G19 S
    · exact nsmul_ne_G19 (lt_of_le_of_ne hq.two_le (Ne.symm hq2)) S

/-- `Ш(M19/ℚ)` has no `p`-torsion for `p ≥ 5`, and `G19` generates the Mordell–Weil group. -/
theorem twist19_summary :
    AddSubgroup.zmultiples G19 = ⊤ ∧ finrank ℤ (M19⁄ℚ).toAffine.Point = 1 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → AddSubgroup.torsionBy (M19⁄ℚ).sha p = ⊥ :=
  ⟨zmultiples_G19_eq_top, finrank_point_twist19_eq_one, fun p hp hp2 hp3 ↦
    haveI : Fact p.Prime := ⟨hp⟩
    sha_twist19_eq_bot hp2 hp3⟩

/-! ### The same for the model `quadTwist curve19a1 (−2)` -/

/-- `rank (quadTwist curve19a1 (−2))(ℚ) = 1`. -/
theorem finrank_point_quadTwist19_eq_one :
    finrank ℤ ((quadTwist Level19.curve19a1 (-2))⁄ℚ).toAffine.Point = 1 := by
  rw [← finrank_point_twist19_eq_one]
  exact equivM19.symm.toIntLinearEquiv.finrank_eq

/-- `Ш(quadTwist curve19a1 (−2)/ℚ)[p] = 0` for every prime `p ≥ 5`. -/
theorem sha_quadTwist19_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    AddSubgroup.torsionBy ((quadTwist Level19.curve19a1 (-2))⁄ℚ).sha p = ⊥ :=
  haveI := isElliptic_quadTwist Level19.curve19a1 (D := -2) (by norm_num)
  torsionBy_sha_eq_bot_of_smul_eq _ changeM19_smul (sha_twist19_eq_bot hp2 hp3)

end TauTrack.TwistFamily
