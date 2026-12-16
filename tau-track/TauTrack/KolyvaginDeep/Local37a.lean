/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.KolyvaginDeep.SplitNeg67
import TauTrack.KolyvaginDeep.SelmerConjPow
import TauTrack.S51.AnalyticHalf37

/-!
# Local and saturation inputs for `37a1` over `ℚ(√−67)` at `p = 3`, `m = 1`

Lightweight module proving the arithmetic inputs to `kolyvagin_deep_over_K` for
`E37aQ = TauTrack.S51.E37Q = 37a1 = [0, 0, 1, -1, 0]` (`Δ = 37`) over `Kneg67 = ℚ(√−67)` at
`p = 3` and `m = 1`:

* `yK37a_loc_eq_three_nsmul`: `(6, −15) = 3 • (1, −1)` on `E37aQ(Kneg67)`, witnessing `3 ∣ I_K`
  (so depth-two Kolyvagin `K1` fails at `p = 3`).
* `not_dvd_nine_yK37a_loc`: `∀ Q : (E37aQ⁄Kneg67).toAffine.Point, 3 ^ 2 • Q ≠ (6, −15)`, via
  reduction at the split prime `v₁₇ ∣ 17` (`#E37a1(𝔽₁₇) = 18`, `2 • (6, −15) ≠ 0`).
* `goodOrVanishingAtPow_E37aQ_three`: `GoodOrVanishingAtPow E37aQ 3 w` at every finite place `w`
  of `Kneg67`: good reduction for `w ∤ 37`, and an elementary `3`-division-polynomial + mod-`37²`
  proof that `E37aQ(K_w)[3] = 0` at both split places `w ∣ 37`.
-/

open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.ClassFieldTheory TauCeti.WorkedExamples
open TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.KolyvaginDeep

instance fact_prime_3 : Fact (Nat.Prime 3) := ⟨by decide⟩
instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by decide⟩
instance fact_prime_37_loc : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem Δ_curve37a1_loc : curve37a1.Δ = 37 := by decide

/-! ### Section 1: Explicit divisibility `(6, −15) = 3 • (1, −1)` -/

theorem nonsingular_yK37a_loc :
    (TauTrack.S51.E37Q⁄Kneg67).toAffine.Nonsingular (6 : Kneg67) (-15 : Kneg67) := by
  refine ⟨?_, Or.inr ?_⟩
  · rw [Affine.equation_iff]
    simp only [TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    norm_num
  · rw [Affine.evalEval_polynomialY]
    simp only [TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    norm_num

private theorem nonsingular_P2_37a :
    (TauTrack.S51.E37Q⁄Kneg67).toAffine.Nonsingular (1 : Kneg67) (-1 : Kneg67) := by
  refine ⟨?_, Or.inr ?_⟩
  · rw [Affine.equation_iff]
    simp only [TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    norm_num
  · rw [Affine.evalEval_polynomialY]
    simp only [TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    norm_num

private theorem nonsingular_P4_37a :
    (TauTrack.S51.E37Q⁄Kneg67).toAffine.Nonsingular (2 : Kneg67) (2 : Kneg67) := by
  refine ⟨?_, Or.inr ?_⟩
  · rw [Affine.equation_iff]
    simp only [TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    norm_num
  · rw [Affine.evalEval_polynomialY]
    simp only [TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    norm_num

/-- Explicit point `P₂ = (1, −1) = 2 • (0, −1) ∈ E37aQ(Kneg67)`. -/
def P2_37a : (TauTrack.S51.E37Q⁄Kneg67).toAffine.Point := .some 1 (-1) nonsingular_P2_37a

/-- **`3 • (1, −1) = (6, −15)`** on `37a1(Kneg67)`: witnesses `3 ∣ I_K`, so depth-two K1 fails. -/
theorem yK37a_loc_eq_three_nsmul :
    3 • P2_37a = .some (6 : Kneg67) (-15 : Kneg67) nonsingular_yK37a_loc := by
  have ha1 : (TauTrack.S51.E37Q⁄Kneg67).toAffine.a₁ = 0 := by
    simp [TauTrack.S51.E37Q, curve37a1, WeierstrassCurve.baseChange]
  have ha2 : (TauTrack.S51.E37Q⁄Kneg67).toAffine.a₂ = 0 := by
    simp [TauTrack.S51.E37Q, curve37a1, WeierstrassCurve.baseChange]
  have ha3 : (TauTrack.S51.E37Q⁄Kneg67).toAffine.a₃ = 1 := by
    simp [TauTrack.S51.E37Q, curve37a1, WeierstrassCurve.baseChange]
  have ha4 : (TauTrack.S51.E37Q⁄Kneg67).toAffine.a₄ = -1 := by
    simp [TauTrack.S51.E37Q, curve37a1, WeierstrassCurve.baseChange]
  have h2 : 2 • P2_37a = .some 2 2 nonsingular_P4_37a := by
    rw [two_nsmul, P2_37a, Affine.Point.add_of_Y_ne (by
      rw [Affine.negY, ha1, ha3]; norm_num)]
    have hsl : (TauTrack.S51.E37Q⁄Kneg67).toAffine.slope (1 : Kneg67) 1 (-1) (-1) = -2 := by
      rw [Affine.slope_of_Y_ne rfl (by rw [Affine.negY, ha1, ha3]; norm_num),
        Affine.negY, ha1, ha2, ha3, ha4]
      norm_num
    congr 1
    · rw [Affine.addX, hsl, ha1, ha2]; norm_num
    · rw [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, hsl, ha1, ha2, ha3]
      norm_num
  have h3 : (3 : ℕ) • P2_37a = 2 • P2_37a + P2_37a := by rw [succ_nsmul]
  rw [h3, h2, P2_37a, Affine.Point.add_of_X_ne (by norm_num)]
  have hsl : (TauTrack.S51.E37Q⁄Kneg67).toAffine.slope (2 : Kneg67) 1 2 (-1) = 3 := by
    rw [Affine.slope_of_X_ne (by norm_num)]
    norm_num
  congr 1
  · rw [Affine.addX, hsl, ha1, ha2]; norm_num
  · rw [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, hsl, ha1, ha2, ha3]
    norm_num

/-! ### Section 2: `(6, −15) ∉ 9 • E37aQ(Kneg67)` via reduction at a split prime above `17` -/

/-- The split prime `v₁₇ = ker(evalMod17_Kneg67) ∣ 17` of `Kneg67 = ℚ(√−67)`. -/
def v17_Kneg67 : HeightOneSpectrum (𝓞 Kneg67) where
  asIdeal := RingHom.ker evalMod17_Kneg67
  isPrime := RingHom.ker_isPrime evalMod17_Kneg67
  ne_bot := by
    intro hbot
    have h17 : (17 : 𝓞 Kneg67) ∈ RingHom.ker evalMod17_Kneg67 := by
      rw [RingHom.mem_ker, map_ofNat]
      decide
    rw [hbot, Ideal.mem_bot] at h17
    exact absurd h17 (by norm_num)

private theorem absNorm_v17_Kneg67 : Ideal.absNorm v17_Kneg67.asIdeal = 17 := by
  have heq : 𝓞 Kneg67 ⧸ v17_Kneg67.asIdeal ≃+* ZMod 17 :=
    RingHom.quotientKerEquivOfSurjective evalMod17_Kneg67_surjective
  rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
  exact (Nat.card_congr heq.toEquiv).trans (Nat.card_zmod 17)

private theorem natCard_residueField_v17 :
    Nat.card (IsLocalRing.ResidueField (v17_Kneg67.adicCompletionIntegers Kneg67)) = 17 := by
  rw [HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm,
    absNorm_v17_Kneg67]

private theorem notMem_v17_37 : (37 : 𝓞 Kneg67) ∉ v17_Kneg67.asIdeal := by
  change evalMod17_Kneg67 (37 : 𝓞 Kneg67) ≠ 0
  rw [map_ofNat]
  decide

private theorem isElliptic_curve37a1_zmod17 :
    (curve37a1.map (Int.castRingHom (ZMod 17))).IsElliptic := by
  rw [isElliptic_iff, map_Δ, eq_intCast, Δ_curve37a1_loc]
  exact IsUnit.mk0 (37 : ZMod 17) (by decide)

private theorem natCard_curve37a1_zmod17 :
    Nat.card (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.Point = 18 := by
  have : (curve37a1.map (Int.castRingHom (ZMod 17))).IsElliptic := isElliptic_curve37a1_zmod17
  rw [← WeierstrassCurve.pointCount_eq_card_point, WeierstrassCurve.pointCount_def]
  have h17 : Nat.card {p : ZMod 17 × ZMod 17 //
      (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.Equation p.1 p.2} = 17 := by
    let P : Fin 17 × Fin 17 → Prop := fun p ↦
      (p.2.val * p.2.val + p.2.val + p.1.val) % 17 = (p.1.val * p.1.val * p.1.val) % 17
    have hfin : Fintype.card {p : Fin 17 × Fin 17 // P p} = 17 := by
      rw [Fintype.card_subtype]
      decide +kernel
    let e : {p : ZMod 17 × ZMod 17 //
        (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.Equation p.1 p.2} ≃
        {p : Fin 17 × Fin 17 // P p} :=
      Equiv.subtypeEquiv
        (Equiv.prodCongr (ZMod.finEquiv 17).symm.toEquiv (ZMod.finEquiv 17).symm.toEquiv)
        fun ⟨x, y⟩ ↦ by
        simp only [Equiv.prodCongr_apply, Prod.map_apply, RingEquiv.toEquiv_eq_coe,
          EquivLike.coe_coe, P, Affine.equation_iff, curve37a1, map_a₁, map_a₂, map_a₃, map_a₄,
          map_a₆, map_zero, map_one, map_neg, zero_mul, add_zero, one_mul, neg_one_mul]
        have hval : ∀ z : ZMod 17, ((ZMod.finEquiv 17).symm z).val = z.val := fun _ ↦ rfl
        simp only [hval]
        have hiff : y ^ 2 + y = x ^ 3 + -x ↔ y * y + y + x = x * x * x := by
          constructor <;> intro h <;> linear_combination h
        have hval_inj : ∀ a b : ZMod 17, a = b ↔ a.val = b.val := fun a b ↦
          ⟨congrArg ZMod.val, fun h ↦ by
            simpa [ZMod.natCast_zmod_val] using congrArg (Nat.cast (R := ZMod 17)) h⟩
        rw [hiff, hval_inj]
        simp only [ZMod.val_add, ZMod.val_mul, Nat.mod_add_mod, Nat.mod_mul_mod]
    exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card]; exact hfin)
  rw [h17]

private theorem nonsingular_yK37a_zmod17 :
    (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.Nonsingular (6 : ZMod 17) (-15 : ZMod 17) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  decide

private theorem two_nsmul_yK37a_zmod17_ne_zero :
    (2 : ℕ) • (Affine.Point.some (6 : ZMod 17) (-15 : ZMod 17) nonsingular_yK37a_zmod17) ≠ 0 := by
  have ha1 : (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.a₁ = 0 := by
    simp [curve37a1]
  have ha3 : (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.a₃ = 1 := by
    simp [curve37a1]
  have hYne : (-15 : ZMod 17) ≠
      (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.negY (6 : ZMod 17) (-15 : ZMod 17) := by
    rw [Affine.negY, ha1, ha3]
    decide
  rw [two_nsmul, Affine.Point.add_of_Y_ne hYne]
  exact Affine.Point.some_ne_zero _

open scoped Classical in
/-- **`(6, −15) ∉ 9 • E37aQ(Kneg67)`**: reduction at `v₁₇ ∣ 17` maps into `E37a1(𝔽₁₇)` of
order `18`, killing `18 • Q = 2 • (9 • Q)` while `2 • (6, −15) ≠ 0`. -/
theorem not_dvd_nine_yK37a_loc :
    ∀ Q : (TauTrack.S51.E37Q⁄Kneg67).toAffine.Point,
      3 ^ 2 • Q ≠ .some (6 : Kneg67) (-15 : Kneg67) nonsingular_yK37a_loc := by
  intro Q hQ
  set K17 := v17_Kneg67.adicCompletion Kneg67
  set v : Valuation K17 (WithZero (Multiplicative ℤ)) := Valued.v
  set O17 : ValuationSubring K17 := v.valuationSubring
  set k17 := IsLocalRing.ResidueField O17
  have hcard17 : Nat.card k17 = 17 := natCard_residueField_v17
  have hfin17 : Finite k17 := Nat.finite_of_card_ne_zero (by rw [hcard17]; norm_num)
  let _ : Fintype k17 := Fintype.ofFinite k17
  let e17 : ZMod 17 ≃+* k17 :=
    ZMod.ringEquivOfPrime k17 (by decide) (by rw [← Nat.card_eq_fintype_card, hcard17])
  -- Good reduction of `E37aQ` at `v17`
  let W_O : WeierstrassCurve O17 := curve37a1.map (Int.castRingHom O17)
  have hbase : W_O.baseChange K17 = (TauTrack.S51.E37Q⁄Kneg67)⁄K17 := by
    simp only [W_O, TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg curve37a1.map (RingHom.ext_int _ _)
  have : IsIntegral O17 ((TauTrack.S51.E37Q⁄Kneg67)⁄K17) := ⟨W_O, hbase.symm⟩
  have : (integralModel O17 ((TauTrack.S51.E37Q⁄Kneg67)⁄K17)).IsElliptic := by
    rw [integralModel_eq_of_baseChange_eq hbase, isElliptic_iff, map_Δ, eq_intCast, Δ_curve37a1_loc]
    change IsUnit ((37 : ℤ) : v17_Kneg67.adicCompletionIntegers Kneg67)
    have h37O : ((37 : ℤ) : v17_Kneg67.adicCompletionIntegers Kneg67) =
        algebraMap (𝓞 Kneg67) (v17_Kneg67.adicCompletionIntegers Kneg67) (37 : 𝓞 Kneg67) := by
      rw [map_ofNat]; norm_cast
    rw [h37O, HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff]
    exact notMem_v17_37
  have hred_eq : (integralModel O17 ((TauTrack.S51.E37Q⁄Kneg67)⁄K17)).map (IsLocalRing.residue O17) =
      (curve37a1.map (Int.castRingHom (ZMod 17))).map e17.toRingHom := by
    rw [integralModel_eq_of_baseChange_eq hbase, WeierstrassCurve.map_map,
      WeierstrassCurve.map_map]
    exact congrArg curve37a1.map (RingHom.ext_int _ _)
  -- Reduce `18 • Q = 2 • yK` into `E37a1(ZMod 17)`
  have h18 : (18 : ℕ) • Q = 2 • (.some (6 : Kneg67) (-15 : Kneg67) nonsingular_yK37a_loc) := by
    rw [show (18 : ℕ) = 2 * 3 ^ 2 by norm_num, mul_nsmul', hQ]
  have hbase_inc : (TauTrack.S51.E37Q⁄Kneg67).map (algebraMap Kneg67 K17) =
      (TauTrack.S51.E37Q⁄Kneg67)⁄K17 := rfl
  let inc : (TauTrack.S51.E37Q⁄Kneg67).toAffine.Point →+
      ((TauTrack.S51.E37Q⁄Kneg67)⁄K17).toAffine.Point :=
    (AddEquiv.cast (M := fun W : WeierstrassCurve K17 ↦ W.toAffine.Point)
      hbase_inc).toAddMonoidHom.comp
      (AddMonoidHom.mk' (Affine.Point.mapAlong (algebraMap Kneg67 K17) (RingHom.injective _))
        (Affine.Point.mapAlong_add _ _))
  let red1 : ((TauTrack.S51.E37Q⁄Kneg67)⁄K17).toAffine.Point →+
      ((integralModel O17 ((TauTrack.S51.E37Q⁄Kneg67)⁄K17)).map (IsLocalRing.residue O17)).toAffine.Point :=
    Affine.Point.reductionHom v
  let castW : ((integralModel O17 ((TauTrack.S51.E37Q⁄Kneg67)⁄K17)).map
      (IsLocalRing.residue O17)).toAffine.Point ≃+
      ((curve37a1.map (Int.castRingHom (ZMod 17))).map e17.toRingHom).toAffine.Point :=
    AddEquiv.cast (M := fun W : WeierstrassCurve k17 ↦ W.toAffine.Point) hred_eq
  have hback_eq : ((curve37a1.map (Int.castRingHom (ZMod 17))).map e17.toRingHom).map
      e17.symm.toRingHom = curve37a1.map (Int.castRingHom (ZMod 17)) := by
    rw [WeierstrassCurve.map_map]
    have hcomp : e17.symm.toRingHom.comp e17.toRingHom = RingHom.id (ZMod 17) :=
      RingHom.ext fun x ↦ e17.symm_apply_apply x
    rw [hcomp, WeierstrassCurve.map_id]
  let back : ((curve37a1.map (Int.castRingHom (ZMod 17))).map e17.toRingHom).toAffine.Point →+
      (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.Point :=
    (AddEquiv.cast (M := fun W : WeierstrassCurve (ZMod 17) ↦ W.toAffine.Point)
      hback_eq).toAddMonoidHom.comp
      (AddMonoidHom.mk'
        (Affine.Point.mapAlong e17.symm.toRingHom (RingHom.injective e17.symm.toRingHom))
        (Affine.Point.mapAlong_add _ _))
  let Φ : (TauTrack.S51.E37Q⁄Kneg67).toAffine.Point →+
      (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.Point :=
    back.comp (castW.toAddMonoidHom.comp (red1.comp inc))
  have hΦy : Φ (.some (6 : Kneg67) (-15 : Kneg67) nonsingular_yK37a_loc) =
      Affine.Point.some (6 : ZMod 17) (-15 : ZMod 17) nonsingular_yK37a_zmod17 := by
    have hval6 : v (6 : K17) ≤ 1 := (v.mem_valuationSubring_iff _).mp (6 : O17).2
    have hval15 : v (-15 : K17) ≤ 1 := (v.mem_valuationSubring_iff _).mp (-15 : O17).2
    have hns17 : ((integralModel O17 ((TauTrack.S51.E37Q⁄Kneg67)⁄K17)).map
        (IsLocalRing.residue O17)).toAffine.Nonsingular
          (IsLocalRing.residue O17 ⟨(6 : K17), (v.mem_valuationSubring_iff _).mpr hval6⟩)
          (IsLocalRing.residue O17 ⟨(-15 : K17), (v.mem_valuationSubring_iff _).mpr hval15⟩) := by
      have h6eq : IsLocalRing.residue O17 ⟨(6 : K17), (v.mem_valuationSubring_iff _).mpr hval6⟩ =
          e17 (6 : ZMod 17) := by
        have hsub : (⟨(6 : K17), (v.mem_valuationSubring_iff _).mpr hval6⟩ : O17) = (6 : O17) :=
          Subtype.ext rfl
        rw [hsub, map_ofNat, map_ofNat]
      have h15eq : IsLocalRing.residue O17 ⟨(-15 : K17), (v.mem_valuationSubring_iff _).mpr hval15⟩ =
          e17 (-15 : ZMod 17) := by
        have hsub : (⟨(-15 : K17), (v.mem_valuationSubring_iff _).mpr hval15⟩ : O17) = (-15 : O17) :=
          Subtype.ext rfl
        rw [hsub, map_neg, map_ofNat, map_neg, map_ofNat]
      rw [hred_eq, h6eq, h15eq]
      exact (Affine.map_nonsingular _ e17.injective _ _).mpr nonsingular_yK37a_zmod17
    have hnsK17 : ((TauTrack.S51.E37Q⁄Kneg67)⁄K17).toAffine.Nonsingular
        (6 : K17) (-15 : K17) := by
      have h := (Affine.map_nonsingular (TauTrack.S51.E37Q⁄Kneg67).toAffine
        (algebraMap Kneg67 K17).injective (6 : Kneg67) (-15 : Kneg67)).mpr nonsingular_yK37a_loc
      rw [map_ofNat, map_neg, map_ofNat] at h
      exact h
    have hinc : inc (.some (6 : Kneg67) (-15 : Kneg67) nonsingular_yK37a_loc) =
        Affine.Point.some (6 : K17) (-15 : K17) hnsK17 := by
      simp only [inc, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
        AddEquiv.cast_apply, AddMonoidHom.mk'_apply]
      rw [Affine.Point.mapAlong_some, Affine.Point.cast_some hbase_inc, Affine.Point.some.injEq]
      exact ⟨map_ofNat _ 6, by rw [map_neg, map_ofNat]⟩
    have hredy : red1 (inc (.some (6 : Kneg67) (-15 : Kneg67) nonsingular_yK37a_loc)) =
        Affine.Point.some _ _ hns17 := by
      rw [hinc]
      exact Affine.Point.reductionHom_some_of_valuation_le_one v hnsK17 hval6 hns17
    change back (castW (red1 (inc (.some (6 : Kneg67) (-15 : Kneg67) nonsingular_yK37a_loc)))) = _
    rw [hredy]
    simp only [castW, back, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
      Function.comp_apply, AddEquiv.cast_apply, AddMonoidHom.mk'_apply]
    rw [Affine.Point.cast_some hred_eq, Affine.Point.mapAlong_some, Affine.Point.cast_some hback_eq]
    congr 1
    · have hsub : (⟨(6 : K17), (v.mem_valuationSubring_iff _).mpr hval6⟩ : O17) = (6 : O17) :=
        Subtype.ext rfl
      rw [hsub, map_ofNat, map_ofNat]
    · have hsub : (⟨(-15 : K17), (v.mem_valuationSubring_iff _).mpr hval15⟩ : O17) = (-15 : O17) :=
        Subtype.ext rfl
      rw [hsub, map_neg, map_ofNat, map_neg, map_ofNat]
  have hΦ18 : (18 : ℕ) • Φ Q = 0 := by
    have hfinP : Finite (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.Point :=
      Nat.finite_of_card_ne_zero (by rw [natCard_curve37a1_zmod17]; norm_num)
    let _ : Fintype (curve37a1.map (Int.castRingHom (ZMod 17))).toAffine.Point :=
      Fintype.ofFinite _
    rw [← natCard_curve37a1_zmod17, Nat.card_eq_fintype_card]
    exact card_nsmul_eq_zero
  have hmap := congrArg Φ h18
  rw [map_nsmul, map_nsmul, hΦ18, hΦy] at hmap
  exact two_nsmul_yK37a_zmod17_ne_zero hmap.symm

/-! ### Section 3: Local condition `GoodOrVanishingAtPow E37aQ 3 w` at every place `w` of `Kneg67` -/

/-- The `3`-division polynomial on `37a1`: every nonzero `3`-torsion point `(x, y)` over any
field `F` satisfies `3 x⁴ − 6 x² + 3 x − 1 = 0`. -/
private theorem psi3_of_three_nsmul_37a1 {F : Type*} [Field F] [DecidableEq F]
    {x y : F} {h : (curve37a1.map (Int.castRingHom F)).toAffine.Nonsingular x y}
    (h3 : (3 : ℕ) • (Affine.Point.some x y h) = 0) :
    3 * x ^ 4 - 6 * x ^ 2 + 3 * x - 1 = 0 := by
  have ha1 : (curve37a1.map (Int.castRingHom F)).toAffine.a₁ = 0 := by simp [curve37a1]
  have ha2 : (curve37a1.map (Int.castRingHom F)).toAffine.a₂ = 0 := by simp [curve37a1]
  have ha3 : (curve37a1.map (Int.castRingHom F)).toAffine.a₃ = 1 := by simp [curve37a1]
  have ha4 : (curve37a1.map (Int.castRingHom F)).toAffine.a₄ = -1 := by simp [curve37a1]
  have ha6 : (curve37a1.map (Int.castRingHom F)).toAffine.a₆ = 0 := by simp [curve37a1]
  have heq : y ^ 2 + y = x ^ 3 - x := by
    have h' := h.1
    rw [Affine.equation_iff, ha1, ha2, ha3, ha4, ha6] at h'
    linear_combination h'
  have h2eq : (2 : ℕ) • (Affine.Point.some x y h) = -Affine.Point.some x y h :=
    eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact h3)
  have hYne : y ≠ (curve37a1.map (Int.castRingHom F)).toAffine.negY x y := by
    intro hY
    have h20 : (2 : ℕ) • (Affine.Point.some x y h) = 0 := by
      rw [two_nsmul, Affine.Point.add_of_Y_eq rfl hY]
    rw [h20, Affine.Point.neg_some] at h2eq
    exact Affine.Point.some_ne_zero _ h2eq.symm
  rw [two_nsmul, Affine.Point.add_of_Y_ne hYne, Affine.Point.neg_some] at h2eq
  injection h2eq with hx _
  rw [Affine.addX, Affine.slope_of_Y_ne rfl hYne, Affine.negY, ha1, ha2, ha3, ha4] at hx
  have hden : 2 * y + 1 ≠ 0 := by
    intro h0
    apply hYne
    rw [Affine.negY, ha1, ha3]
    linear_combination h0
  have hsq : (3 * x ^ 2 - 1) ^ 2 = 3 * x * (2 * y + 1) ^ 2 := by
    have hx' : ((3 * x ^ 2 - 1) / (2 * y + 1)) ^ 2 - x - x = x := by
      have h1 : 3 * x ^ 2 + 2 * 0 * x + -1 - 0 * y = 3 * x ^ 2 - 1 := by ring
      have h2 : y - (-y - 0 * x - 1) = 2 * y + 1 := by ring
      rw [h1, h2] at hx
      linear_combination hx
    field_simp [hden] at hx'
    linear_combination hx'
  linear_combination -hsq - 12 * x * heq

private theorem zmod37_psi3_roots :
    ∀ a : ZMod 37, 3 * a ^ 4 - 6 * a ^ 2 + 3 * a - 1 = 0 → a = 5 ∨ a = 22 := by
  decide

private theorem zmod37_no_y_22 :
    ∀ b : ZMod 37, b ^ 2 + b ≠ (22 : ZMod 37) ^ 3 - 22 := by
  decide

private theorem zmod37_unique_y_5 :
    ∀ b : ZMod 37, b ^ 2 + b = (5 : ZMod 37) ^ 3 - 5 → b = 18 := by
  decide

/-- An ideal of `𝓞 Kneg67` of prime absolute norm `37` is maximal and nonzero. -/
private theorem isMaximal_and_ne_bot_of_absNorm_37 {I : Ideal (𝓞 Kneg67)}
    (hI : Ideal.absNorm I = 37) : I.IsMaximal ∧ I ≠ ⊥ := by
  have hne : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hI
    norm_num at hI
  have hne_top : I ≠ ⊤ := by
    intro htop
    rw [htop, Ideal.absNorm_top] at hI
    norm_num at hI
  refine ⟨⟨⟨hne_top, fun J hIJ ↦ ?_⟩⟩, hne⟩
  by_contra hJtop
  have hdvd : Ideal.absNorm J ∣ Ideal.absNorm I := Ideal.absNorm_dvd_absNorm_of_le hIJ.le
  rw [hI] at hdvd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 37)).mp hdvd with h1 | h37
  · exact hJtop (Ideal.absNorm_eq_one_iff.mp h1)
  · have habs_card : ∀ K' : Ideal (𝓞 Kneg67), Nat.card (𝓞 Kneg67 ⧸ K') = Ideal.absNorm K' := by
      intro K'
      rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
      rfl
    have hfinI : Finite (𝓞 Kneg67 ⧸ I) := Nat.finite_of_card_ne_zero (by rw [habs_card, hI]; norm_num)
    have hfinJ : Finite (𝓞 Kneg67 ⧸ J) := Nat.finite_of_card_ne_zero (by rw [habs_card, h37]; norm_num)
    let _ : Fintype (𝓞 Kneg67 ⧸ I) := Fintype.ofFinite _
    let _ : Fintype (𝓞 Kneg67 ⧸ J) := Fintype.ofFinite _
    have hcard_eq : Fintype.card (𝓞 Kneg67 ⧸ I) = Fintype.card (𝓞 Kneg67 ⧸ J) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, habs_card, habs_card, hI, h37]
    let f : 𝓞 Kneg67 ⧸ I →+* 𝓞 Kneg67 ⧸ J := Ideal.Quotient.factor hIJ.le
    have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hIJ.le
    have hinj : Function.Injective f :=
      ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩).1
    apply hIJ.ne
    apply le_antisymm hIJ.le
    intro x hx
    have h0 : f (Ideal.Quotient.mk I x) = f 0 := by
      simp [f, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj h0)

private theorem asIdeal_eq_𝔫_or_𝔫'_of_mem_37 (w : HeightOneSpectrum (𝓞 Kneg67))
    (h37 : (37 : 𝓞 Kneg67) ∈ w.asIdeal) :
    w.asIdeal = heegnerPrime37Neg67.𝔫 ∨ w.asIdeal = heegnerPrime37Neg67.𝔫' := by
  have hle : heegnerPrime37Neg67.𝔫 * heegnerPrime37Neg67.𝔫' ≤ w.asIdeal := by
    rw [heegnerPrime37Neg67_mul, Ideal.span_singleton_le_iff_mem]
    exact h37
  have hmax1 := (isMaximal_and_ne_bot_of_absNorm_37 heegnerPrime37Neg67.absNorm_𝔫).1
  have hmax2 := (isMaximal_and_ne_bot_of_absNorm_37 heegnerPrime37Neg67.absNorm_𝔫').1
  rcases w.isPrime.mul_le.mp hle with h1 | h2
  · exact Or.inl (hmax1.eq_of_le w.isPrime.ne_top h1).symm
  · exact Or.inr (hmax2.eq_of_le w.isPrime.ne_top h2).symm

private theorem not_sq_dvd_span_37 (w : HeightOneSpectrum (𝓞 Kneg67))
    (h37 : (37 : 𝓞 Kneg67) ∈ w.asIdeal) :
    ¬ w.asIdeal ^ 2 ∣ Ideal.span {(37 : 𝓞 Kneg67)} := by
  rintro ⟨J, hJ⟩
  rw [← heegnerPrime37Neg67_mul, sq, mul_assoc] at hJ
  have ⟨hmax1, hne1⟩ := isMaximal_and_ne_bot_of_absNorm_37 heegnerPrime37Neg67.absNorm_𝔫
  have ⟨hmax2, hne2⟩ := isMaximal_and_ne_bot_of_absNorm_37 heegnerPrime37Neg67.absNorm_𝔫'
  rcases asIdeal_eq_𝔫_or_𝔫'_of_mem_37 w h37 with h | h
  · rw [h] at hJ
    have hcancel : heegnerPrime37Neg67.𝔫' = heegnerPrime37Neg67.𝔫 * J :=
      mul_left_cancel₀ (M₀ := Ideal (𝓞 Kneg67)) hne1 hJ
    have hle : heegnerPrime37Neg67.𝔫' ≤ heegnerPrime37Neg67.𝔫 := by
      rw [hcancel]; exact Ideal.mul_le_left
    exact heegnerPrime37Neg67_ne (hmax2.eq_of_le hmax1.ne_top hle).symm
  · rw [h, mul_comm heegnerPrime37Neg67.𝔫] at hJ
    have hcancel : heegnerPrime37Neg67.𝔫 = heegnerPrime37Neg67.𝔫' * J :=
      mul_left_cancel₀ (M₀ := Ideal (𝓞 Kneg67)) hne2 hJ
    have hle : heegnerPrime37Neg67.𝔫 ≤ heegnerPrime37Neg67.𝔫' := by
      rw [hcancel]; exact Ideal.mul_le_left
    exact heegnerPrime37Neg67_ne (hmax1.eq_of_le hmax2.ne_top hle)

open scoped Classical in
/-- **Local vanishing at every place `w` of `Kneg67` for `37a1` and `p = 3`**:
good reduction for `w ∤ 37`, and `E37aQ(K_w)[3] = 0` at both split places `w ∣ 37`. -/
theorem goodOrVanishingAtPow_E37aQ_three (w : HeightOneSpectrum (𝓞 Kneg67)) :
    GoodOrVanishingAtPow TauTrack.S51.E37Q 3 w := by
  set Kw := w.adicCompletion Kneg67
  set Ow := 𝒪[Kw]
  set kw := 𝓀[Kw]
  by_cases h37 : (37 : 𝓞 Kneg67) ∈ w.asIdeal
  · -- Split bad prime `w ∣ 37`: prove `(3 : kw) ≠ 0` and `E37aQ(Kw)[3] = 0`.
    have habs : Ideal.absNorm w.asIdeal = 37 := by
      rcases asIdeal_eq_𝔫_or_𝔫'_of_mem_37 w h37 with h | h
      · rw [h]; exact heegnerPrime37Neg67.absNorm_𝔫
      · rw [h]; exact heegnerPrime37Neg67.absNorm_𝔫'
    have hcard : Nat.card kw = 37 := by
      rw [w.natCard_residueField_adicCompletion_eq_absNorm (K := Kneg67), habs]
    have hfin : Finite kw := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
    let _ : Fintype kw := Fintype.ofFinite kw
    let e37 : ZMod 37 ≃+* kw :=
      ZMod.ringEquivOfPrime kw (by decide) (by rw [← Nat.card_eq_fintype_card, hcard])
    have h3ne0 : (3 : kw) ≠ 0 := by
      have : (3 : kw) = e37 (3 : ZMod 37) := (map_ofNat e37 3).symm
      rw [this]
      intro h0
      exact absurd (e37.injective (h0.trans (map_zero e37).symm)) (by decide)
    -- Compute `Valued.v (37 : Kw) = WithZero.exp (-1)` via `intValuation_le_pow_iff_dvd`
    have hv37_eq : Valued.v (37 : Kw) = WithZero.exp (-1 : ℤ) := by
      have hcoe : (37 : Kw) = algebraMap Kneg67 Kw (37 : Kneg67) := (map_ofNat _ 37).symm
      rw [hcoe]
      refine (w.valuedAdicCompletion_eq_valuation' (K := Kneg67) (37 : Kneg67)).trans ?_
      have hcoe2 : (37 : Kneg67) = algebraMap (𝓞 Kneg67) Kneg67 (37 : 𝓞 Kneg67) :=
        (map_ofNat _ 37).symm
      rw [hcoe2, HeightOneSpectrum.valuation_of_algebraMap]
      have hle1 : w.intValuation (37 : 𝓞 Kneg67) ≤ WithZero.exp (-1 : ℤ) := by
        rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, w.intValuation_le_pow_iff_dvd, pow_one,
          Ideal.dvd_span_singleton]
        exact h37
      have hnotle2 : ¬ w.intValuation (37 : 𝓞 Kneg67) ≤ WithZero.exp (-2 : ℤ) := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, w.intValuation_le_pow_iff_dvd]
        exact not_sq_dvd_span_37 w h37
      have hgt2 : WithZero.exp (-2 : ℤ) < w.intValuation (37 : 𝓞 Kneg67) := not_le.mp hnotle2
      have hne0 : w.intValuation (37 : 𝓞 Kneg67) ≠ 0 := by
        intro h0; rw [h0] at hgt2; exact not_lt_bot hgt2
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne0
      have hm_eq : WithZero.exp (Multiplicative.toAdd m) = w.intValuation (37 : 𝓞 Kneg67) := by
        simpa [WithZero.exp] using hm
      rw [← hm_eq] at hle1 hgt2 ⊢
      have hm1 : Multiplicative.toAdd m ≤ -1 := WithZero.exp_le_exp.mp hle1
      have hm2 : -2 < Multiplicative.toAdd m := WithZero.exp_lt_exp.mp hgt2
      have : Multiplicative.toAdd m = -1 := by omega
      rw [this]
    have hval_le_iff : ∀ z : Kw, z ∈ Ow ↔ Valued.v z ≤ 1 := by
      intro z
      rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
      set eqv := w.integerEquivAdicCompletionIntegers (K := Kneg67)
      constructor
      · intro hz
        have hmem := (eqv ⟨z, hz⟩).2
        have hval : ((eqv ⟨z, hz⟩ : w.adicCompletionIntegers Kneg67) : Kw) = z := rfl
        rwa [hval] at hmem
      · intro hz
        have hmem := (eqv.symm ⟨z, hz⟩).2
        have hval : ((eqv.symm ⟨z, hz⟩ : Ow) : Kw) = z := rfl
        rwa [hval] at hmem
    have hv_nat_unit : ∀ n : ℕ, (n : ZMod 37) ≠ 0 → Valued.v (n : Kw) = 1 := fun n hn ↦ by
      have hres : IsLocalRing.residue Ow (n : Ow) ≠ 0 := by
        rw [map_natCast, show (n : kw) = e37 (n : ZMod 37) from (map_natCast e37 n).symm]
        intro h0
        exact hn (e37.injective (h0.trans (map_zero e37).symm))
      have hnotmem : (n : Ow) ∉ IsLocalRing.maximalIdeal Ow := by
        rwa [← IsLocalRing.ker_residue, RingHom.mem_ker]
      have hunit : IsUnit (n : Ow) := IsLocalRing.notMem_maximalIdeal.mp hnotmem
      have hle : Valued.v (n : Kw) ≤ 1 := (hval_le_iff _).mp (n : Ow).2
      have hge : 1 ≤ Valued.v (n : Kw) := by
        obtain ⟨u, hu⟩ := hunit
        let uinv : Ow := ((u⁻¹ : (↥Ow)ˣ) : Ow)
        have huinv : Valued.v (uinv : Kw) ≤ 1 := (hval_le_iff _).mp uinv.2
        have hmul : Valued.v (n : Kw) * Valued.v (uinv : Kw) = 1 := by
          rw [← map_mul]
          have hmulO : (n : Ow) * uinv = 1 := by
            rw [← hu]; exact u.mul_inv
          have h1 : (n : Kw) * (uinv : Kw) = 1 := by
            simpa using congrArg (fun z : Ow ↦ (z : Kw)) hmulO
          rw [h1, map_one]
        by_contra hlt
        push Not at hlt
        have hlt' : Valued.v (n : Kw) * Valued.v (uinv : Kw) < 1 := by
          calc Valued.v (n : Kw) * Valued.v (uinv : Kw)
              ≤ Valued.v (n : Kw) * 1 := mul_le_mul_of_nonneg_left huinv bot_le
            _ = Valued.v (n : Kw) := mul_one _
            _ < 1 := hlt
        rw [hmul] at hlt'
        exact lt_irrefl 1 hlt'
      exact le_antisymm hle hge
    refine Or.inr (Or.inl ⟨h3ne0, fun Q h3Q ↦ ?_⟩)
    cases Q with
    | zero => rfl
    | some x y hns =>
      exfalso
      have heqW : (TauTrack.S51.E37Q⁄Kneg67)⁄Kw = curve37a1.map (Int.castRingHom Kw) := by
        simp only [TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
        exact congrArg curve37a1.map (RingHom.ext_int _ _)
      have hpsi : 3 * x ^ 4 - 6 * x ^ 2 + 3 * x - 1 = 0 := by
        let φcast : ((TauTrack.S51.E37Q⁄Kneg67)⁄Kw).toAffine.Point ≃+
            (curve37a1.map (Int.castRingHom Kw)).toAffine.Point :=
          AddEquiv.cast (M := fun W : WeierstrassCurve Kw ↦ W.toAffine.Point) heqW
        have h3' := congrArg φcast h3Q
        rw [map_nsmul, map_zero] at h3'
        change (3 : ℕ) • AddEquiv.cast _ (Affine.Point.some x y hns) = 0 at h3'
        rw [AddEquiv.cast_apply, Affine.Point.cast_some heqW] at h3'
        exact psi3_of_three_nsmul_37a1 h3'
      have heq_xy : y ^ 2 + y = x ^ 3 - x := by
        have h' := hns.1
        rw [Affine.equation_iff] at h'
        have ha1 : ((TauTrack.S51.E37Q⁄Kneg67)⁄Kw).toAffine.a₁ = 0 := by
          simp [TauTrack.S51.E37Q, curve37a1, WeierstrassCurve.baseChange]
        have ha2 : ((TauTrack.S51.E37Q⁄Kneg67)⁄Kw).toAffine.a₂ = 0 := by
          simp [TauTrack.S51.E37Q, curve37a1, WeierstrassCurve.baseChange]
        have ha3 : ((TauTrack.S51.E37Q⁄Kneg67)⁄Kw).toAffine.a₃ = 1 := by
          simp [TauTrack.S51.E37Q, curve37a1, WeierstrassCurve.baseChange]
        have ha4 : ((TauTrack.S51.E37Q⁄Kneg67)⁄Kw).toAffine.a₄ = -1 := by
          simp [TauTrack.S51.E37Q, curve37a1, WeierstrassCurve.baseChange]
        have ha6 : ((TauTrack.S51.E37Q⁄Kneg67)⁄Kw).toAffine.a₆ = 0 := by
          simp [TauTrack.S51.E37Q, curve37a1, WeierstrassCurve.baseChange]
        rw [ha1, ha2, ha3, ha4, ha6] at h'
        linear_combination h'
      have hv3 : Valued.v (3 : Kw) = 1 := hv_nat_unit 3 (by decide)
      have hv6 : Valued.v (6 : Kw) = 1 := hv_nat_unit 6 (by decide)
      -- Step 1: `Valued.v x ≤ 1`
      have hvx : Valued.v x ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h1lt2 : 1 < Valued.v x ^ 2 := by
          rw [sq]
          exact lt_trans hgt (by simpa using mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt))
        have hlt24 : Valued.v x ^ 2 < Valued.v x ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
          simpa using mul_lt_mul_of_pos_left h1lt2 (lt_trans zero_lt_one h1lt2)
        have hlt14 : Valued.v x < Valued.v x ^ 4 :=
          lt_trans (by
            rw [sq]; simpa using mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt)) hlt24
        have hlt04 : 1 < Valued.v x ^ 4 := lt_trans hgt hlt14
        have hrhs : Valued.v (6 * x ^ 2 - 3 * x + 1) < Valued.v x ^ 4 := by
          refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ (by simpa using hlt04))
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [map_mul, hv6, one_mul, map_pow]; exact hlt24
          · rw [map_mul, hv3, one_mul]; exact hlt14
        have hlhs : Valued.v (3 * x ^ 4) = Valued.v x ^ 4 := by
          rw [map_mul, hv3, one_mul, map_pow]
        have hEq : 3 * x ^ 4 = 6 * x ^ 2 - 3 * x + 1 := by linear_combination hpsi
        rw [hEq] at hlhs
        exact ne_of_lt hrhs hlhs
      -- Step 2: `Valued.v y ≤ 1`
      have hvy : Valued.v y ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hy2 : Valued.v y < Valued.v (y ^ 2) := by
          rw [map_pow, sq]
          simpa using mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt)
        have hlhs : Valued.v (y ^ 2 + y) = Valued.v (y ^ 2) := by
          rw [add_comm]; exact Valuation.map_add_eq_of_lt_right _ hy2
        have hrhs : Valued.v (x ^ 3 - x) ≤ 1 := by
          refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hvx)
          rw [map_pow]
          exact pow_le_one₀ bot_le hvx
        rw [heq_xy] at hlhs
        have : 1 < Valued.v (y ^ 2) := lt_trans hgt hy2
        exact not_lt_of_ge hrhs (hlhs ▸ this)
      -- Step 3: Reduce mod `w` via `e37.symm` to force `x ≡ 5` and `y ≡ 18 (mod w)`
      let xO : Ow := ⟨x, (hval_le_iff x).mpr hvx⟩
      let yO : Ow := ⟨y, (hval_le_iff y).mpr hvy⟩
      let xb : ZMod 37 := e37.symm (IsLocalRing.residue Ow xO)
      let yb : ZMod 37 := e37.symm (IsLocalRing.residue Ow yO)
      have hpsiO : 3 * xO ^ 4 - 6 * xO ^ 2 + 3 * xO - 1 = 0 := Subtype.ext (by
        change 3 * x ^ 4 - 6 * x ^ 2 + 3 * x - 1 = 0; exact hpsi)
      have heqO : yO ^ 2 + yO = xO ^ 3 - xO := Subtype.ext (by
        change y ^ 2 + y = x ^ 3 - x; exact heq_xy)
      have hpsib : 3 * xb ^ 4 - 6 * xb ^ 2 + 3 * xb - 1 = 0 := by
        have := congrArg (fun z : Ow ↦ e37.symm (IsLocalRing.residue Ow z)) hpsiO
        simpa only [xb, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_zero] using this
      have heqb : yb ^ 2 + yb = xb ^ 3 - xb := by
        have := congrArg (fun z : Ow ↦ e37.symm (IsLocalRing.residue Ow z)) heqO
        simpa only [xb, yb, map_sub, map_add, map_pow] using this
      have hxb : xb = 5 := by
        rcases zmod37_psi3_roots xb hpsib with h5 | h22
        · exact h5
        · rw [h22] at heqb; exact absurd heqb (zmod37_no_y_22 yb)
      have hyb : yb = 18 := zmod37_unique_y_5 yb (hxb ▸ heqb)
      -- Step 4: Lift mod `w` to `x = 5 + 37 u`, `y = 18 + 37 t` with `v u ≤ 1, v t ≤ 1`
      have hval_lt_one_le : ∀ z : Kw, Valued.v z < 1 → Valued.v z ≤ WithZero.exp (-1 : ℤ) := by
        intro z hz
        by_cases hz0 : Valued.v z = 0
        · rw [hz0]; exact bot_le
        · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hz0
          have hm_eq : WithZero.exp (Multiplicative.toAdd m) = Valued.v z := by
            simpa [WithZero.exp] using hm
          rw [← hm_eq] at hz ⊢
          have hm0 : Multiplicative.toAdd m < 0 := WithZero.exp_lt_exp.mp (by simpa using hz)
          exact WithZero.exp_le_exp.mpr (by omega)
      have hmem_max_lt : ∀ z : Ow, z ∈ IsLocalRing.maximalIdeal Ow → Valued.v (z : Kw) < 1 := by
        intro z hz
        have hle : Valued.v (z : Kw) ≤ 1 := (hval_le_iff _).mp z.2
        refine lt_of_le_of_ne hle fun h1 ↦ ?_
        have hne0 : (z : Kw) ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
        have hinv_le : Valued.v ((z : Kw)⁻¹) ≤ 1 := by rw [map_inv₀, h1, inv_one]
        let zi : Ow := ⟨(z : Kw)⁻¹, (hval_le_iff _).mpr hinv_le⟩
        have hunit : IsUnit z := isUnit_iff_exists_inv.mpr ⟨zi, Subtype.ext (mul_inv_cancel₀ hne0)⟩
        exact IsLocalRing.notMem_maximalIdeal.mpr hunit hz
      have hx5_lt : Valued.v (x - 5) < 1 := by
        have hres0 : IsLocalRing.residue Ow (xO - 5) = 0 := by
          apply e37.symm.injective
          simp only [map_sub, map_ofNat, map_zero]
          exact sub_eq_zero.mpr hxb
        have hmem : xO - 5 ∈ IsLocalRing.maximalIdeal Ow := by
          rwa [← IsLocalRing.ker_residue, RingHom.mem_ker]
        exact hmem_max_lt (xO - 5) hmem
      have hy18_lt : Valued.v (y - 18) < 1 := by
        have hres0 : IsLocalRing.residue Ow (yO - 18) = 0 := by
          apply e37.symm.injective
          simp only [map_sub, map_ofNat, map_zero]
          exact sub_eq_zero.mpr hyb
        have hmem : yO - 18 ∈ IsLocalRing.maximalIdeal Ow := by
          rwa [← IsLocalRing.ker_residue, RingHom.mem_ker]
        exact hmem_max_lt (yO - 18) hmem
      have h37_ne0 : (37 : Kw) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hv37_eq
        exact absurd hv37_eq.symm WithZero.coe_ne_zero
      let u : Kw := (x - 5) / 37
      let t : Kw := (y - 18) / 37
      have hx_eq : x = 5 + 37 * u := by
        simp only [u]; field_simp [h37_ne0]; ring
      have hy_eq : y = 18 + 37 * t := by
        simp only [t]; field_simp [h37_ne0]; ring
      have hv37_pos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (37 : Kw) := by
        rw [hv37_eq]; exact WithZero.zero_lt_coe _
      have hvu : Valued.v u ≤ 1 := by
        have hmul : Valued.v (37 : Kw) * Valued.v u ≤ Valued.v (37 : Kw) * 1 := by
          rw [← map_mul, show (37 : Kw) * u = x - 5 by linear_combination -hx_eq, mul_one, hv37_eq]
          exact hval_lt_one_le _ hx5_lt
        exact le_of_mul_le_mul_left hmul hv37_pos
      have hvt : Valued.v t ≤ 1 := by
        have hmul : Valued.v (37 : Kw) * Valued.v t ≤ Valued.v (37 : Kw) * 1 := by
          rw [← map_mul, show (37 : Kw) * t = y - 18 by linear_combination -hy_eq, mul_one, hv37_eq]
          exact hval_lt_one_le _ hy18_lt
        exact le_of_mul_le_mul_left hmul hv37_pos
      -- Step 5: Mod `37²` contradiction: `37 * (6 + 37 * (...)) = 0` forces `v 6 ≤ exp (-1) < 1`
      have h37_mul : (37 : Kw) * (6 + 37 * (t ^ 2 + t - 2 * u - 15 * u ^ 2 - 37 * u ^ 3)) = 0 := by
        rw [hx_eq, hy_eq] at heq_xy
        linear_combination heq_xy
      have h6eq : (6 : Kw) = -(37 : Kw) * (t ^ 2 + t - 2 * u - 15 * u ^ 2 - 37 * u ^ 3) := by
        have h0 := (mul_eq_zero.mp h37_mul).resolve_left h37_ne0
        linear_combination h0
      have hv_int : ∀ n : ℕ, Valued.v (n : Kw) ≤ 1 := fun n ↦ (hval_le_iff _).mp (n : Ow).2
      have hv_poly : Valued.v (t ^ 2 + t - 2 * u - 15 * u ^ 2 - 37 * u ^ 3) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
          · refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
            · refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hvt)
              rw [map_pow]; exact pow_le_one₀ bot_le hvt
            · rw [map_mul]; exact mul_le_one' (hv_int 2) hvu
          · rw [map_mul, map_pow]; exact mul_le_one' (hv_int 15) (pow_le_one₀ bot_le hvu)
        · rw [map_mul, map_pow]; exact mul_le_one' (hv_int 37) (pow_le_one₀ bot_le hvu)
      have hv6_le : Valued.v (6 : Kw) ≤ WithZero.exp (-1 : ℤ) := by
        rw [h6eq, map_mul, Valuation.map_neg, hv37_eq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hv_poly bot_le
      rw [hv6] at hv6_le
      have hcontra : (0 : ℤ) ≤ -1 := WithZero.exp_le_exp.mp (by simpa [WithZero.exp] using hv6_le)
      omega
  · -- Good reduction away from `37`
    left
    let W_O : WeierstrassCurve Ow := curve37a1.map (Int.castRingHom Ow)
    have hbase : W_O.baseChange Kw = (TauTrack.S51.E37Q⁄Kneg67)⁄Kw := by
      simp only [W_O, TauTrack.S51.E37Q, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      exact congrArg curve37a1.map (RingHom.ext_int _ _)
    have hint : IsIntegral Ow ((TauTrack.S51.E37Q⁄Kneg67)⁄Kw) := ⟨W_O, hbase.symm⟩
    refine ⟨hint, ?_⟩
    rw [integralModel_eq_of_baseChange_eq hbase, isElliptic_iff, map_Δ, eq_intCast, Δ_curve37a1_loc]
    set eqv := w.integerEquivAdicCompletionIntegers (K := Kneg67)
    have h37O : ((37 : ℤ) : Ow) =
        eqv.symm (algebraMap (𝓞 Kneg67) (w.adicCompletionIntegers Kneg67) (37 : 𝓞 Kneg67)) := by
      rw [map_ofNat, map_ofNat]; norm_cast
    rw [h37O]
    apply RingHom.isUnit_map eqv.symm.toRingHom
    rw [HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff]
    exact h37

end TauTrack.KolyvaginDeep
