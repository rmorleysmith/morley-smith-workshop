/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P11m103.DescentPrimes
import TauTrack.RankTwoTwist.P11m103.Descent11
import TauTrack.RankTwoTwist.P11m103.Descent2

/-!
# The 2-descent for `E = 11a1 ⊗ χ₋₁₀₃`: `#Sel₂ ≤ 4` and `rank E(ℚ) = 2`

Let `Φ : M → (ℤ/2)²` be the parities of the valuations at the primes `w₁ = (2θ² − 2θ + 3)` and
`w₃ = (4θ² − 4θ − 1)` above 103 (`parityMap`). A 2-Selmer class `m` with `Φ m = 0` has even
valuation everywhere: outside `{2, 11, 103}` by TauCeti's bound, at `(θ)` by the norm, at the
primes above 11 by the norm and the local condition at 11, at `w₁` and `w₃` by `Φ m = 0`, and at
the third prime above 103 by the norm (`DescentPrimes.two_dvd_of_onehundredthree_mem`). So
`m` lies in the kernel of the norm on `A(∅, 2)`, which has order 4 (unit rank 1, class number 1:
`S52.Cubic44`) and contains the class of `−1`, of norm `−1`; that kernel has order at most 2 and
contains the class `η` of the unit `1 − θ` of norm 1 (`epsM`). Since `η` fails the local
condition at 2 (`Descent2`, a congruence modulo 4 after `Index11.Descent`), `m = 1`: `Φ` is
injective on `Sel₂`, and

* `card_selmerGroup₂_modelW_le_four`: **`#Sel₂(W/ℚ) ≤ 4`**, for every auxiliary family `Loc`;
* `finrank_point_modelW_le_two`, `finrank_point_EQ`: with `W(ℚ)[2] = 0` and the two independent
  integral points of `P11m103.Curve` (on `W`, `WQ_eq_modelW`), **`rank E(ℚ) = 2`**;
* `card_selmerGroup₂_modelW_eq_four`: `#Sel₂ = 4`, so `Ш(E/ℚ)[2] = 0`
  (`sha_torsionBy_two_modelW`).

This is Cassels' and Cremona's 2-descent by the cubic algebra, assembled as in
`TwistFamily.ShaTwo19`, `S51.Rank389Exact` and `RankTwoTwist/P19m83`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD TauTrack.S52
open TauTrack.RankTwoTwist.L11 (placeEleven)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P11m103.Descent

/-! ### 1. The class `η` of the unit `1 − θ` of norm 1 -/

section Norm

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
  (hmin : minpoly ℤ θ = X ^ 3 - 2 * X ^ 2 + 2)
  (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)

include hmin hgen in
/-- `N(1 − θ) = m(1) = 1`. -/
theorem norm_one_sub_generator : Algebra.norm ℚ ((1 - θ : 𝓞 K) : K) = 1 := by
  have h := TauTrack.RankTwoTwist.L11.norm_int_quad hmin hgen 1 (-1) 0
  push_cast at h
  rw [← Algebra.coe_norm_int, show (1 - θ : 𝓞 K) = 1 + -1 * θ + 0 * θ ^ 2 by ring, h]
  norm_num

end Norm

/-- `1 − θ` as a unit of `𝓞 K`, with inverse `θ² − θ − 1`. -/
noncomputable def epsO (p : modelW.toAffine.f.Factors) : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ where
  val := 1 - thetaW p
  inv := thetaW p ^ 2 - thetaW p - 1
  val_inv := by linear_combination (-1) * Cubic44.generator_eq (minpoly_thetaW p)
  inv_val := by linear_combination (-1) * Cubic44.generator_eq (minpoly_thetaW p)

/-- `1 − θ` as a unit of the factor ring. -/
noncomputable def epsR (p : modelW.toAffine.f.Factors) :
    (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
  Units.map (factorEquivW p).symm.toRingHom.toMonoidHom (epsO p)

/-- `1 − θ` as a unit of the field factor. -/
noncomputable def epsK (p : modelW.toAffine.f.Factors) : (AdjoinRoot (p : ℚ[X]))ˣ :=
  Units.map (algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p →*
      AdjoinRoot (p : ℚ[X])) (epsR p)

theorem coe_epsK (p : modelW.toAffine.f.Factors) :
    (epsK p : AdjoinRoot (p : ℚ[X])) = 1 - (thetaW p : AdjoinRoot (p : ℚ[X])) := by
  rw [epsK, Units.coe_map, epsR, Units.coe_map]
  change algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X]))
    ((factorEquivW p).symm (1 - thetaW p)) = _
  rw [← algebraMap_factorEquivW, RingEquiv.apply_symm_apply]
  rfl

/-- The class `η ∈ M` whose component is `1 − θ`. -/
noncomputable def epsM : modelW.toAffine.M :=
  (AdjoinRoot.modPowEquivPiFactors modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f 2).symm
    fun p ↦ QuotientGroup.mk (epsK p)

/-- **`η` is unramified**: `1 − θ` is a unit. -/
theorem epsM_mem_selmerGroupA_empty : epsM ∈ modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [epsM, MulEquiv.apply_symm_apply, mem_selmerGroupFactor_unit_iff]
  intro w _
  rw [epsK, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

/-- A representative of `η` and its component `(1 − θ) z²`. -/
theorem exists_rep_epsM : ∃ u : modelW.toAffine.Aˣ, (QuotientGroup.mk u : modelW.toAffine.M) =
    epsM ∧ ∃ z : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]), z ≠ 0 ∧
      AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f default
        (u : modelW.toAffine.A) =
        ((1 - thetaW default : 𝓞 (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))) :
          AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) * z ^ 2 := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective epsM
  refine ⟨u, hu, ?_⟩
  have h := congrArg (fun m ↦ AdjoinRoot.modPowEquivPiFactors modelW.toAffine.f_ne_zero
    modelW.toAffine.squarefree_f 2 m default) hu
  simp only [AdjoinRoot.modPowEquivPiFactors_mk, epsM, MulEquiv.apply_symm_apply] at h
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp h
  have hz' : (z : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) ^ 2 =
      ((Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f
        default).toRingHom.toMonoidHom u)⁻¹ * epsK default :
          (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))ˣ) := by
    rw [← hz]
    rfl
  refine ⟨((z⁻¹ : (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))ˣ) :
    AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])), Units.ne_zero _, ?_⟩
  rw [show ((1 - thetaW default : 𝓞 (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))) :
      AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) = epsK default from
      (coe_epsK default).symm]
  have hu' : Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f default).toRingHom.toMonoidHom u = epsK default * (z⁻¹) ^ 2 := by
    have hz'' : z ^ 2 = (Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f default).toRingHom.toMonoidHom u)⁻¹ * epsK default :=
      Units.ext hz'
    rw [inv_pow, hz'', mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have h2 := congrArg (fun v : (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))ˣ ↦
    (v : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))) hu'
  simpa using h2

/-- **`N(η) = 1`**: `N(1 − θ) = 1`. -/
theorem normM_epsM : modelW.toAffine.normM epsM = 1 := by
  obtain ⟨u, hu, z, hz, h⟩ := exists_rep_epsM
  rw [← hu, normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  refine ⟨Algebra.norm ℚ z, ?_⟩
  have hN : Algebra.norm ℚ (u : modelW.toAffine.A) =
      Algebra.norm ℚ ((1 - thetaW default :
        𝓞 (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))) :
          AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) * Algebra.norm ℚ z ^ 2 := by
    have h0 := AdjoinRoot.norm_eq_prod_norm_projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f (u : modelW.toAffine.A)
    rw [Fintype.prod_unique, h, map_mul, map_pow] at h0
    exact h0
  have h1 : Algebra.norm ℚ ((1 - thetaW default :
      𝓞 (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))) :
        AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) = 1 :=
    norm_one_sub_generator (minpoly_thetaW default) (adjoin_thetaW default)
  rw [h1, one_mul] at hN
  simpa using hN.symm

/-- **`η` is not in the 2-Selmer group**: it fails the local condition at 2. -/
theorem epsM_notMem_selmerGroup₂ {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    epsM ∉ modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc := by
  intro hm
  obtain ⟨u, hu, z, hz, h⟩ := exists_rep_epsM
  rw [← hu] at hm
  have hloc := ((modelW.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1
    TauTrack.Index11.Descent.placeTwo
  exact false_of_localCondition_two_of_projFactor_eq hloc h

/-! ### 2. The parity map at two primes above 103 -/

/-- The reduction `ℤ → ℤ/2`, multiplicatively. -/
noncomputable def mod2 : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  (Int.castAddHom (ZMod 2)).toMultiplicative

/-- The valuations at `w₁ = (2θ² − 2θ + 3)` and `w₃ = (4θ² − 4θ − 1)` of the component of a
unit, mod 2. -/
noncomputable def parityUnits :
    modelW.toAffine.Aˣ →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  MonoidHom.prod
    (mod2.comp ((w₁ default).valuationOfNeZero.comp
      (Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f
        default).toRingHom.toMonoidHom)))
    (mod2.comp ((w₃ default).valuationOfNeZero.comp
      (Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f
        default).toRingHom.toMonoidHom)))

theorem sq_eq_one_zmod2 (a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : a ^ 2 = 1 := by
  obtain ⟨a, b⟩ := a
  have h : ∀ c : Multiplicative (ZMod 2), c ^ 2 = 1 := by decide
  exact Prod.ext (h a) (h b)

/-- `Φ : M → (ℤ/2)²`, the parities of the valuations at `w₁ = (2θ² − 2θ + 3)` and
`w₃ = (4θ² − 4θ − 1)`. -/
noncomputable def parityMap :
    modelW.toAffine.M →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  QuotientGroup.lift _ parityUnits (by
    rintro _ ⟨v, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    exact sq_eq_one_zmod2 _)

theorem two_dvd_of_parityMap_eq_one {u : modelW.toAffine.Aˣ}
    (h : parityMap (QuotientGroup.mk u : modelW.toAffine.M) = 1) :
    (2 : ℤ) ∣ Multiplicative.toAdd ((w₁ default).valuationOfNeZero
        (Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f
          default).toRingHom.toMonoidHom u)) ∧
      (2 : ℤ) ∣ Multiplicative.toAdd ((w₃ default).valuationOfNeZero
        (Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f
          default).toRingHom.toMonoidHom u)) := by
  rw [parityMap, QuotientGroup.lift_mk, Prod.ext_iff] at h
  simp only [parityUnits, MonoidHom.prod_apply, MonoidHom.coe_comp, Function.comp_apply,
    Prod.fst_one, Prod.snd_one, mod2, AddMonoidHom.toMultiplicative_apply_apply] at h
  obtain ⟨h1, h3⟩ := h
  constructor
  · have h1' := congrArg Multiplicative.toAdd h1
    rw [toAdd_ofAdd, toAdd_one, Int.coe_castAddHom] at h1'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1'
  · have h3' := congrArg Multiplicative.toAdd h3
    rw [toAdd_ofAdd, toAdd_one, Int.coe_castAddHom] at h3'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h3'

open scoped Classical in
/-- **A 2-Selmer class killed by `Φ` lies in `A(∅, 2)`.** -/
theorem mem_selmerGroupA_empty_of_parityMap {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] {m : modelW.toAffine.M}
    (hm : m ∈ modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) (hΦ : parityMap m = 1) :
    m ∈ modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  have hS := selmerGroup₂_modelW_le_selmerGroupA Loc hm
  have hm' := (modelW.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  have hloc := hm'.2.1 placeEleven
  have hpar := two_dvd_of_parityMap_eq_one hΦ
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  obtain rfl : p = default := Subsingleton.elim _ _
  have hSp := hS default
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  have hN := isSquare_norm_projFactor_modelW u hm'.1 default
  have hE := even_valuation_ev11_of_localCondition default hloc
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) placesW
  · have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal ∨
        (11 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal ∨
        (103 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw
    simp only [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    rcases h with h2 | h11 | h103
    · exact two_dvd_of_two_mem_W default w h2 _ (by simpa using hN)
    · exact two_dvd_of_eleven_mem_W default w h11 _ (by simpa using hN) (by simpa using hE)
    · exact two_dvd_of_onehundredthree_mem default w h103 _ (by simpa using hN) hpar.1 hpar.2
  · exact hSp w hw

/-! ### 3. `#A(∅, 2) = 4` and `#Sel₂ ≤ 4` -/

/-- **`#A(∅, 2) = 4`**: the field factor has unit rank 1 and class number 1 (`Cubic44`). -/
theorem card_selmerGroupA_empty_modelW :
    Nat.card (modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  have hmin := minpoly_thetaW (default : modelW.toAffine.f.Factors)
  have hgen := adjoin_thetaW (default : modelW.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic44.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic44.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-- In a finite group of order at most 2, two elements different from `1` are equal. -/
theorem eq_of_ne_one_of_card_le_two {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 2)
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  classical
  have := Fintype.ofFinite G
  by_contra hab
  have h3 : ({1, a, b} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm ha, Ne.symm hb]), Finset.card_pair hab]
  have h4 := Finset.card_le_univ ({1, a, b} : Finset G)
  rw [h3, ← Nat.card_eq_fintype_card] at h4
  omega

open scoped Classical in
/-- **`#Sel₂(W/ℚ) ≤ 4`**, for every auxiliary family `Loc`: `Φ` is injective on `Sel₂`. -/
theorem card_selmerGroup₂_modelW_le_four {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 4 := by
  have hA := card_selmerGroupA_empty_modelW
  have : Finite (modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  set φ := modelW.toAffine.normM.domRestrict (modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  -- the norm kernel in `A(∅, 2)` has order at most 2
  have hne : φ ⟨_, modelW.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩ ≠ 1 := by
    rw [MonoidHom.domRestrict_apply, normM_neg_one, Ne,
      TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  have hrange : 2 ≤ Nat.card φ.range :=
    Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨1, ⟨_, _, rfl⟩, fun h1 ↦ hne (congrArg Subtype.val h1).symm⟩⟩
  have hmul := Subgroup.card_ker_mul_card_range φ
  rw [hA] at hmul
  have hk : Nat.card φ.ker ≤ 2 := by nlinarith
  -- `Φ` is injective on `Sel₂`
  have hinj : ∀ m ∈ modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc, parityMap m = 1 → m = 1 := by
    intro m hm hΦ
    by_contra hm1
    have hmA := mem_selmerGroupA_empty_of_parityMap Loc hm hΦ
    have hmN := ((modelW.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
    have hη1 : epsM ≠ 1 := fun h ↦ epsM_notMem_selmerGroup₂ Loc (h ▸ Subgroup.one_mem _)
    have heq := eq_of_ne_one_of_card_le_two hk
      (a := ⟨⟨m, hmA⟩, by rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply]; exact hmN⟩)
      (b := ⟨⟨epsM, epsM_mem_selmerGroupA_empty⟩,
        by rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply]; exact normM_epsM⟩)
      (fun h ↦ hm1 (congrArg (fun x : φ.ker ↦ ((x : modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) :
        modelW.toAffine.M)) h))
      (fun h ↦ hη1 (congrArg (fun x : φ.ker ↦ ((x : modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) :
        modelW.toAffine.M)) h))
    have hme : m = epsM := congrArg (fun x : φ.ker ↦
      ((x : modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) : modelW.toAffine.M)) heq
    exact epsM_notMem_selmerGroup₂ Loc (hme ▸ hm)
  have hΦinj : Function.Injective
      (fun m : modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ↦ parityMap (m : modelW.toAffine.M)) := by
    intro a b hab
    have h := hinj ((a : modelW.toAffine.M) * (b : modelW.toAffine.M)⁻¹)
      (Subgroup.mul_mem _ a.2 (Subgroup.inv_mem _ b.2))
      (by simp only at hab; rw [map_mul, map_inv, hab, mul_inv_cancel])
    exact Subtype.ext (mul_inv_eq_one.mp h)
  refine (Nat.card_le_card_of_injective _ hΦinj).trans ?_
  simp [Nat.card_eq_fintype_card]

/-! ### 4. `W(ℚ)[2] = 0` and the rank -/

/-- The curve `WQ` of `P11m103.Curve`, base-changed from `ℤ`, is the model `W`. -/
theorem WQ_eq_modelW : WQ = modelW := by
  ext <;> simp [WQ, curveW, WeierstrassCurve.baseChange]

theorem torsion_modelW_eq_bot : AddCommGroup.torsion modelW.toAffine.Point = ⊥ :=
  WQ_eq_modelW ▸ torsion_WQ_eq_bot

theorem two_le_finrank_point_modelW : 2 ≤ finrank ℤ modelW.toAffine.Point :=
  WQ_eq_modelW ▸ two_le_finrank_point_WQ

/-- `W(ℚ)[2]` is trivial, whichever decidable equality the group law is built from. -/
theorem card_ker_nsmul_two_modelW [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := modelW.toAffine.Point) 2).ker = 1 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  have hbot : (nsmulAddMonoidHom (α := modelW.toAffine.Point) 2).ker = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hP
    have h : P ∈ AddCommGroup.torsion modelW.toAffine.Point :=
      (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, hP⟩)
    rwa [torsion_modelW_eq_bot, AddSubgroup.mem_bot] at h
  rw [hbot, AddSubgroup.card_bot]

/-- The rank of `W` is at most 2, whichever decidable equality the group law uses. -/
theorem finrank_point_modelW_le_two [inst : DecidableEq ℚ] :
    finrank ℤ modelW.toAffine.Point ≤ 2 := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := modelW.toAffine.pow_rank_le_card_selmerGroup₂ (fun _ : Unit ↦ ℝ)
  rw [@card_ker_nsmul_two_modelW fun a b ↦ Classical.propDecidable (a = b), mul_one] at h
  have h2 := h.trans (card_selmerGroup₂_modelW_le_four _)
  by_contra hr
  rw [not_le] at hr
  have h8 := Nat.pow_le_pow_right two_pos (hr : 3 ≤ _)
  omega

/-- **The rank of `E = 11a1 ⊗ χ₋₁₀₃` over `ℚ` is 2.** -/
theorem finrank_point_EQ : finrank ℤ EQ.toAffine.Point = 2 := by
  rw [← pointEquivW.toIntLinearEquiv.finrank_eq]
  exact le_antisymm finrank_point_modelW_le_two two_le_finrank_point_modelW

/-- The rank of the model is 2, whichever decidable equality the group law uses. -/
theorem finrank_point_modelW [inst : DecidableEq ℚ] :
    finrank ℤ modelW.toAffine.Point = 2 := by
  obtain rfl : inst = instDecidableEqRat := Subsingleton.elim _ _
  exact pointEquivW.toIntLinearEquiv.finrank_eq.trans finrank_point_EQ

open scoped Classical in
/-- **`#Sel₂(W/ℚ) = 4`**: `2^rank · #E[2] = 4 ≤ #Sel₂ ≤ 4`. -/
theorem card_selmerGroup₂_modelW_eq_four {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 4 := by
  refine le_antisymm (card_selmerGroup₂_modelW_le_four Loc) ?_
  have h := modelW.toAffine.pow_rank_le_card_selmerGroup₂ Loc
  rw [@card_ker_nsmul_two_modelW fun a b ↦ Classical.propDecidable (a = b), mul_one,
    @finrank_point_modelW fun a b ↦ Classical.propDecidable (a = b)] at h
  simpa using h

/-- **`Ш(W/ℚ)[2] = 0`**. -/
theorem sha_torsionBy_two_modelW : AddSubgroup.torsionBy modelW.sha 2 = ⊥ := by
  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [card_selmerGroup₂_modelW_eq_four, finrank_point_modelW, card_ker_nsmul_two_modelW]
  norm_num

end TauTrack.RankTwoTwist.P11m103.Descent
