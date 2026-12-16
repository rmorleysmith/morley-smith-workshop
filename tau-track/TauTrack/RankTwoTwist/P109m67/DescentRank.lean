/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P109m67.DescentPrimes
import TauTrack.RankTwoTwist.P109m67.Descent109
import TauTrack.RankTwoTwist.P109m67.Descent67
import TauTrack.RankTwoTwist.P109m67.Descent2

/-!
# The 2-descent for `E = 109a1 ⊗ χ₋₆₇`: `#Sel₂ ≤ 4` and `rank E(ℚ) = 2`

Let `Φ : M → (ℤ/2)²` be the parities of the valuations at the primes `w₁ = (−θ² − 3θ − 3)` and
`w₃ = (2θ² + 2θ − 7)` above 67 (`parityMap`). Let `m` be a 2-Selmer class with `Φ m = 0`. Its
valuation is even outside `{2, 67, 109}` by TauCeti's bound, at the primes above 109 by the norm
and the local condition at 109, and at the primes above 67 by `Φ m = 0` and the norm
(`DescentPrimes.two_dvd_of_sixtyseven_mem`). At 2, where `(2) = 𝔭₁² 𝔭₂` is not totally ramified,
the norm only gives `v_{𝔭₁} + v_{𝔭₂}` even; multiplying by the class of
`π = (θ − 1)(2θ² + 3θ + 6) = θ² + θ + 2`, of norm 4, corrects an odd `v_{𝔭₁}`
(`mem_selmerGroupA_empty_or_mul_piM`, the step of `Level109.ShaTwo109`). So `m` or `m π` lies in
the kernel of the norm on `A(∅, 2)`, which has order 4 (unit rank 1, class number 1:
`Level109.Cubic436`) and contains the class of `−1`, of norm `−1`; that kernel is `{1, η}`, `η` the
class of the unit `θ² − 5θ + 5` of norm 1 (`epsM`). Hence `m ∈ {1, η, π, πη}`; the local
condition at the place above 67 with `θ ≡ 44` excludes `η` (`Descent67`), and the local condition
at 2 excludes `π` and `πη` (`Descent2`, a congruence modulo 8 after `Level109.ShaTwo109`). So `Φ`
is injective on `Sel₂`, and

* `card_selmerGroup₂_modelW_le_four`: **`#Sel₂(W/ℚ) ≤ 4`**, for every auxiliary family `Loc`;
* `finrank_point_modelW_le_two`, `finrank_point_EQ`: with `W(ℚ)[2] = 0` and the two independent
  integral points of `P109m67.Curve` (on `W`, `WQ_eq_modelW`), **`rank E(ℚ) = 2`**;
* `card_selmerGroup₂_modelW_eq_four`: `#Sel₂ = 4`, so `Ш(E/ℚ)[2] = 0`
  (`sha_torsionBy_two_modelW`).

This is Cassels' and Cremona's 2-descent by the cubic algebra, assembled as in
`TwistFamily.ShaTwo19`, `Level109.ShaTwo109`, `S51.Rank389Exact` and `RankTwoTwist/P19m83`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD TauTrack.Level109
open TauTrack.RankTwoTwist.L109 (placeOneHundredNine)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P109m67.Descent

/-! ### 1. Classes given by a unit of the field factor; `η`, `π` and `πη` -/

/-- The class in `M` whose component is the given unit of the field factor. -/
noncomputable def classOf (c : (p : modelW.toAffine.f.Factors) → (AdjoinRoot (p : ℚ[X]))ˣ) :
    modelW.toAffine.M :=
  (AdjoinRoot.modPowEquivPiFactors modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f 2).symm
    fun p ↦ QuotientGroup.mk (c p)

theorem classOf_mul (c d : (p : modelW.toAffine.f.Factors) → (AdjoinRoot (p : ℚ[X]))ˣ) :
    classOf (fun p ↦ c p * d p) = classOf c * classOf d := by
  rw [classOf, classOf, classOf, ← map_mul]
  rfl

/-- A representative of `classOf c` and its component `c z²`. -/
theorem exists_rep_classOf (c : (p : modelW.toAffine.f.Factors) → (AdjoinRoot (p : ℚ[X]))ˣ) :
    ∃ u : modelW.toAffine.Aˣ, (QuotientGroup.mk u : modelW.toAffine.M) = classOf c ∧
      ∃ z : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]), z ≠ 0 ∧
        AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f default
          (u : modelW.toAffine.A) =
          (c default : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) * z ^ 2 := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (classOf c)
  refine ⟨u, hu, ?_⟩
  have h := congrArg (fun m ↦ AdjoinRoot.modPowEquivPiFactors modelW.toAffine.f_ne_zero
    modelW.toAffine.squarefree_f 2 m default) hu
  simp only [AdjoinRoot.modPowEquivPiFactors_mk, classOf, MulEquiv.apply_symm_apply] at h
  obtain ⟨z, hz⟩ := QuotientGroup.eq.mp h
  have hz' : (z : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) ^ 2 =
      ((Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f
        default).toRingHom.toMonoidHom u)⁻¹ * c default :
          (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))ˣ) := by
    rw [← hz]
    rfl
  refine ⟨((z⁻¹ : (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))ˣ) :
    AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])), Units.ne_zero _, ?_⟩
  have hu' : Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f default).toRingHom.toMonoidHom u = c default * (z⁻¹) ^ 2 := by
    have hz'' : z ^ 2 = (Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
        modelW.toAffine.squarefree_f default).toRingHom.toMonoidHom u)⁻¹ * c default :=
      Units.ext hz'
    rw [inv_pow, hz'', mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have h2 := congrArg (fun v : (AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))ˣ ↦
    (v : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X]))) hu'
  simpa using h2

/-- The norm class of `classOf c` is that of `N(c)`. -/
theorem normM_classOf_eq_one
    (c : (p : modelW.toAffine.f.Factors) → (AdjoinRoot (p : ℚ[X]))ˣ) (r : ℚ)
    (hc : Algebra.norm ℚ (c default : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) =
      r ^ 2) :
    modelW.toAffine.normM (classOf c) = 1 := by
  obtain ⟨u, hu, z, hz, h⟩ := exists_rep_classOf c
  rw [← hu, normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  refine ⟨r * Algebra.norm ℚ z, ?_⟩
  have hN : Algebra.norm ℚ (u : modelW.toAffine.A) =
      Algebra.norm ℚ (c default : AdjoinRoot ((default : modelW.toAffine.f.Factors) : ℚ[X])) *
        Algebra.norm ℚ z ^ 2 := by
    have h0 := AdjoinRoot.norm_eq_prod_norm_projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f (u : modelW.toAffine.A)
    rw [Fintype.prod_unique, h, map_mul, map_pow] at h0
    exact h0
  rw [hc] at hN
  rw [mul_pow]
  simpa using hN.symm

/-- `η = θ² − 5θ + 5` as a unit of `𝓞 K`, with inverse `21θ² + 29θ + 61`. -/
noncomputable def epsO (p : modelW.toAffine.f.Factors) : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ where
  val := thetaW p ^ 2 - 5 * thetaW p + 5
  inv := 21 * thetaW p ^ 2 + 29 * thetaW p + 61
  val_inv := by linear_combination (21 * thetaW p - 76) * Cubic436.generator_eq (minpoly_thetaW p)
  inv_val := by linear_combination (21 * thetaW p - 76) * Cubic436.generator_eq (minpoly_thetaW p)

/-- `η` as a unit of the factor ring. -/
noncomputable def epsR (p : modelW.toAffine.f.Factors) :
    (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
  Units.map (factorEquivW p).symm.toRingHom.toMonoidHom (epsO p)

/-- `η` as a unit of the field factor. -/
noncomputable def epsK (p : modelW.toAffine.f.Factors) : (AdjoinRoot (p : ℚ[X]))ˣ :=
  Units.map (algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p →*
      AdjoinRoot (p : ℚ[X])) (epsR p)

theorem coe_epsK (p : modelW.toAffine.f.Factors) :
    (epsK p : AdjoinRoot (p : ℚ[X])) = (thetaW p : AdjoinRoot (p : ℚ[X])) ^ 2 - 5 * (thetaW p : AdjoinRoot (p : ℚ[X])) + 5 := by
  rw [epsK, Units.coe_map, epsR, Units.coe_map]
  change algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X]))
    ((factorEquivW p).symm (thetaW p ^ 2 - 5 * thetaW p + 5)) = _
  rw [← algebraMap_factorEquivW, RingEquiv.apply_symm_apply]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- `N(η) = 1`. -/
theorem norm_epsK (p : modelW.toAffine.f.Factors) :
    Algebra.norm ℚ (epsK p : AdjoinRoot (p : ℚ[X])) = 1 := by
  have h := TauTrack.RankTwoTwist.L109.norm_int_quad (minpoly_thetaW p) (adjoin_thetaW p) 5 (-5) 1
  push_cast at h
  have hc : (epsK p : AdjoinRoot (p : ℚ[X])) =
      ((5 + -5 * thetaW p + 1 * thetaW p ^ 2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
        AdjoinRoot (p : ℚ[X])) := by
    rw [coe_epsK]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one]
    change _ = 5 + -5 * (thetaW p : AdjoinRoot (p : ℚ[X])) + 1 * (thetaW p : AdjoinRoot (p : ℚ[X])) ^ 2
    ring
  rw [hc, ← Algebra.coe_norm_int, h]
  norm_num

/-- The class `η ∈ M` of the unit `θ² − 5θ + 5`. -/
noncomputable def epsM : modelW.toAffine.M := classOf epsK

/-- The class `π ∈ M` of `θ² + θ + 2`. -/
noncomputable def piM : modelW.toAffine.M := classOf piK

/-- **`η` is unramified**: `θ² − 5θ + 5` is a unit. -/
theorem epsM_mem_selmerGroupA_empty : epsM ∈ modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [epsM, classOf, MulEquiv.apply_symm_apply, mem_selmerGroupFactor_unit_iff]
  intro w _
  rw [epsK, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

/-- **`N(η) = 1`.** -/
theorem normM_epsM : modelW.toAffine.normM epsM = 1 :=
  normM_classOf_eq_one epsK 1 (by rw [norm_epsK]; norm_num)

/-- **`N(π) = 4`, a square.** -/
theorem normM_piM : modelW.toAffine.normM piM = 1 :=
  normM_classOf_eq_one piK 2 (by rw [norm_piK]; norm_num)

/-- `π η = θ² + 3θ − 6` in the field factor. -/
theorem coe_piK_mul_epsK (p : modelW.toAffine.f.Factors) :
    ((piK p * epsK p : (AdjoinRoot (p : ℚ[X]))ˣ) : AdjoinRoot (p : ℚ[X])) =
      (thetaW p : AdjoinRoot (p : ℚ[X])) ^ 2 + 3 * (thetaW p : AdjoinRoot (p : ℚ[X])) - 6 := by
  have h := congrArg (fun x : 𝓞 (AdjoinRoot (p : ℚ[X])) ↦ (x : AdjoinRoot (p : ℚ[X])))
    (Cubic436.generator_eq (minpoly_thetaW p))
  simp only [map_add, map_sub, map_pow, map_ofNat, map_zero] at h
  rw [Units.val_mul, coe_piK, coe_epsK]
  linear_combination ((thetaW p : AdjoinRoot (p : ℚ[X])) - 4) * h

/-- **`η` is not in the 2-Selmer group**: it fails the local condition at 67, `θ ≡ 44`. -/
theorem epsM_notMem_selmerGroup₂ {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    epsM ∉ modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc := by
  intro hm
  obtain ⟨u, hu, z, hz, h⟩ := exists_rep_classOf epsK
  rw [epsM, ← hu] at hm
  have hloc := ((modelW.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1 placeSixtySeven
  rw [coe_epsK] at h
  exact false_of_localCondition_of_projFactor_eq_eta default hloc hz h

/-- **`π` is not in the 2-Selmer group**: it fails the local condition at 2. -/
theorem piM_notMem_selmerGroup₂ {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    piM ∉ modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc := by
  intro hm
  obtain ⟨u, hu, z, hz, h⟩ := exists_rep_classOf piK
  rw [piM, ← hu] at hm
  have hloc := ((modelW.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1
    TauTrack.Level109.placeTwo109
  rw [coe_piK] at h
  exact false_of_localCondition_two_of_projFactor_eq_pi hloc h

/-- **`π η` is not in the 2-Selmer group**: it fails the local condition at 2. -/
theorem piM_mul_epsM_notMem_selmerGroup₂ {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    piM * epsM ∉ modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc := by
  intro hm
  obtain ⟨u, hu, z, hz, h⟩ := exists_rep_classOf (fun p ↦ piK p * epsK p)
  rw [piM, epsM, ← classOf_mul, ← hu] at hm
  have hloc := ((modelW.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1
    TauTrack.Level109.placeTwo109
  rw [coe_piK_mul_epsK] at h
  exact false_of_localCondition_two_of_projFactor_eq_piEta hloc h

/-! ### 2. The parity map at two primes above 67 -/

/-- The reduction `ℤ → ℤ/2`, multiplicatively. -/
noncomputable def mod2 : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  (Int.castAddHom (ZMod 2)).toMultiplicative

/-- The valuations at `w₁` and `w₃` of the component of a unit, mod 2. -/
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

/-- `Φ : M → (ℤ/2)²`, the parities of the valuations at `w₁ = (θ² − 3θ + 1)` and
`w₃ = (−2θ² − 2θ − 7)`. -/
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

/-! ### 3. A Selmer class killed by `Φ` lies in `A(∅, 2) ∪ π A(∅, 2)` -/

open scoped Classical in
/-- **Away from 2**, a 2-Selmer class killed by `Φ` has even valuation. -/
theorem two_dvd_of_parityMap_of_two_notMem {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] {u : modelW.toAffine.Aˣ}
    (hm : (QuotientGroup.mk u : modelW.toAffine.M) ∈ modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc)
    (hΦ : parityMap (QuotientGroup.mk u : modelW.toAffine.M) = 1)
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default))
    (hw2 : (2 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) ∉ w.asIdeal) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero
      (Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f
        default).toRingHom.toMonoidHom u)) := by
  have hS := selmerGroup₂_modelW_le_selmerGroupA Loc hm
  have hm' := (modelW.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  have hloc := hm'.2.1 placeOneHundredNine
  have hpar := two_dvd_of_parityMap_eq_one hΦ
  rw [mem_selmerGroupA_iff] at hS
  have hSp := hS default
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp
  have hN := isSquare_norm_projFactor_modelW u hm'.1 default
  have hE := even_valuation_ev109_of_localCondition default hloc
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) placesW
  · have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal ∨
        (109 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal ∨
        (67 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw
    simp only [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    rcases h with h2 | h109 | h67
    · exact absurd h2 hw2
    · exact two_dvd_of_onehundrednine_mem_W default w h109 _ (by simpa using hN)
        (by simpa using hE)
    · exact two_dvd_of_sixtyseven_mem default w h67 _ (by simpa using hN) hpar.1 hpar.2
  · exact hSp w hw

open scoped Classical in
/-- **A 2-Selmer class `m` killed by `Φ` has `m ∈ A(∅, 2)` or `m π ∈ A(∅, 2)`.** -/
theorem mem_selmerGroupA_empty_or_mul_piM {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] {m : modelW.toAffine.M}
    (hm : m ∈ modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) (hΦ : parityMap m = 1) :
    m ∈ modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅ ∨
      m * piM ∈ modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  have hm' := (modelW.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  set uL := Units.map (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero modelW.toAffine.squarefree_f
    default).toRingHom.toMonoidHom u with huL
  have hN := isSquare_norm_projFactor_modelW u hm'.1 default
  have hsum := two_dvd_add_of_isSquare default uL (by simpa [uL] using hN)
  have hodd := two_dvd_of_parityMap_of_two_notMem Loc hm hΦ
  by_cases hpar : (2 : ℤ) ∣ Multiplicative.toAdd ((p₁ default).valuationOfNeZero uL)
  · left
    rw [mem_selmerGroupA_iff]
    intro p
    obtain rfl : p = default := Subsingleton.elim _ _
    rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
    intro w _
    by_cases hw2 : (2 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) ∈ w.asIdeal
    · rcases eq_p₁_or_p₂_of_two_mem default w hw2 with rfl | rfl
      · exact hpar
      · obtain ⟨k1, hk1⟩ := hpar
        obtain ⟨ks, hks⟩ := hsum
        exact ⟨ks - k1, by linarith⟩
    · exact hodd w hw2
  · right
    rw [mem_selmerGroupA_iff]
    intro p
    obtain rfl : p = default := Subsingleton.elim _ _
    rw [map_mul, Pi.mul_apply, AdjoinRoot.modPowEquivPiFactors_mk, piM, classOf, MulEquiv.apply_symm_apply,
      ← QuotientGroup.mk_mul, mem_selmerGroupFactor_unit_iff]
    intro w _
    rw [map_mul, toAdd_mul]
    by_cases hw2 : (2 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) ∈ w.asIdeal
    · rcases eq_p₁_or_p₂_of_two_mem default w hw2 with rfl | rfl
      · rw [valuation_piK_p₁]
        change (2 : ℤ) ∣ Multiplicative.toAdd ((p₁ default).valuationOfNeZero uL) + -1
        omega
      · rw [valuation_piK_p₂]
        change (2 : ℤ) ∣ Multiplicative.toAdd ((p₂ default).valuationOfNeZero uL) + -1
        omega
    · rw [valuation_piK_of_two_notMem default w hw2, add_zero]
      exact hodd w hw2

/-! ### 4. `#A(∅, 2) = 4` and `#Sel₂ ≤ 4` -/

/-- **`#A(∅, 2) = 4`**: the field factor has unit rank 1 and class number 1 (`Cubic436`). -/
theorem card_selmerGroupA_empty_modelW :
    Nat.card (modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  have hmin := minpoly_thetaW (default : modelW.toAffine.f.Factors)
  have hgen := adjoin_thetaW (default : modelW.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic436.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic436.classNumber_eq_one hmin hgen)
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


/-- **The norm kernel in `A(∅, 2)` is `{1, η}`.** -/
theorem eq_one_or_eq_epsM {m : modelW.toAffine.M}
    (hmA : m ∈ modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) (hmN : modelW.toAffine.normM m = 1)
    (hη1 : epsM ≠ 1) : m = 1 ∨ m = epsM := by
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
  by_cases hm1 : m = 1
  · exact Or.inl hm1
  right
  have heq := eq_of_ne_one_of_card_le_two hk
    (a := ⟨⟨m, hmA⟩, by rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply]; exact hmN⟩)
    (b := ⟨⟨epsM, epsM_mem_selmerGroupA_empty⟩,
      by rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply]; exact normM_epsM⟩)
    (fun h ↦ hm1 (congrArg (fun x : φ.ker ↦ ((x : modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) :
      modelW.toAffine.M)) h))
    (fun h ↦ hη1 (congrArg (fun x : φ.ker ↦ ((x : modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) :
      modelW.toAffine.M)) h))
  exact congrArg (fun x : φ.ker ↦
    ((x : modelW.toAffine.selmerGroupA (𝓞 ℚ) ∅) : modelW.toAffine.M)) heq

open scoped Classical in
/-- **`#Sel₂(W/ℚ) ≤ 4`**, for every auxiliary family `Loc`: `Φ` is injective on `Sel₂`. -/
theorem card_selmerGroup₂_modelW_le_four {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 4 := by
  have hη1 : epsM ≠ 1 := fun h ↦ epsM_notMem_selmerGroup₂ Loc (h ▸ Subgroup.one_mem _)
  -- `Φ` is injective on `Sel₂`
  have hinj : ∀ m ∈ modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc, parityMap m = 1 → m = 1 := by
    intro m hm hΦ
    have hmN := ((modelW.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
    have hsq : piM * piM = 1 := M.mul_self piM
    rcases mem_selmerGroupA_empty_or_mul_piM Loc hm hΦ with hmA | hmA
    · rcases eq_one_or_eq_epsM hmA hmN hη1 with h | h
      · exact h
      · exact absurd (h ▸ hm) (epsM_notMem_selmerGroup₂ Loc)
    · have hN : modelW.toAffine.normM (m * piM) = 1 := by
        rw [map_mul, hmN, normM_piM, one_mul]
      rcases eq_one_or_eq_epsM hmA hN hη1 with h | h
      · have hm_eq : m = piM := by
          calc m = m * 1 := (mul_one m).symm
            _ = m * (piM * piM) := by rw [hsq]
            _ = (m * piM) * piM := (mul_assoc m piM piM).symm
            _ = 1 * piM := by rw [h]
            _ = piM := one_mul piM
        exact absurd (hm_eq ▸ hm) (piM_notMem_selmerGroup₂ Loc)
      · have hm_eq : m = piM * epsM := by
          calc m = m * 1 := (mul_one m).symm
            _ = m * (piM * piM) := by rw [hsq]
            _ = (m * piM) * piM := (mul_assoc m piM piM).symm
            _ = epsM * piM := by rw [h]
            _ = piM * epsM := mul_comm epsM piM
        exact absurd (hm_eq ▸ hm) (piM_mul_epsM_notMem_selmerGroup₂ Loc)
  have hΦinj : Function.Injective
      (fun m : modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ↦ parityMap (m : modelW.toAffine.M)) := by
    intro a b hab
    have h := hinj ((a : modelW.toAffine.M) * (b : modelW.toAffine.M)⁻¹)
      (Subgroup.mul_mem _ a.2 (Subgroup.inv_mem _ b.2))
      (by simp only at hab; rw [map_mul, map_inv, hab, mul_inv_cancel])
    exact Subtype.ext (mul_inv_eq_one.mp h)
  refine (Nat.card_le_card_of_injective _ hΦinj).trans ?_
  simp [Nat.card_eq_fintype_card]

/-! ### 5. `W(ℚ)[2] = 0` and the rank -/

/-- The curve `WQ` of `P109m67.Curve`, base-changed from `ℤ`, is the model `W`. -/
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

/-- **The rank of `E = 109a1 ⊗ χ₋₆₇` over `ℚ` is 2.** -/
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

end TauTrack.RankTwoTwist.P109m67.Descent
