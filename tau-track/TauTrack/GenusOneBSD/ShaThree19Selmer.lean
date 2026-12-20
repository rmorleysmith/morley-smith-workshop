/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GenusOneBSD.ShaThree19Kummer
public import TauTrack.Szpiro.SelmerDual11
public import TauTrack.S56.Sha27ThreeStrictZero
public import TauCeti.NumberTheory.NumberField.SUnits.Rat.Structure
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import all Mathlib.Algebra.Group.TypeTags.Basic
import all Mathlib.CategoryTheory.Sites.Hypercover.ZeroFamily
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.Geometry.Manifold.StructureGroupoid
import all Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import all Mathlib.RingTheory.DedekindDomain.SelmerGroup
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Unramified
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import all TauCeti.NumberTheory.DedekindDomain.Kummer.SelmerGroup
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.NumberField.Global.Places.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison
import all TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
import all TauTrack.BSDLadder.Curve19a1
import all TauTrack.GenusOneBSD.Selmer19a3
import all TauTrack.GenusOneBSD.ShaThree19Kummer
import all TauTrack.GenusOneBSD.ShaThree19Local
import all TauTrack.GenusOneBSD.Velu19
import all TauTrack.Hub.ConductorTower
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import all TauTrack.S56.Sha27ThreeAdic
import all TauTrack.S56.Sha27ThreeKummerGroup
import all TauTrack.S56.Sha27ThreeRelaxed
import all TauTrack.S56.Sha27ThreeStrict
import all TauTrack.S56.Sha27ThreeStrictChar
import all TauTrack.S73.ThreeSquaresMod8
import all TauTrack.Szpiro.SelmerDual11
import all TauTrack.Szpiro.ShaThree11
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.FieldTheory.FunctionField.Different.Basic
import TauCeti.FieldTheory.FunctionField.Different.Complementary
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Different.Localization
import TauCeti.FieldTheory.FunctionField.Elliptic.NormalForm
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.NumberTheory.NumberField.Frobenius.FiberCount
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transfer
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Radical
import TauCeti.Topology.Circle.Degree
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
import all TauTrack.S56.Sha27ThreeMuEquiv
import all Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Global Selmer computations for `φ : 19a3 → 19a1` and `φ̂ : 19a1 → 19a3`

This module mirrors `Szpiro/SelmerDual11.lean`, `Szpiro/RelaxedDual11.lean`, and
`Szpiro/StrictSelmer11.lean` for Vélu's 3-isogeny `isogeny19 : 19a3 → 19a1` at
`S319 = {placeThree, placeNineteen}`:

1. **`Sel_φ̂(19a1) = 0`** (`selmerGroup_dual_isogeny19_eq_bot`): every class is unramified outside
   `{3, 19}`, hence corresponds to `3^i · 19^j` (`i, j < 3`); triviality of `H¹_φ̂(ℚ₁₉)` forces
   `3^i · 19^j` to be a cube in `ℚ₁₉`, whence `j = 0` by `v₁₉` and `i = 0` since `3^6 ≡ 7 ≢ 1` and
   `3^{12} ≡ 11 ≢ 1 (mod 19)`.
2. **`#Sel_φ̂^{3,19}(19a1) = 9`** (`natCard_relaxedSelmerDual`): the 9 classes `3^i · 19^j`
   (`i, j < 3`) are distinct (already in `ℚ₁₉`), unramified outside `{3, 19}`, and real cubes.
3. **`Sel_φ,{3,19}(19a3) = 0`** (`strictSelmer_eq_bot`): every strict class gives a continuous
   homomorphism `G_ℚ → E₃[φ] ≅ ℤ/3` unramified at every finite place, hence trivial by Minkowski
   (`S56.Sha27Three.eq_one_of_forall_inertia`).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.Isogeny TauCeti.ContCohomology
open TauTrack.BSDLadder TauTrack.Szpiro.Places TauTrack.Szpiro.LocalCondition
open TauTrack.Szpiro.Reduction Rat.HeightOneSpectrum
open scoped NumberField

namespace TauTrack.GenusOneBSD.ShaThree19

attribute [-instance] DivisionRing.toRatAlgebra

/-! ### 1. The Kummer group `ℚ({3, 19}, 3)` -/

/-- The places `{3, 19}` of `ℚ`. -/
noncomputable abbrev S319 : Set (HeightOneSpectrum (𝓞 ℚ)) := {placeThree, placeNineteen}

theorem S319_eq : S319 = {v | (primesEquiv v : ℕ) ∈ (({3, 19} : Finset ℕ) : Set ℕ)} := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl)
    · left; rw [Szpiro.SelmerDual.primesEquiv_place]
    · right; rw [Szpiro.SelmerDual.primesEquiv_place]
  · rintro (h | h)
    · left
      exact primesEquiv.injective (by rw [Szpiro.SelmerDual.primesEquiv_place]; exact Subtype.ext h)
    · right
      exact primesEquiv.injective (by rw [Szpiro.SelmerDual.primesEquiv_place]; exact Subtype.ext h)

theorem zpow_eq_pow_mul_pow_three {K : Type*} [Field K] {p : K} (hp : p ≠ 0) (z : ℤ) :
    p ^ z = p ^ (z % 3).toNat * (p ^ (z / 3)) ^ 3 := by
  have hnn : 0 ≤ z % 3 := Int.emod_nonneg _ (by norm_num)
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp]
  congr 1
  push_cast
  omega

theorem prod_three_nineteen (z : (({3, 19} : Finset ℕ) : Type) → ℤ) :
    ∏ p : (({3, 19} : Finset ℕ) : Type), ((p : ℕ) : ℚ) ^ z p =
      (3 : ℚ) ^ z ⟨3, by simp⟩ * (19 : ℚ) ^ z ⟨19, by simp⟩ := by
  rw [Fintype.prod_eq_mul ⟨3, by simp⟩ ⟨19, by simp⟩ (fun h ↦ by simp at h)]
  · rfl
  · rintro ⟨x, hx⟩ ⟨h1, h2⟩
    exfalso
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl

/-- **`ℚ({3, 19}, 3) ⊆ {[3^i 19^j]}`**: a representative of a class in `ℚ({3, 19}, 3)` is
`3^i 19^j` times a cube, with `i, j < 3`. -/
theorem exists_eq_mul_pow_of_mem_selmerGroup {a : ℚˣ}
    (ha : (QuotientGroup.mk a : ℚˣ ⧸ (powMonoidHom 3 : ℚˣ →* ℚˣ).range) ∈
      selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := S319) (n := 3)) :
    ∃ i : ℕ, i < 3 ∧ ∃ j : ℕ, j < 3 ∧ ∃ d : ℚˣ, (a : ℚ) = 3 ^ i * 19 ^ j * (d : ℚ) ^ 3 := by
  obtain ⟨c, hc⟩ := selmerGroup.exists_mul_pow_mem_unit ℚ S319 3
    (Szpiro.SelmerDual.closure_classGroupMk _) ha
  rw [S319_eq] at hc
  obtain ⟨ε, z, hz⟩ := (TauCeti.mem_sUnits_rat_iff_eq_sign_mul_prod
    (S := ({3, 19} : Finset ℕ)) (by norm_num)).1 hc
  rw [prod_three_nineteen] at hz
  let t3 : (({3, 19} : Finset ℕ) : Type) := ⟨3, by simp⟩
  let t19 : (({3, 19} : Finset ℕ) : Type) := ⟨19, by simp⟩
  have hε : ((ε : ℤ) : ℚ) = ((ε : ℤ) : ℚ) ^ 3 := by
    rcases Int.units_eq_one_or ε with h | h <;> norm_num [h]
  have hc0 : (c : ℚ) ≠ 0 := c.ne_zero
  refine ⟨(z t3 % 3).toNat, by omega, (z t19 % 3).toNat, by omega,
    Units.mk0 (((ε : ℤ) : ℚ) * 3 ^ (z t3 / 3) * 19 ^ (z t19 / 3) / c)
      (by simp [hc0, zpow_ne_zero, ε.ne_zero]), ?_⟩
  simp only [Units.val_mk0]
  have hz' : (a : ℚ) * (c : ℚ) ^ 3 = ((ε : ℤ) : ℚ) * (3 ^ z t3 * 19 ^ z t19) := by simpa using hz
  rw [div_pow, mul_pow, mul_pow, ← hε]
  field_simp
  rw [hz', zpow_eq_pow_mul_pow_three (by norm_num : (3 : ℚ) ≠ 0) (z t3),
    zpow_eq_pow_mul_pow_three (by norm_num : (19 : ℚ) ≠ 0) (z t19)]
  ring

/-! ### 2. `3` is not a cube in `ℚ₁₉` -/

theorem natCard_residueField_placeNineteen :
    Nat.card 𝓀[placeNineteen.adicCompletion ℚ] = 19 := by
  rw [placeNineteen.natCard_residueField_adicCompletion_eq_absNorm, absNorm_asIdeal,
    natGenerator_place]

theorem pow_eighteen_eq_one_residueField {r : 𝓀[placeNineteen.adicCompletion ℚ]} (hr : r ≠ 0) :
    r ^ 18 = 1 := by
  classical
  have h := natCard_residueField_placeNineteen
  have : Finite 𝓀[placeNineteen.adicCompletion ℚ] := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  let _ : Fintype 𝓀[placeNineteen.adicCompletion ℚ] := Fintype.ofFinite _
  have h' : Fintype.card 𝓀[placeNineteen.adicCompletion ℚ] = 19 := by
    rw [← Nat.card_eq_fintype_card, h]
  have := FiniteField.pow_card_sub_one_eq_one r hr
  rwa [h'] at this

theorem three_ne_zero_placeNineteen : (3 : placeNineteen.adicCompletion ℚ) ≠ 0 := fun h ↦ by
  have := valued_three_placeNineteen
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem nineteen_ne_zero_placeNineteen : (19 : placeNineteen.adicCompletion ℚ) ≠ 0 := fun h ↦ by
  have := valued_nineteen_placeNineteen
  rw [h, map_zero] at this
  exact WithZero.zero_ne_coe this

/-- **`3^i` is a cube in `ℚ₁₉` only if `3 ∣ i`**: a cube root is a unit, its residue `r`
satisfies `r¹⁸ = 1` in `𝔽₁₉`, so `3^{6i} ≡ 1 (mod 19)`, while `3⁶ ≡ 7 ≢ 1` and
`3¹² ≡ 11 ≢ 1 (mod 19)`. -/
theorem three_dvd_of_pow_three_eq_three_pow {i : ℕ} {z : placeNineteen.adicCompletion ℚ}
    (hz : z ^ 3 = 3 ^ i) : 3 ∣ i := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact pow_ne_zero i three_ne_zero_placeNineteen (by rw [← hz]; ring)
  have hv : Valued.v z ^ 3 = 1 := by
    rw [← map_pow, hz, map_pow, valued_three_placeNineteen, one_pow]
  have hv0 : Valued.v z ≠ 0 := (map_ne_zero _).2 hz0
  have hlog := congrArg WithZero.log hv
  rw [WithZero.log_pow, WithZero.log_one] at hlog
  have hl : WithZero.log (Valued.v z) = 0 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hlog
    omega
  have hv1 : Valued.v z = 1 := by rw [← WithZero.exp_log hv0, hl, WithZero.exp_zero]
  have hzO : z ∈ 𝒪[placeNineteen.adicCompletion ℚ] := by
    rw [placeNineteen.integer_eq_adicCompletionIntegers (K := ℚ), ValuationSubring.mem_toSubring,
      HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hv1.le
  let z' : 𝒪[placeNineteen.adicCompletion ℚ] := ⟨z, hzO⟩
  have h3O : ((3 : 𝒪[placeNineteen.adicCompletion ℚ]) : placeNineteen.adicCompletion ℚ) = 3 :=
    map_ofNat (SubringClass.subtype 𝒪[placeNineteen.adicCompletion ℚ]) 3
  have hz' : z' ^ 3 = 3 ^ i := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, h3O]
    simpa using hz
  let r := IsLocalRing.residue 𝒪[placeNineteen.adicCompletion ℚ] z'
  have hr : r ^ 3 = 3 ^ i := by
    show IsLocalRing.residue _ z' ^ 3 = 3 ^ i
    rw [← map_pow, hz', map_pow, map_ofNat]
  have h3 : (3 : 𝓀[placeNineteen.adicCompletion ℚ]) ≠ 0 := by
    rw [show (3 : 𝓀[placeNineteen.adicCompletion ℚ]) =
        ((3 : ℕ) : 𝓀[placeNineteen.adicCompletion ℚ]) by norm_cast,
      Ne, placeNineteen.natCast_residueField_adicCompletion_eq_zero_iff (K := ℚ),
      nineteen_mem_placeNineteen_iff]
    norm_num
  have hr0 : r ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by norm_num)] at hr
    exact pow_ne_zero i h3 hr.symm
  have h18 := pow_eighteen_eq_one_residueField hr0
  rw [show 18 = 3 * 6 from rfl, pow_mul, hr, ← pow_mul] at h18
  have h3_18 : (3 : 𝓀[placeNineteen.adicCompletion ℚ]) ^ 18 = 1 :=
    pow_eighteen_eq_one_residueField h3
  obtain ⟨m, hm⟩ : ∃ m, m = i % 3 := ⟨_, rfl⟩
  have hm3 : m < 3 := by omega
  have h18' : (3 : 𝓀[placeNineteen.adicCompletion ℚ]) ^ (m * 6) = 1 := by
    calc (3 : 𝓀[placeNineteen.adicCompletion ℚ]) ^ (m * 6)
        = 3 ^ (m * 6) * ((3 : 𝓀[placeNineteen.adicCompletion ℚ]) ^ 18) ^ (i / 3) := by
          rw [h3_18, one_pow, mul_one]
      _ = 3 ^ (i * 6) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ = 1 := h18
  have h19 : ((3 ^ (m * 6) - 1 : ℕ) : 𝓀[placeNineteen.adicCompletion ℚ]) = 0 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat, h18', sub_self]
  rw [placeNineteen.natCast_residueField_adicCompletion_eq_zero_iff (K := ℚ),
    nineteen_mem_placeNineteen_iff] at h19
  interval_cases m
  · omega
  all_goals norm_num at h19

/-- **`3^i 19^j` is a cube in `ℚ₁₉` only if `3 ∣ i` and `3 ∣ j`.** -/
theorem three_dvd_of_pow_three_eq {i j : ℕ} {y : placeNineteen.adicCompletion ℚ}
    (hy : y ^ 3 = 3 ^ i * 19 ^ j) : 3 ∣ i ∧ 3 ∣ j := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : (3 : placeNineteen.adicCompletion ℚ) ^ i * 19 ^ j ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ three_ne_zero_placeNineteen)
        (pow_ne_zero _ nineteen_ne_zero_placeNineteen)
    exact this (by rw [← hy]; ring)
  have hv : Valued.v y ^ 3 = WithZero.exp (-1 : ℤ) ^ j := by
    rw [← map_pow, hy, map_mul, map_pow, map_pow, valued_three_placeNineteen,
      valued_nineteen_placeNineteen, one_pow, one_mul]
  have hlog := congrArg WithZero.log hv
  rw [WithZero.log_pow, WithZero.log_pow, WithZero.log_exp] at hlog
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hlog
  have hj : 3 ∣ j := by omega
  obtain ⟨k, rfl⟩ := hj
  refine ⟨three_dvd_of_pow_three_eq_three_pow (z := y / 19 ^ k) ?_, dvd_mul_right 3 k⟩
  rw [div_pow, hy, ← pow_mul, mul_comm k 3, mul_div_assoc,
    div_self (pow_ne_zero _ nineteen_ne_zero_placeNineteen), mul_one]

/-- **`3^i 19^j` with `0 ≤ i, j < 3` is a cube in `ℚ₁₉` only for `i = j = 0`.** -/
theorem eq_zero_of_pow_three_eq {i j : ℕ} (hi : i < 3) (hj : j < 3)
    {y : placeNineteen.adicCompletion ℚ} (hy : y ^ 3 = 3 ^ i * 19 ^ j) : i = 0 ∧ j = 0 := by
  have := three_dvd_of_pow_three_eq hy
  omega

/-- **`3^i 19^j` is a cube in `ℚ` only if `3 ∣ i` and `3 ∣ j`** (already in `ℚ₁₉`). -/
theorem three_dvd_of_rat_pow_three_eq {i j : ℕ} {b : ℚ} (hb : b ^ 3 = 3 ^ i * 19 ^ j) :
    3 ∣ i ∧ 3 ∣ j := by
  refine three_dvd_of_pow_three_eq (y := algebraMap ℚ (placeNineteen.adicCompletion ℚ) b) ?_
  rw [← map_pow, hb, map_mul, map_pow, map_pow, map_ofNat, map_ofNat]

/-! ### 3. `Sel_φ̂(19a1) = 0` -/

/-- `3` as a unit of `ℚ`. -/
noncomputable def threeUnit : ℚˣ := Units.mk0 3 (by norm_num)

/-- `19` as a unit of `ℚ`. -/
noncomputable def nineteenUnit : ℚˣ := Units.mk0 19 (by norm_num)

@[simp] theorem coe_threeUnit : (threeUnit : ℚ) = 3 := rfl

@[simp] theorem coe_nineteenUnit : (nineteenUnit : ℚ) = 19 := rfl

section DualSelmer

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **The local conditions outside `{3, 19}`** for a class of `H¹(ℚ, E₁[φ̂])`. -/
def LocalOutside (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S319 →
    isogeny19.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
      (isogeny19.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition

theorem localOutside_of_mem_selmerGroup
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff}
    (hc : c ∈ isogeny19.dual.selmerGroup τ) : LocalOutside τ c := fun v _ ↦
  (isogeny19.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc (.inl v)

/-- **A class with the local conditions outside `{3, 19}` is unramified there.** -/
theorem kerRes_mem_unramifiedKerCohomology_of_notMem
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff}
    (hc : LocalOutside τ c) {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ S319) :
    isogeny19.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
      (isogeny19.dual.baseChange (v.adicCompletion ℚ)).unramifiedKerCohomology := by
  have hloc := hc v hv
  simp only [S319, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  let _ := isIntegral_adicCompletion Level19.curve19a1 v
  have := isElliptic_integralModel_E19Q hv.2
  exact (isogeny19.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition_le_unramifiedKerCohomology
    (degree_baseChange_dual_isogeny19_ne_zero_residueField hv.1) hloc

/-- **`ε_*` sends such a class to a Kummer class unramified outside `{3, 19}`.** -/
theorem h1WeilDual19_mem_unramifiedOutsideKummerCohomology
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff}
    (hc : LocalOutside τ c) :
    h1WeilDual19 c ∈ unramifiedOutsideKummerCohomology (R := 𝓞 ℚ) (fun v ↦ τ (.inl v))
      S319 isogeny19.degree := by
  rw [mem_unramifiedOutsideKummerCohomology_iff]
  intro v hv
  have hur := kerRes_mem_unramifiedKerCohomology_of_notMem τ hc hv
  rw [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1] at hur
  rw [h1WeilDual19, S56.Sha27Three.h1WeilDualAt_apply]
  exact S56.Sha27Three.explicitMap1_explicitCoeff1_mem_unramifiedH1 (v.adicCompletion ℚ)
    (absoluteGaloisGroupMap (τ (.inl v))) (isogeny19.dual.kerCoeffBaseChange (τ (.inl v)))
    (isogeny19.dual.kerCoeffBaseChange_smul (τ (.inl v)))
    (kerCoeffBaseChange_dual_isogeny19_bijective (L := v.adicCompletion ℚ) (τ (.inl v)))
    (kummerCoeffBaseChange isogeny19.degree (τ (.inl v)))
    (kummerCoeffBaseChange_smul isogeny19.degree (τ (.inl v))) weilDual19 hur

theorem three_notMem_of_notMem_S319 {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ S319) :
    ((3 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := by
  simp only [S319, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  exact natCast_notMem_of_ne_place primeThree hv.1

/-- **Each such class comes from `ℚ({3, 19}, 3)`.** -/
theorem exists_kummer_of_localOutside
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff}
    (hc : LocalOutside τ c) :
    ∃ a : ℚˣ, (QuotientGroup.mk a : ℚˣ ⧸ (powMonoidHom isogeny19.degree : ℚˣ →* ℚˣ).range) ∈
        selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := S319) (n := isogeny19.degree) ∧
      (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19 a).toAdd = h1WeilDual19 c := by
  refine (mem_unramifiedOutsideKummerCohomology_iff_exists isUnit_degree_isogeny19 ?_).1
    (h1WeilDual19_mem_unramifiedOutsideKummerCohomology τ hc)
  intro v hv
  rw [degree_isogeny19]
  exact three_notMem_of_notMem_S319 hv

/-- **`ε_* c = κ(3^i 19^j)` with `i, j < 3`** for a class with the local conditions outside
`{3, 19}`. -/
theorem exists_h1WeilDual19_eq_kummerMap_of_localOutside
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff}
    (hc : LocalOutside τ c) :
    ∃ k : Fin 3 × Fin 3, h1WeilDual19 c = (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19
      (threeUnit ^ (k.1 : ℕ) * nineteenUnit ^ (k.2 : ℕ))).toAdd := by
  obtain ⟨a, ha, hac⟩ := exists_kummer_of_localOutside τ hc
  rw [degree_isogeny19] at ha
  obtain ⟨i, hi, j, hj, d, hd⟩ := exists_eq_mul_pow_of_mem_selmerGroup ha
  refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_⟩
  rw [← hac]
  have ha' : a = threeUnit ^ i * nineteenUnit ^ j * d ^ isogeny19.degree := by
    rw [degree_isogeny19]; ext; simpa using hd
  have hd3 : kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19 (d ^ isogeny19.degree) = 1 :=
    (kummerMap_eq_one_iff _ _).2 ⟨d, rfl⟩
  rw [ha', map_mul, hd3, mul_one]

/-- **`Sel_φ̂(19a1) = 0`** for `φ̂ : 19a1 → 19a3`. -/
theorem selmerGroup_dual_isogeny19_eq_bot : isogeny19.dual.selmerGroup τ = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro c hc
  rw [AddSubgroup.mem_bot]
  obtain ⟨a, ha, hac⟩ := exists_kummer_of_localOutside τ (localOutside_of_mem_selmerGroup τ hc)
  rw [degree_isogeny19] at ha
  obtain ⟨i, hi, j, hj, d, hd⟩ := exists_eq_mul_pow_of_mem_selmerGroup ha
  have hloc :
      isogeny19.dual.kerRes (L := placeNineteen.adicCompletion ℚ) (τ (.inl placeNineteen)) c ∈
        (isogeny19.dual.baseChange (placeNineteen.adicCompletion ℚ)).localKummerCondition :=
    (isogeny19.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc
      (.inl placeNineteen)
  rw [localKummerCondition_dual_isogeny19_placeNineteen_eq_bot, AddSubgroup.mem_bot] at hloc
  have hres := h1LocalWeilDual19_kerRes_eq_kummerMap (L := placeNineteen.adicCompletion ℚ)
    (τ (.inl placeNineteen)) c a hac
  rw [hloc, map_zero] at hres
  obtain ⟨b, hb⟩ := (kummerMap_eq_one_iff _ _).1 (toAdd_eq_zero.1 hres.symm)
  rw [degree_isogeny19] at hb
  have hb' : ((b : placeNineteen.adicCompletion ℚ) /
      algebraMap ℚ (placeNineteen.adicCompletion ℚ) d) ^ 3 = 3 ^ i * 19 ^ j := by
    have h1 : (b : placeNineteen.adicCompletion ℚ) ^ 3 =
        algebraMap ℚ (placeNineteen.adicCompletion ℚ) a := by
      have := congrArg Units.val hb
      simpa using this
    have hd0 : algebraMap ℚ (placeNineteen.adicCompletion ℚ) d ≠ 0 := by simp
    rw [div_pow, h1, hd, map_mul, map_mul, map_pow, map_pow, map_pow, map_ofNat, map_ofNat]
    field_simp
  obtain ⟨rfl, rfl⟩ := eq_zero_of_pow_three_eq hi hj hb'
  have hka : kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19 a = 1 := by
    rw [kummerMap_eq_one_iff]
    refine ⟨d, ?_⟩
    rw [degree_isogeny19]
    ext
    simpa using hd.symm
  rw [hka, toAdd_one] at hac
  exact h1WeilDual19.injective (by rw [← hac, map_zero])

end DualSelmer

/-! ### 4. The relaxed dual Selmer group `#Sel_φ̂^{3,19}(19a1) = 9` -/

/-- **`[3^i 19^j] ∈ ℚ({3, 19}, 3)`**: `3^i 19^j` is a `{3, 19}`-unit. -/
theorem mk_mem_selmerGroup (i j : ℕ) :
    (QuotientGroup.mk (threeUnit ^ i * nineteenUnit ^ j) :
        ℚˣ ⧸ (powMonoidHom 3 : ℚˣ →* ℚˣ).range) ∈
      selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := S319) (n := 3) := by
  have hu : threeUnit ^ i * nineteenUnit ^ j ∈ Set.unit S319 ℚ := by
    rw [S319_eq]
    refine (TauCeti.mem_sUnits_rat_iff_eq_sign_mul_prod (S := ({3, 19} : Finset ℕ))
      (by norm_num)).2 ⟨1, fun p ↦ if (p : ℕ) = 3 then (i : ℤ) else j, ?_⟩
    rw [prod_three_nineteen]
    simp
  exact (selmerGroup.fromSUnit ℚ S319 3 ⟨_, hu⟩).property

/-- **`ε⁻¹ : μ₃ → E₁(ℚˢ)[φ̂]`**, `G_ℚ`-equivariant. -/
noncomputable def weilDualInv19 :
    KummerCoeff ℚ isogeny19.degree →+[AbsoluteGaloisGroup ℚ]
      (Hom.ofIsogeny isogeny19.dual).KerCoeff :=
  { (AddEquiv.ofBijective weilDual19.toAddMonoidHom weilDual19_bijective).symm.toAddMonoidHom with
    map_smul' := AddEquiv.symm_map_smul_of_map_smul _ fun σ Q ↦ weilDual19.map_smul σ Q }

theorem h1WeilDual19_symm_apply
    (y : H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ isogeny19.degree)) :
    h1WeilDual19.symm y = explicitCoeff1 _ _ weilDualInv19 continuous_of_discreteTopology y :=
  by rfl

/-- **`x_{ij} = ε_*⁻¹ κ(3^i 19^j)`.** -/
noncomputable def classOf (k : Fin 3 × Fin 3) :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff :=
  h1WeilDual19.symm (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19
    (threeUnit ^ (k.1 : ℕ) * nineteenUnit ^ (k.2 : ℕ))).toAdd

/-- **The 9 classes are distinct**: `3^{i+3−i'} 19^{j+3−j'}` is not a cube unless
`i = i'` and `j = j'`. -/
theorem classOf_injective : Function.Injective classOf := by
  rintro ⟨a, c⟩ ⟨a', c'⟩ h
  have h1 : kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19
      (threeUnit ^ (a : ℕ) * nineteenUnit ^ (c : ℕ)) =
      kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19
      (threeUnit ^ (a' : ℕ) * nineteenUnit ^ (c' : ℕ)) :=
    h1WeilDual19.symm.injective h
  have h2 : kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19
      ((threeUnit ^ (a : ℕ) * nineteenUnit ^ (c : ℕ)) *
        (threeUnit ^ (a' : ℕ) * nineteenUnit ^ (c' : ℕ))⁻¹) = 1 := by
    rw [map_mul, map_inv, h1, mul_inv_cancel]
  obtain ⟨b, hb⟩ := (kummerMap_eq_one_iff _ _).1 h2
  rw [degree_isogeny19] at hb
  have hq : (b : ℚ) ^ 3 * (3 ^ (a' : ℕ) * 19 ^ (c' : ℕ)) = 3 ^ (a : ℕ) * 19 ^ (c : ℕ) := by
    have := congrArg Units.val hb
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, coe_threeUnit,
      coe_nineteenUnit] at this
    rw [this]
    field_simp
  have e1 : (3 : ℚ) ^ ((a : ℕ) + 3 - a') * 3 ^ (a' : ℕ) = 3 ^ (a : ℕ) * 3 ^ 3 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e2 : (19 : ℚ) ^ ((c : ℕ) + 3 - c') * 19 ^ (c' : ℕ) = 19 ^ (c : ℕ) * 19 ^ 3 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hq' : ((b : ℚ) * 57) ^ 3 = 3 ^ ((a : ℕ) + 3 - a') * 19 ^ ((c : ℕ) + 3 - c') := by
    have hne : (3 : ℚ) ^ (a' : ℕ) * 19 ^ (c' : ℕ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    calc ((b : ℚ) * 57) ^ 3 * (3 ^ (a' : ℕ) * 19 ^ (c' : ℕ))
        = (b : ℚ) ^ 3 * (3 ^ (a' : ℕ) * 19 ^ (c' : ℕ)) * (3 ^ 3 * 19 ^ 3) := by ring
      _ = 3 ^ (a : ℕ) * 3 ^ 3 * (19 ^ (c : ℕ) * 19 ^ 3) := by rw [hq]; ring
      _ = 3 ^ ((a : ℕ) + 3 - a') * 19 ^ ((c : ℕ) + 3 - c') *
            (3 ^ (a' : ℕ) * 19 ^ (c' : ℕ)) := by rw [← e1, ← e2]; ring
  have hd := three_dvd_of_rat_pow_three_eq hq'
  have ha := a.isLt
  have ha' := a'.isLt
  have hc := c.isLt
  have hc' := c'.isLt
  have haa : (a : ℕ) = a' := by omega
  have hcc : (c : ℕ) = c' := by omega
  rw [Fin.ext haa, Fin.ext hcc]

section Relaxed

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`Sel_φ̂^{3,19}`**: the `φ̂`-Selmer group of 19a1 relaxed at the places 3 and 19. -/
noncomputable abbrev relaxedSelmerDual :
    AddSubgroup (H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff) :=
  ((isogeny19.dual.selmerStructure τ).relaxedAt (Sum.inl '' S319)).selmerGroup

theorem localOutside_of_mem_relaxedSelmerDual
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff}
    (hc : c ∈ relaxedSelmerDual τ) : LocalOutside τ c := by
  intro v hv
  rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff] at hc
  have h := hc (.inl v) (by
    rintro ⟨w, hw, hwv⟩
    exact hv (Sum.inl_injective hwv ▸ hw))
  rwa [Isogeny.selmerStructure_localization, Isogeny.selmerStructure_localCondition] at h

theorem exists_classOf_eq_of_mem_relaxedSelmerDual
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19.dual).KerCoeff}
    (hc : c ∈ relaxedSelmerDual τ) : ∃ k, classOf k = c := by
  obtain ⟨k, hk⟩ := exists_h1WeilDual19_eq_kummerMap_of_localOutside τ
    (localOutside_of_mem_relaxedSelmerDual τ hc)
  exact ⟨k, by rw [classOf, ← hk, AddEquiv.symm_apply_apply]⟩

theorem subset_range_classOf :
    ((relaxedSelmerDual τ : AddSubgroup _) : Set (H1 (AbsoluteGaloisGroup ℚ)
      (Hom.ofIsogeny isogeny19.dual).KerCoeff)) ⊆ Set.range classOf := fun _ hc ↦
  exists_classOf_eq_of_mem_relaxedSelmerDual τ hc

instance finite_relaxedSelmerDual : Finite (relaxedSelmerDual τ) :=
  ((Set.finite_range classOf).subset (subset_range_classOf τ)).to_subtype

/-- **`#Sel_φ̂^{3,19} ≤ 9`.** -/
theorem natCard_relaxedSelmerDual_le : Nat.card (relaxedSelmerDual τ) ≤ 9 :=
  calc Nat.card (relaxedSelmerDual τ)
      = Nat.card ((relaxedSelmerDual τ : AddSubgroup _) : Set _) := rfl
    _ ≤ Nat.card (Set.range classOf) := Nat.card_mono (Set.finite_range _) (subset_range_classOf τ)
    _ ≤ Nat.card (Fin 3 × Fin 3) := Finite.card_range_le _
    _ = 9 := by simp

theorem kummerMap_mem_unramifiedOutside (i j : ℕ) :
    (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19
        (threeUnit ^ i * nineteenUnit ^ j)).toAdd ∈
      unramifiedOutsideKummerCohomology (R := 𝓞 ℚ) (fun v ↦ τ (.inl v)) S319
        isogeny19.degree := by
  rw [kummerMap_mem_unramifiedOutsideKummerCohomology_iff]
  · rw [degree_isogeny19]
    exact mk_mem_selmerGroup i j
  · intro v hv
    rw [degree_isogeny19]
    exact three_notMem_of_notMem_S319 hv

theorem kerRes_explicitCoeff1_mem_unramified (i j : ℕ) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ S319) :
    isogeny19.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v))
      (explicitCoeff1 _ _ weilDualInv19 continuous_of_discreteTopology
        (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19
          (threeUnit ^ i * nineteenUnit ^ j)).toAdd) ∈
      (isogeny19.dual.baseChange (v.adicCompletion ℚ)).unramifiedKerCohomology := by
  have hur := (mem_unramifiedOutsideKummerCohomology_iff.1
    (kummerMap_mem_unramifiedOutside τ i j)) v hv
  exact S56.Sha27Three.kerRes_explicitCoeff1_mem_unramifiedKerCohomology isogeny19.dual
    (v.adicCompletion ℚ) (τ (.inl v)) isUnit_degree_isogeny19 isUnit_degree_isogeny19_L
    weilDualInv19 hur

theorem kerRes_explicitCoeff1_mem_localKummerCondition (i j : ℕ) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ S319) :
    isogeny19.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v))
      (explicitCoeff1 _ _ weilDualInv19 continuous_of_discreteTopology
        (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19
          (threeUnit ^ i * nineteenUnit ^ j)).toAdd) ∈
      (isogeny19.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
  have hv' := hv
  simp only [S319, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv'
  let _ := isIntegral_adicCompletion Level19.curve19a1 v
  have := isElliptic_integralModel_E19Q hv'.2
  let _ := isIntegral_adicCompletion curve19a3 v
  have := isElliptic_integralModel_E19a3 hv'.2
  rw [(isogeny19.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition_eq_unramifiedKerCohomology
    (degree_baseChange_dual_isogeny19_ne_zero_residueField hv'.1)]
  exact kerRes_explicitCoeff1_mem_unramified τ i j hv

/-- `(ε⁻¹)_* κ(a)` restricts to `0` at a field `L ⊇ ℚ` in which `a` is a cube. -/
theorem kerRes_explicitCoeff1_eq_zero_of_pow (L : Type*) [Field L] [Algebra ℚ L]
    (τL : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) (a : ℚˣ) {b : L}
    (hb : b ^ 3 = algebraMap ℚ L a) :
    isogeny19.dual.kerRes τL
      (explicitCoeff1 _ _ weilDualInv19 continuous_of_discreteTopology
        (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19 a).toAdd) = 0 := by
  have hres := S56.Sha27Three.explicitMap1_explicitCoeff1_conj (absoluteGaloisGroupMap τL)
    (kummerCoeffBaseChange isogeny19.degree τL) (kummerCoeffBaseChange_smul isogeny19.degree τL)
    (S56.Sha27Three.kummerCoeffBaseChange_bijective τL isUnit_degree_isogeny19
      isUnit_degree_isogeny19_L)
    (isogeny19.dual.kerCoeffBaseChange τL) (isogeny19.dual.kerCoeffBaseChange_smul τL)
    weilDualInv19 (kummerMap ℚ isogeny19.degree isUnit_degree_isogeny19 a).toAdd
  rw [explicitMap1_kummerMap] at hres
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num), eq_comm, map_eq_zero] at hb
    exact a.ne_zero hb
  have hpow : kummerMap L isogeny19.degree isUnit_degree_isogeny19_L
      (Units.map (algebraMap ℚ L : ℚ →* L) a) = 1 := by
    rw [kummerMap_eq_one_iff]
    refine ⟨Units.mk0 b hb0, ?_⟩
    rw [degree_isogeny19]
    ext
    simp [hb]
  rw [hpow, toAdd_one, map_zero] at hres
  rw [kerRes_eq_explicitMap1]
  exact hres

/-- A positive rational number is a cube in the real completion of `ℚ`. -/
theorem exists_pow_three_eq_completion (w : NumberField.InfinitePlace ℚ) {a : ℚ} (ha : 0 < a) :
    ∃ b : w.Completion, b ^ 3 = algebraMap ℚ w.Completion a := by
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
    (NumberField.IsTotallyReal.isReal w)
  have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.le
  refine ⟨e.symm ((a : ℝ) ^ ((1 : ℝ) / 3)), ?_⟩
  rw [← map_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha']
  norm_num

/-- **`x_{ij}` lies in `Sel_φ̂^{3,19}`.** -/
theorem classOf_mem_relaxedSelmerDual (k : Fin 3 × Fin 3) : classOf k ∈ relaxedSelmerDual τ := by
  rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff]
  intro i hi
  rw [Isogeny.selmerStructure_localization, Isogeny.selmerStructure_localCondition, classOf,
    h1WeilDual19_symm_apply]
  rcases i with v | w
  · have hv : v ∉ S319 := fun h ↦ hi ⟨v, h, rfl⟩
    exact kerRes_explicitCoeff1_mem_localKummerCondition τ k.1 k.2 hv
  · have hpos : (0 : ℚ) < ((threeUnit ^ (k.1 : ℕ) * nineteenUnit ^ (k.2 : ℕ) : ℚˣ) : ℚ) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_threeUnit, coe_nineteenUnit]
      positivity
    obtain ⟨b, hb⟩ := exists_pow_three_eq_completion w hpos
    rw [kerRes_explicitCoeff1_eq_zero_of_pow w.Completion (τ (.inr w)) _ hb]
    exact zero_mem _

/-- **`#Sel_φ̂^{3,19} = 9`.** -/
theorem natCard_relaxedSelmerDual : Nat.card (relaxedSelmerDual τ) = 9 := by
  refine le_antisymm (natCard_relaxedSelmerDual_le τ) ?_
  let g : Fin 3 × Fin 3 → relaxedSelmerDual τ := fun k ↦
    ⟨classOf k, classOf_mem_relaxedSelmerDual τ k⟩
  have hg : Function.Injective g := fun k k' h ↦ classOf_injective (congrArg Subtype.val h)
  calc 9 = Nat.card (Fin 3 × Fin 3) := by simp
    _ ≤ Nat.card (relaxedSelmerDual τ) := Nat.card_le_card_of_injective g hg

end Relaxed

/-! ### 5. The strict `φ`-Selmer group `Sel_φ,{3,19}(19a3) = 0` -/

/-- **The base change `E₃(ℚˢ)[φ] → E₃(Lˢ)[φ]` is bijective** for every field `L ⊇ ℚ`. -/
theorem kerCoeffBaseChange_isogeny19_bijective (L : Type*) [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) :
    Function.Bijective (isogeny19.kerCoeffBaseChange τ) := by
  have := charZero_of_algebraRat L
  have hinj : Function.Injective (isogeny19.kerCoeffBaseChange τ) := fun x y h ↦ by
    apply Subtype.ext
    have := congrArg Subtype.val h
    rw [coe_kerCoeffBaseChange, coe_kerCoeffBaseChange] at this
    exact S56.Sha27Three.pointCoeffBaseChange_injective _ τ this
  have hdL : (isogeny19.baseChange L).degree = 3 := degree_baseChange_isogeny19 L
  have h2 := ((isogeny19.baseChange L).isSeparable_dual_and_self_iff.2
    (by rw [hdL]; norm_num)).2
  have : Finite (Hom.ofIsogeny (isogeny19.baseChange L)).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [Isogeny.natCard_kerCoeff_eq_degree, hdL]; norm_num)
  refine hinj.bijective_of_nat_card_le ?_
  rw [natCard_kerCoeff_isogeny19, Isogeny.natCard_kerCoeff_eq_degree, hdL]

/-- **`G_L` acts trivially on `E₃(Lˢ)[φ]`**: its points are base changes of rational ones. -/
theorem smul_kerCoeff_baseChange_isogeny19 (L : Type*) [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) (g : AbsoluteGaloisGroup L)
    (P : (Hom.ofIsogeny (isogeny19.baseChange L)).KerCoeff) : g • P = P := by
  obtain ⟨Q, rfl⟩ := (kerCoeffBaseChange_isogeny19_bijective L τ).2 P
  rw [← isogeny19.kerCoeffBaseChange_smul τ, smul_kerCoeff_isogeny19]

section Strict

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`Sel_φ,{3,19}`**: the `φ`-Selmer group of 19a3 strict at the places 3 and 19. -/
noncomputable abbrev strictSelmer :
    AddSubgroup (H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19).KerCoeff) :=
  ((isogeny19.selmerStructure τ).strictAt (Sum.inl '' S319)).selmerGroup

variable {τ}

/-- **A class of `Sel_φ,{3,19}` restricts to an unramified class at every prime `v`.** -/
theorem kerRes_mem_unramifiedKerCohomology_of_mem_strictSelmer
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19).KerCoeff} (hc : c ∈ strictSelmer τ)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    isogeny19.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
      (isogeny19.baseChange (v.adicCompletion ℚ)).unramifiedKerCohomology := by
  rw [SelmerStructure.mem_selmerGroup_strictAt_iff] at hc
  by_cases hv : v ∈ S319
  · have h := hc.2 (.inl v) ⟨v, hv, rfl⟩
    rw [Isogeny.selmerStructure_localization] at h
    rw [h]
    exact zero_mem _
  · simp only [S319, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    let _ := isIntegral_adicCompletion curve19a3 v
    have := isElliptic_integralModel_E19a3 hv.2
    have hloc := (isogeny19.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc.1
      (.inl v)
    exact (isogeny19.baseChange (v.adicCompletion ℚ)).localKummerCondition_le_unramifiedKerCohomology
      (degree_baseChange_isogeny19_ne_zero_residueField hv.1) hloc

/-- **`c ↦ χ_c`**: a class of `H¹(ℚ, E₃[φ])` as a continuous homomorphism `G_ℚ → E₃[φ]`. -/
noncomputable abbrev strictChar :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19).KerCoeff ≃+
      Additive (ContinuousMonoidHom (AbsoluteGaloisGroup ℚ)
        (Multiplicative (Hom.ofIsogeny isogeny19).KerCoeff)) :=
  H1EquivOfSmulEqSelf smul_kerCoeff_isogeny19

/-- **`χ_c` kills the inertia group of every prime** for `c ∈ Sel_φ,{3,19}`. -/
theorem strictChar_apply_inertia
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny isogeny19).KerCoeff} (hc : c ∈ strictSelmer τ)
    (v : HeightOneSpectrum (𝓞 ℚ)) {g : AbsoluteGaloisGroup (v.adicCompletion ℚ)}
    (hg : g ∈ separableClosureInertiaSubgroup (v.adicCompletion ℚ)) :
    Additive.toMul (strictChar c) (absoluteGaloisGroupMap (τ (.inl v)) g) = 1 := by
  induction c using QuotientAddGroup.induction_on with
  | H f =>
  have h := kerRes_mem_unramifiedKerCohomology_of_mem_strictSelmer hc v
  rw [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1, unramifiedH1_def,
    AddMonoidHom.mem_ker] at h
  have h' := h
  erw [explicitMap1_mk] at h'
  have htriv : ∀ (s : separableClosureInertiaSubgroup (v.adicCompletion ℚ))
      (m : (Hom.ofIsogeny (isogeny19.baseChange (v.adicCompletion ℚ))).KerCoeff), s • m = m :=
    fun s m ↦ smul_kerCoeff_baseChange_isogeny19 _ (τ (.inl v)) (s : AbsoluteGaloisGroup _) m
  have h2 := congrArg (H1EquivOfSmulEqSelf htriv) h'
  rw [H1EquivOfSmulEqSelf_mk, map_zero] at h2
  have h3 := DFunLike.congr_fun (congrArg Additive.toMul h2) ⟨g, hg⟩
  rw [Z1EquivOfSmulEqSelf_apply] at h3
  have h4 : isogeny19.kerCoeffBaseChange (τ (.inl v))
      ((f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny isogeny19).KerCoeff)
        (absoluteGaloisGroupMap (τ (.inl v)) g)) = 0 := by
    simpa [cocyclesMap1_apply] using h3
  have h5 : (f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny isogeny19).KerCoeff)
      (absoluteGaloisGroupMap (τ (.inl v)) g) = 0 :=
    (kerCoeffBaseChange_isogeny19_bijective _ (τ (.inl v))).1 (by rw [h4, map_zero])
  rw [strictChar]
  erw [H1EquivOfSmulEqSelf_mk smul_kerCoeff_isogeny19,
    Z1EquivOfSmulEqSelf_apply smul_kerCoeff_isogeny19, h5]
  rfl

variable (τ)

/-- **`Sel_φ,{3,19} = 0`**: no cyclic cubic character of `G_ℚ` is unramified everywhere. -/
theorem strictSelmer_eq_bot : strictSelmer τ = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  have h1 := S56.Sha27Three.eq_one_of_forall_inertia (Additive.toMul (strictChar c))
    (fun v ↦ τ (.inl v)) (fun v _ hg ↦ strictChar_apply_inertia hc v hg)
  rw [AddSubgroup.mem_bot]
  apply strictChar.injective
  rw [map_zero]
  exact congrArg Additive.ofMul h1

end Strict

end TauTrack.GenusOneBSD.ShaThree19
