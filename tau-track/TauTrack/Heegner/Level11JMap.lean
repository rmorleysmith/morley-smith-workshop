module

public import TauTrack.Heegner.Level11
public import TauTrack.Szpiro.EichlerShimura11
public import TauTrack.LevelEleven.Hecke
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.Analysis.Complex.UpperHalfPlane.FixedDetMatrices
public import Mathlib.RingTheory.Valuation.Basic
import all Mathlib.Algebra.Polynomial.Degree.Defs
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Coordinate
import all TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import all TauCeti.Analysis.Meromorphic.Germ
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Coset
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimePower
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.ModularForms.DiamondOperators
import all TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import all TauCeti.NumberTheory.ModularForms.GeodesicIntegral.BetweenCusps
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import all TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauTrack.BSDLadder.ShaTwoCremona
import all TauTrack.ElevenFive.Torsion
import all TauTrack.LevelEleven.Basic
import all TauTrack.LevelEleven.CuspForm
import all TauTrack.LevelEleven.Hecke
import all TauTrack.S54.Gauss32
import Aesop.Search.Queue
import Mathlib.SetTheory.ZFC.PSet
import all TauCeti.Algebra.Module.Primitive.Basic

/-!
# The modular invariant `J₁, J₂` on `11a1`, degree-12 fiber bound, integrality, Fricke & Hecke

This file establishes the exact algebraic and analytic bridge between `X₀(11)` and the elliptic
curve `11a1` (`TauCeti.WorkedExamples.curve11a2 : y² + y = x³ − x² − 10x − 20`) needed for the
unconditional H2 Heegner-point construction:

1. **Exact `J₁` and `J₂` maps (`U11`, `V11`, `J1`, `J2`, `T11`, `point11C`)**: explicit integer
   polynomials `U11` (degree 11, leading coeff `743`) and `V11` (degree 10, leading coeff `−1`)
   giving `J1 x y = (U11(x) + V11(x) y) / (x − 16)¹¹`, matching `TauCeti.ModularForm.j` on `ℍ`
   (`J1_XY_eq_j`) via `a³ / d` (`J1_eq_a_cube_div_d`). With `T11 = (16, −61)` of order `5`,
   `J2 P = J1(T11 − P)` matches `j(11τ)` (`J2_XY_eq_j_eleven`).
2. **Degree-12 fiber bound (`Q0`, `fiberPoly`, `card_fiber_J1_le_twelve`,
   `ncard_fiber_J1_le_twelve`)**: the norm identity
   `U11² − U11·V11 − V11²(X³ − X² − 10X − 20) = (X − 16)¹¹ Q0` with `deg Q0 = 12`, `lc(Q0) = −1`,
   implies that every fiber `J1(x, y) = j₀` with `x ≠ 16` has cardinality at most `12`.
3. **Universal integrality (`isIntegral_XY_of_isIntegral_J1`, `valuation_XY_le_one_of_J1`)**:
   `-fiberPoly j₀` is monic over `ℤ[j₀]`, so integrality (or `v(J1 x y) ≤ 1` for any valuation)
   forces integrality (resp. `v x ≤ 1, v y ≤ 1`) of the coordinates `(x, y)` on `11a1`.
4. **Fricke involution (`w11`, `eich_w11_add_eich`, `exp11`, `point11C_w11`)**:
   `w₁₁(τ) = −1/(11τ)` satisfies `𝓔(w₁₁ τ) + 𝓔(τ) = −2πi ∫₀^{i∞} f` and
   `point11C (w11 τ) = T11 − point11C τ`.
5. **Hecke Eichler-integral identity (`heckeReps11`, `sum_eich_heckeReps11`,
   `sum_point11C_heckeReps11`, `sum_point11C_primitiveReps`)**: for every prime `ℓ ≠ 11`,
   `∑ A ∈ heckeReps11 ℓ, point11C (toGLReal _ A • τ) = newform11 ℓ • point11C τ`.
6. **Complex conjugation (`negConj`, `X_negConj`, `Y_negConj`, `point11C_negConj`)**:
   `X(-conj τ) = conj (X τ)`, `Y(-conj τ) = conj (Y τ)`, and `point11C` commutes with conjugation.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm TauCeti.WorkedExamples WeierstrassCurve
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup Complex Filter Topology OnePoint
open scoped MatrixGroups Real Manifold PeriodPair Polynomial

namespace TauTrack.Heegner.Level11JMap

open TauTrack TauTrack.ElevenFive TauTrack.S73.ElevenFour TauTrack.Szpiro.X0Eleven
open TauTrack.Heegner TauTrack.Heegner.Level11 TauTrack.Manin
open TauTrack.Szpiro.EichlerShimura (gZ FZ GZ map_gZ map_FZ)

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## Helper: explicit polynomials from coefficient lists -/

noncomputable def polyOfList : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * polyOfList l

private lemma coeff_polyOfList : ∀ (l : List ℤ) (n : ℕ), (polyOfList l).coeff n = l.getD n 0
  | [], _ => by simp [polyOfList]
  | a :: l, 0 => by simp [polyOfList]
  | a :: l, n + 1 => by
    simp only [polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
      coeff_polyOfList l n, zero_add]
    rfl

private lemma natDegree_polyOfList {l : List ℤ} {d : ℕ} (hlen : l.length = d + 1)
    (hlast : l.getD d 0 ≠ 0) : (polyOfList l).natDegree = d := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_polyOfList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      Option.getD_none]
  · rw [coeff_polyOfList]
    exact hlast

private lemma leadingCoeff_polyOfList {l : List ℤ} {d : ℕ} (hlen : l.length = d + 1)
    (hlast : l.getD d 0 ≠ 0) : (polyOfList l).leadingCoeff = l.getD d 0 := by
  rw [Polynomial.leadingCoeff, natDegree_polyOfList hlen hlast, coeff_polyOfList]

/-! ## Section 1: Exact integer polynomials `U11, V11` and `J₁, J₂` on `11a1` -/

/-- Explicit degree-11 integer polynomial `U11` in the numerator of `J₁(x, y)`. -/
noncomputable def U11 : ℤ[X] :=
  polyOfList
    [ -65571886394223652, 91576505827906298, 84887294145843033, 6419026712245052,
      -15124441025165095, -2179206296697095, 558818644494837, 81898270819143,
      2535876517772, 19161808636, 21559873, 743 ]

/-- Explicit degree-10 integer polynomial `V11` in the numerator of `J₁(x, y)`. -/
noncomputable def V11 : ℤ[X] :=
  polyOfList
    [ -26395208710078913, -16583607774597939, 10293966016026733, 5999011646737623,
      -579172383588254, -283597926046359, -17218222665169, -267091946884,
      -873240811, -196707, -1 ]

theorem natDegree_U11 : U11.natDegree = 11 :=
  natDegree_polyOfList (d := 11) rfl (by decide)

theorem leadingCoeff_U11 : U11.leadingCoeff = 743 :=
  leadingCoeff_polyOfList (d := 11) rfl (by decide)

theorem natDegree_V11 : V11.natDegree = 10 :=
  natDegree_polyOfList (d := 10) rfl (by decide)

theorem leadingCoeff_V11 : V11.leadingCoeff = -1 :=
  leadingCoeff_polyOfList (d := 10) rfl (by decide)

/-- The modular invariant map `J₁(x, y) = (U11(x) + V11(x)·y) / (x − 16)¹¹` on `11a1`. -/
noncomputable def J1 {F : Type*} [Field F] (x y : F) : F :=
  (Polynomial.aeval x U11 + Polynomial.aeval x V11 * y) / (x - 16) ^ 11

/-- `J1` commutes with any ring homomorphism between fields. -/
theorem J1_map {F K : Type*} [Field F] [Field K] (f : F →+* K) (x y : F) :
    J1 (f x) (f y) = f (J1 x y) := by
  have hev : ∀ P : ℤ[X], Polynomial.aeval (f x) P = f (Polynomial.aeval x P) := fun P ↦ by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  simp only [J1, hev, map_div₀, map_add, map_mul, map_pow, map_sub, map_ofNat]

/-- Norm of `d = −17x² − 243x + 859 − xy − 105y` on `11a1`: `d · d̄ = −(x − 16)⁵`. -/
theorem d_mul_d_conj {R : Type*} [CommRing R] {x y : R}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    (-17 * x ^ 2 - 243 * x + 859 - x * y - 105 * y) *
      (-17 * x ^ 2 - 243 * x + 859 - x * (-1 - y) - 105 * (-1 - y)) =
        -(x - 16) ^ 5 := by
  linear_combination -(x + 105) ^ 2 * hcurve

/-- For any `(x, y)` on `11a1` with `x ≠ 16`, `d = −17x² − 243x + 859 − xy − 105y ≠ 0`. -/
theorem d_ne_zero {F : Type*} [Field F] {x y : F}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) (hx : x ≠ 16) :
    -17 * x ^ 2 - 243 * x + 859 - x * y - 105 * y ≠ 0 := by
  intro hd
  have hprod := d_mul_d_conj hcurve
  rw [hd, zero_mul, eq_comm, neg_eq_zero] at hprod
  exact pow_ne_zero 5 (sub_ne_zero.mpr hx) hprod

private lemma aeval_U11 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x U11 =
      -65571886394223652 + x * (91576505827906298 + x * (84887294145843033 +
        x * (6419026712245052 + x * (-15124441025165095 + x * (-2179206296697095 +
          x * (558818644494837 + x * (81898270819143 + x * (2535876517772 +
            x * (19161808636 + x * (21559873 + x * 743)))))))))) := by
  simp only [U11, polyOfList, map_add, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, mul_zero, add_zero]
  simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]

private lemma aeval_V11 {R : Type*} [CommRing R] (x : R) :
    Polynomial.aeval x V11 =
      -26395208710078913 + x * (-16583607774597939 + x * (10293966016026733 +
        x * (5999011646737623 + x * (-579172383588254 + x * (-283597926046359 +
          x * (-17218222665169 + x * (-267091946884 + x * (-873240811 +
            x * (-196707 + x * (-1)))))))))) := by
  simp only [V11, polyOfList, map_add, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, mul_zero, add_zero]
  simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat, Int.cast_one]

/-- Core integral identity behind `J1_eq_a_cube_div_d`:
`(a · (x − 16)²)³ · (x − 16)⁵ = d · (U11(x) + V11(x) y)` on `11a1`. -/
private lemma a_num_cube_mul_eq {R : Type*} [CommRing R] {x y : R}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    (x ^ 3 + 2856 * x ^ 2 + 10206 * x - 20068 - (242 * x + 10769) * y) ^ 3 * (x - 16) ^ 5 =
      (-17 * x ^ 2 - 243 * x + 859 - x * y - 105 * y) *
        (Polynomial.aeval x U11 + Polynomial.aeval x V11 * y) := by
  set r : R := x ^ 3 - x ^ 2 - 10 * x - 20
  have hy2 : y ^ 2 = r - y := by linear_combination hcurve
  have hy3 : y ^ 3 = (r + 1) * y - r := by
    calc y ^ 3 = y * y ^ 2 := by ring
      _ = y * (r - y) := by rw [hy2]
      _ = r * y - y ^ 2 := by ring
      _ = r * y - (r - y) := by rw [hy2]
      _ = (r + 1) * y - r := by ring
  set A0 : R := x ^ 3 + 2856 * x ^ 2 + 10206 * x - 20068
  set A1 : R := -(242 * x + 10769)
  have hL : (A0 + A1 * y) ^ 3 =
      (A0 ^ 3 + 3 * A0 * A1 ^ 2 * r - A1 ^ 3 * r) +
        (3 * A0 ^ 2 * A1 - 3 * A0 * A1 ^ 2 + A1 ^ 3 * (r + 1)) * y := by
    calc (A0 + A1 * y) ^ 3
        = A0 ^ 3 + 3 * A0 ^ 2 * A1 * y + 3 * A0 * A1 ^ 2 * y ^ 2 + A1 ^ 3 * y ^ 3 := by ring
      _ = A0 ^ 3 + 3 * A0 ^ 2 * A1 * y + 3 * A0 * A1 ^ 2 * (r - y) +
            A1 ^ 3 * ((r + 1) * y - r) := by rw [hy2, hy3]
      _ = _ := by ring
  have hLHS : x ^ 3 + 2856 * x ^ 2 + 10206 * x - 20068 - (242 * x + 10769) * y = A0 + A1 * y := by
    simp only [A0, A1]; ring
  set D0 : R := -17 * x ^ 2 - 243 * x + 859
  set D1 : R := -(x + 105)
  have hD : -17 * x ^ 2 - 243 * x + 859 - x * y - 105 * y = D0 + D1 * y := by
    simp only [D0, D1]; ring
  set Uv : R := Polynomial.aeval x U11
  set Vv : R := Polynomial.aeval x V11
  have hR : (D0 + D1 * y) * (Uv + Vv * y) =
      (D0 * Uv + D1 * Vv * r) + (D0 * Vv + D1 * Uv - D1 * Vv) * y := by
    calc (D0 + D1 * y) * (Uv + Vv * y)
        = D0 * Uv + (D0 * Vv + D1 * Uv) * y + D1 * Vv * y ^ 2 := by ring
      _ = D0 * Uv + (D0 * Vv + D1 * Uv) * y + D1 * Vv * (r - y) := by rw [hy2]
      _ = _ := by ring
  rw [hLHS, hL, hD, hR]
  simp only [A0, A1, D0, D1, Uv, Vv, r, aeval_U11, aeval_V11]
  ring

/-- **Algebraic identity `a³ / d = J₁(x, y)`** on `11a1` over any field of characteristic `0`. -/
theorem J1_eq_a_cube_div_d {F : Type*} [Field F] [CharZero F] {x y : F}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) (hx : x ≠ 16) :
    let e := (-34 * x - 56 + 10 * y) / (x - 16)
    let a := 120 * (-x - 299 / 125 + 121 / 250 * e + 121 / 12000 * e ^ 2)
    let d := -17 * x ^ 2 - 243 * x + 859 - x * y - 105 * y
    d ≠ 0 ∧ a ^ 3 / d = J1 x y := by
  intro e a d
  have hx16 : x - 16 ≠ 0 := sub_ne_zero.mpr hx
  have hd : d ≠ 0 := d_ne_zero hcurve hx
  refine ⟨hd, ?_⟩
  set anum : F := x ^ 3 + 2856 * x ^ 2 + 10206 * x - 20068 - (242 * x + 10769) * y
  have ha : a * (x - 16) ^ 2 = anum := by
    have he' : e * (x - 16) = -34 * x - 56 + 10 * y := div_mul_cancel₀ _ hx16
    have ha1 : a * (x - 16) ^ 2 = -120 * x * (x - 16) ^ 2 - 35880 / 125 * (x - 16) ^ 2 +
        14520 / 250 * (e * (x - 16)) * (x - 16) + 14520 / 12000 * (e * (x - 16)) ^ 2 := by
      simp only [a]; ring
    rw [ha1, he']
    linear_combination (121 : F) * hcurve
  have ha' : a = anum / (x - 16) ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hx16) ha
  have hcube := a_num_cube_mul_eq hcurve
  rw [ha', J1]
  have h11 : (x - 16) ^ 11 ≠ 0 := pow_ne_zero 11 hx16
  have h6 : (x - 16) ^ 6 ≠ 0 := pow_ne_zero 6 hx16
  rw [div_pow, ← pow_mul, show 2 * 3 = 6 by norm_num, div_div,
    div_eq_div_iff (mul_ne_zero h6 hd) h11]
  calc anum ^ 3 * (x - 16) ^ 11
      = anum ^ 3 * (x - 16) ^ 5 * (x - 16) ^ 6 := by ring
    _ = d * (Polynomial.aeval x U11 + Polynomial.aeval x V11 * y) * (x - 16) ^ 6 := by
          rw [hcube]
    _ = (Polynomial.aeval x U11 + Polynomial.aeval x V11 * y) * ((x - 16) ^ 6 * d) := by ring

/-- **`J₁(X(τ), Y(τ)) = j(τ)`** for every `τ ∈ ℍ` with `X(τ) ≠ 16`. -/
theorem J1_XY_eq_j {τ : ℍ} (hX : X τ ≠ 16) : J1 (X τ) (Y τ) = TauCeti.ModularForm.j τ := by
  have hg := gF_ne_zero τ
  have hX16 : X τ - 16 ≠ 0 := sub_ne_zero.mpr hX
  have hcurve := curve_identity τ
  have he : eF τ / gF τ = (-34 * X τ - 56 + 10 * Y τ) / (X τ - 16) := by
    have h8 := sturm8_apply τ
    rw [eq_div_iff hX16]
    simp only [X, Y]
    field_simp
    linear_combination 2 * h8
  have ha : E₄ τ / gF τ ^ 2 =
      120 * (-X τ - 299 / 125 + 121 / 250 * (eF τ / gF τ) +
        121 / 12000 * (eF τ / gF τ) ^ 2) := by
    have hF := F4_apply τ
    have hE4 : E₄ τ = 120 * (-F4 τ - 299 / 125 * gF τ ^ 2 +
        121 / 250 * (gF τ * eF τ) + 121 / 12000 * eF τ ^ 2) := by
      linear_combination 120 * hF
    rw [hE4, X]
    field_simp
  have hd : ModularForm.discriminant τ / gF τ ^ 6 =
      -17 * X τ ^ 2 - 243 * X τ + 859 - X τ * Y τ - 105 * Y τ := by
    have h12 := sturm12Delta_apply τ
    simp only [X, Y]
    field_simp
    linear_combination h12
  have halg := (J1_eq_a_cube_div_d hcurve hX).2
  rw [← halg, ← he, ← ha, ← hd, TauCeti.ModularForm.j_apply]
  have hΔ := ModularForm.discriminant_ne_zero τ
  field_simp

/-- The rational `5`-torsion point `T₁₁ = (16, −61)` on `11a1` over any field of char `0`. -/
noncomputable def T11 {F : Type*} [Field F] [CharZero F] : (curve11a2⁄F).toAffine.Point :=
  ElevenFive.R11 (by norm_num : (11 : F) ≠ 0)

theorem T11_eq_some {F : Type*} [Field F] [CharZero F] :
    (T11 (F := F)) = .some 16 (-61) (ElevenFive.ns_R (by norm_num : (11 : F) ≠ 0)) :=
  rfl

theorem T11_ne_zero {F : Type*} [Field F] [CharZero F] : (T11 (F := F)) ≠ 0 :=
  Affine.Point.some_ne_zero _

/-- `5 • T₁₁ = 0`. -/
theorem five_nsmul_T11 {F : Type*} [Field F] [DecidableEq F] [CharZero F] :
    5 • (T11 (F := F)) = 0 := by
  have h11 : (11 : F) ≠ 0 := by norm_num
  rw [T11, ← ElevenFive.two_nsmul_P h11, smul_comm, ElevenFive.five_nsmul_P h11, smul_zero]

/-- `T₁₁` has exact order `5`. -/
theorem addOrderOf_T11 {F : Type*} [Field F] [DecidableEq F] [CharZero F] :
    addOrderOf (T11 (F := F)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact addOrderOf_eq_prime five_nsmul_T11 T11_ne_zero

/-- `T₁₁` is fixed by every algebra map `f : F →ₐ[S] K`. -/
theorem map_T11 {S F K : Type*} [CommRing S] [Field F] [Field K] [CharZero F] [CharZero K]
    [DecidableEq F] [DecidableEq K] [Algebra S F] [Algebra S K] (f : F →ₐ[S] K) :
    Affine.Point.map (W' := curve11a2.toAffine) f (T11 (F := F)) = T11 (F := K) := by
  simp only [T11_eq_some, Affine.Point.map_some, map_ofNat, map_neg]

/-- The second modular invariant `J₂(P) = J₁(T₁₁ − P)` on `11a1` (and `0` at `P = T₁₁`). -/
noncomputable def J2 {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    (P : (curve11a2⁄F).toAffine.Point) : F :=
  match T11 - P with
  | 0 => 0
  | .some x' y' _ => J1 x' y'

/-- `J₂` commutes with any algebra map `f : F →ₐ[S] K`. -/
theorem J2_map {S F K : Type*} [CommRing S] [Field F] [Field K] [CharZero F] [CharZero K]
    [DecidableEq F] [DecidableEq K] [Algebra S F] [Algebra S K]
    (f : F →ₐ[S] K) (P : (curve11a2⁄F).toAffine.Point) :
    J2 (Affine.Point.map (W' := curve11a2.toAffine) f P) = f (J2 P) := by
  simp only [J2]
  rw [← map_T11 f, ← map_sub]
  cases T11 - P with
  | zero =>
    rw [← Affine.Point.zero_def, Affine.Point.map_zero]
    simp
  | some x' y' hns =>
    simp only [Affine.Point.map_some]
    exact J1_map f.toRingHom x' y'

/-- Every `(X τ, Y τ)` is a nonsingular point of `11a1` over `ℂ`. -/
theorem nonsingular_XY (τ : ℍ) : (curve11a2⁄ℂ).toAffine.Nonsingular (X τ) (Y τ) := by
  have : (curve11a2⁄ℂ).IsElliptic := ElevenFive.isElliptic_E11 (by norm_num)
  exact Affine.equation_iff_nonsingular.mp ((equation_curve11a2_iff (X τ) (Y τ)).mpr
    (curve_identity τ))

/-- The modular parametrization `τ ↦ (X(τ), Y(τ))` from `ℍ` into `11a1(ℂ)`. -/
noncomputable def point11C (τ : ℍ) : (curve11a2⁄ℂ).toAffine.Point :=
  .some (X τ) (Y τ) (nonsingular_XY τ)

theorem point11C_eq_some (τ : ℍ) :
    point11C τ = .some (X τ) (Y τ) (nonsingular_XY τ) :=
  rfl

/-! ## Section 2: Degree-12 fiber bound for `J₁` -/

/-- Explicit degree-12 integer polynomial `Q0` with leading coefficient `−1` satisfying
`U11² − U11·V11 − V11²(X³ − X² − 10X − 20) = (X − 16)¹¹ · Q0`. -/
noncomputable def Q0 : ℤ[X] :=
  polyOfList
    [ -938088619215043881313, -1429162285920963204012, -1109062832247793561050,
      -496965295194618082580, -135628563574545832527, -18458351909556723384,
      -351543644150873900, 240031324070489688, -11162969858122863,
      147787808247332, -8373856986, 158460, -1 ]

theorem natDegree_Q0 : Q0.natDegree = 12 :=
  natDegree_polyOfList (d := 12) rfl (by decide)

theorem leadingCoeff_Q0 : Q0.leadingCoeff = -1 :=
  leadingCoeff_polyOfList (d := 12) rfl (by decide)

/-- **Norm identity**: `U11² − U11·V11 − V11²(X³ − X² − 10X − 20) = (X − 16)¹¹ · Q0` in `ℤ[X]`. -/
theorem norm_U11_V11_eq :
    U11 ^ 2 - U11 * V11 - V11 ^ 2 * (Polynomial.X ^ 3 - Polynomial.X ^ 2 -
      Polynomial.C 10 * Polynomial.X - Polynomial.C 20) =
      (Polynomial.X - Polynomial.C 16) ^ 11 * Q0 := by
  simp only [U11, V11, Q0, polyOfList, map_neg, map_ofNat, map_one, mul_zero, add_zero]
  ring

/-- The degree-12 fiber polynomial for `J₁(x, y) = j₀` over any field `F`:
`fiberPoly j₀ = Q0 − j₀·(2U11 − V11) + j₀²·(X − 16)¹¹`. -/
noncomputable def fiberPoly {F : Type*} [Field F] (j0 : F) : F[X] :=
  Q0.map (Int.castRingHom F) -
    Polynomial.C j0 * (2 * U11.map (Int.castRingHom F) - V11.map (Int.castRingHom F)) +
    Polynomial.C (j0 ^ 2) * (Polynomial.X - Polynomial.C 16) ^ 11

private lemma natDegree_map_Q0 (R : Type*) [CommRing R] [Nontrivial R] :
    (Q0.map (Int.castRingHom R)).natDegree = 12 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_map_le.trans natDegree_Q0.le) ?_
  rw [Polynomial.coeff_map, ← natDegree_Q0, ← Polynomial.leadingCoeff, leadingCoeff_Q0]
  simp

private lemma leadingCoeff_map_Q0 (R : Type*) [CommRing R] [Nontrivial R] :
    (Q0.map (Int.castRingHom R)).leadingCoeff = -1 := by
  rw [Polynomial.leadingCoeff, natDegree_map_Q0, Polynomial.coeff_map, ← natDegree_Q0,
    ← Polynomial.leadingCoeff, leadingCoeff_Q0]
  simp

private lemma natDegree_fiberPoly_tail_le {F : Type*} [Field F] (j0 : F) :
    (-Polynomial.C j0 * (2 * U11.map (Int.castRingHom F) - V11.map (Int.castRingHom F)) +
      Polynomial.C (j0 ^ 2) * (Polynomial.X - Polynomial.C 16) ^ 11).natDegree ≤ 11 := by
  have hU : (U11.map (Int.castRingHom F)).natDegree ≤ 11 :=
    Polynomial.natDegree_map_le.trans natDegree_U11.le
  have hV : (V11.map (Int.castRingHom F)).natDegree ≤ 10 :=
    Polynomial.natDegree_map_le.trans natDegree_V11.le
  have h2U : ((2 : F[X]) * U11.map (Int.castRingHom F)).natDegree ≤ 11 :=
    Polynomial.natDegree_mul_le.trans (by simp; omega)
  have hUV : (2 * U11.map (Int.castRingHom F) - V11.map (Int.castRingHom F)).natDegree ≤ 11 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le h2U (hV.trans (by norm_num)))
  have hT1 : (-Polynomial.C j0 *
      (2 * U11.map (Int.castRingHom F) - V11.map (Int.castRingHom F))).natDegree ≤ 11 := by
    calc _ ≤ (-Polynomial.C j0).natDegree +
          (2 * U11.map (Int.castRingHom F) - V11.map (Int.castRingHom F)).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + 11 := add_le_add (by simp) hUV
      _ = 11 := zero_add 11
  have hT2 : (Polynomial.C (j0 ^ 2) * (Polynomial.X - Polynomial.C (16 : F)) ^ 11).natDegree ≤ 11 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le hT1 hT2)

/-- `fiberPoly j₀` has exact degree `12` over every field `F`. -/
theorem natDegree_fiberPoly {F : Type*} [Field F] (j0 : F) : (fiberPoly j0).natDegree = 12 := by
  have heq : fiberPoly j0 = Q0.map (Int.castRingHom F) +
      (-Polynomial.C j0 * (2 * U11.map (Int.castRingHom F) - V11.map (Int.castRingHom F)) +
        Polynomial.C (j0 ^ 2) * (Polynomial.X - Polynomial.C 16) ^ 11) := by
    simp only [fiberPoly]; ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_map_Q0 F
  · rw [natDegree_map_Q0]; exact Nat.lt_succ_of_le (natDegree_fiberPoly_tail_le j0)

/-- `fiberPoly j₀` has leading coefficient `−1` over every field `F`. -/
theorem leadingCoeff_fiberPoly {F : Type*} [Field F] (j0 : F) :
    (fiberPoly j0).leadingCoeff = -1 := by
  have heq : fiberPoly j0 = Q0.map (Int.castRingHom F) +
      (-Polynomial.C j0 * (2 * U11.map (Int.castRingHom F) - V11.map (Int.castRingHom F)) +
        Polynomial.C (j0 ^ 2) * (Polynomial.X - Polynomial.C 16) ^ 11) := by
    simp only [fiberPoly]; ring
  rw [heq, Polynomial.leadingCoeff_add_of_degree_lt']
  · exact leadingCoeff_map_Q0 F
  · exact (Polynomial.degree_le_natDegree.trans
      (WithBot.coe_le_coe.mpr (natDegree_fiberPoly_tail_le j0))).trans_lt
      (by rw [Polynomial.degree_eq_natDegree (by
        intro h0; have := leadingCoeff_map_Q0 F; rw [h0] at this; simp at this),
        natDegree_map_Q0]; decide)

theorem fiberPoly_ne_zero {F : Type*} [Field F] (j0 : F) : fiberPoly j0 ≠ 0 := by
  intro h0
  have := leadingCoeff_fiberPoly j0
  rw [h0, Polynomial.leadingCoeff_zero] at this
  exact neg_ne_zero.mpr one_ne_zero this.symm

/-- Shifted norm identity in `F[X]`:
`(U11 − j₀(X − 16)¹¹)² − (U11 − j₀(X − 16)¹¹)·V11 − V11²·R11 = (X − 16)¹¹ · fiberPoly j₀`. -/
private lemma shifted_norm_eq_fiberPoly {F : Type*} [Field F] (j0 : F) :
    let u := U11.map (Int.castRingHom F)
    let v := V11.map (Int.castRingHom F)
    let u' := u - Polynomial.C j0 * (Polynomial.X - Polynomial.C 16) ^ 11
    let r := Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C (10 : F) * Polynomial.X -
      Polynomial.C 20
    u' ^ 2 - u' * v - v ^ 2 * r = (Polynomial.X - Polynomial.C 16) ^ 11 * fiberPoly j0 := by
  intro u v u' r
  have hnorm := congrArg (Polynomial.map (Int.castRingHom F)) norm_U11_V11_eq
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat, map_ofNat] at hnorm
  have hsq : Polynomial.C (j0 ^ 2) = Polynomial.C j0 ^ 2 := map_pow Polynomial.C j0 2
  simp only [u', u, v, r, fiberPoly, hsq, map_ofNat]
  linear_combination hnorm

/-- If `(x, y)` lies on `11a1` with `x ≠ 16` and `J₁(x, y) = j₀`, then `fiberPoly j₀` vanishes
at `x`. -/
theorem isRoot_fiberPoly_of_J1_eq {F : Type*} [Field F] {x y j0 : F}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) (hx : x ≠ 16) (hj : J1 x y = j0) :
    (fiberPoly j0).IsRoot x := by
  have hx16 : x - 16 ≠ 0 := sub_ne_zero.mpr hx
  have hJ : (U11.map (Int.castRingHom F)).eval x + (V11.map (Int.castRingHom F)).eval x * y =
      j0 * (x - 16) ^ 11 := by
    rw [J1, div_eq_iff (pow_ne_zero 11 hx16)] at hj
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hj
  have hu' : (U11.map (Int.castRingHom F)).eval x - j0 * (x - 16) ^ 11 =
      -(V11.map (Int.castRingHom F)).eval x * y := by
    linear_combination hJ
  have hev := congrArg (Polynomial.eval x) (shifted_norm_eq_fiberPoly j0)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hev
  rw [hu'] at hev
  have hlhs :
      (-(V11.map (Int.castRingHom F)).eval x * y) ^ 2 -
        -(V11.map (Int.castRingHom F)).eval x * y * (V11.map (Int.castRingHom F)).eval x -
        (V11.map (Int.castRingHom F)).eval x ^ 2 * (x ^ 3 - x ^ 2 - 10 * x - 20) = 0 := by
    linear_combination (V11.map (Int.castRingHom F)).eval x ^ 2 * hcurve
  rw [hlhs] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero 11 hx16)

/-- If two distinct points `(x, y₁)` and `(x, y₂)` on `11a1` with `x ≠ 16` both have `J₁ = j₀`,
then `(X − x)²` divides `fiberPoly j₀`. -/
private lemma sq_dvd_fiberPoly_of_two_J1_eq {F : Type*} [Field F] {x y₁ y₂ j0 : F}
    (hx : x ≠ 16) (hy : y₁ ≠ y₂) (hj₁ : J1 x y₁ = j0) (hj₂ : J1 x y₂ = j0) :
    (Polynomial.X - Polynomial.C x) ^ 2 ∣ fiberPoly j0 := by
  have hx16 : x - 16 ≠ 0 := sub_ne_zero.mpr hx
  have h1 : (U11.map (Int.castRingHom F)).eval x + (V11.map (Int.castRingHom F)).eval x * y₁ =
      j0 * (x - 16) ^ 11 := by
    rw [J1, div_eq_iff (pow_ne_zero 11 hx16)] at hj₁
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hj₁
  have h2 : (U11.map (Int.castRingHom F)).eval x + (V11.map (Int.castRingHom F)).eval x * y₂ =
      j0 * (x - 16) ^ 11 := by
    rw [J1, div_eq_iff (pow_ne_zero 11 hx16)] at hj₂
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using hj₂
  have hv0 : (V11.map (Int.castRingHom F)).eval x = 0 := by
    have : (V11.map (Int.castRingHom F)).eval x * (y₁ - y₂) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hy)
  have hu'0 : (U11.map (Int.castRingHom F) -
      Polynomial.C j0 * (Polynomial.X - Polynomial.C 16) ^ 11).eval x = 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [hv0, zero_mul, add_zero] at h1
    linear_combination h1
  set u' := U11.map (Int.castRingHom F) - Polynomial.C j0 * (Polynomial.X - Polynomial.C 16) ^ 11
  set v := V11.map (Int.castRingHom F)
  have hdvdu' : Polynomial.X - Polynomial.C x ∣ u' := Polynomial.dvd_iff_isRoot.mpr hu'0
  have hdvdv : Polynomial.X - Polynomial.C x ∣ v := Polynomial.dvd_iff_isRoot.mpr hv0
  have hsq : (Polynomial.X - Polynomial.C x) ^ 2 ∣
      (Polynomial.X - Polynomial.C 16) ^ 11 * fiberPoly j0 := by
    rw [← shifted_norm_eq_fiberPoly j0]
    refine dvd_sub (dvd_sub ?_ ?_) ?_
    · exact pow_dvd_pow_of_dvd hdvdu' 2
    · rw [sq]; exact mul_dvd_mul hdvdu' hdvdv
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hdvdv 2) _
  have hcop : IsCoprime (Polynomial.X - Polynomial.C x) (Polynomial.X - Polynomial.C 16) := by
    refine ⟨-Polynomial.C (x - 16)⁻¹, Polynomial.C (x - 16)⁻¹, ?_⟩
    have : (-Polynomial.C (x - 16)⁻¹) * (Polynomial.X - Polynomial.C x) +
        Polynomial.C (x - 16)⁻¹ * (Polynomial.X - Polynomial.C 16) =
        Polynomial.C ((x - 16)⁻¹ * (x - 16)) := by
      simp only [map_mul, map_sub]; ring
    rw [this, inv_mul_cancel₀ hx16, map_one]
  exact (hcop.pow_left.pow_right).dvd_of_dvd_mul_left hsq

/-- Helper: `x`-coordinate of an affine point (junk `0` at infinity). -/
private def pointX {F : Type*} [Field F] : (curve11a2⁄F).toAffine.Point → F
  | 0 => 0
  | .some x _ _ => x

/-- **Degree-12 fiber bound (`Finset` form)**: any finite set of affine points `(x, y)` on `11a1`
over any field `F` with `x ≠ 16` and `J₁(x, y) = j₀` has cardinality at most `12`. -/
theorem card_fiber_J1_le_twelve {F : Type*} [Field F] [DecidableEq F] (j0 : F)
    (S : Finset (curve11a2⁄F).toAffine.Point)
    (hS : ∀ P ∈ S, ∃ x y h, P = .some x y h ∧ x ≠ 16 ∧ J1 x y = j0) :
    S.card ≤ 12 := by
  have hdecomp : S.card = ∑ x ∈ S.image pointX, (S.filter (fun P ↦ pointX P = x)).card :=
    Finset.card_eq_sum_card_image pointX S
  have hle : ∑ x ∈ S.image pointX, (S.filter (fun P ↦ pointX P = x)).card ≤
      ∑ x ∈ S.image pointX, (fiberPoly j0).roots.count x := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    set Fx := S.filter (fun P ↦ pointX P = x)
    by_cases h0 : Fx.card = 0
    · omega
    obtain ⟨P₁, hP₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have hP₁S : P₁ ∈ S := (Finset.mem_filter.mp hP₁).1
    have hP₁x : pointX P₁ = x := (Finset.mem_filter.mp hP₁).2
    obtain ⟨x₁, y₁, hns₁, rfl, hx₁, hj₁⟩ := hS P₁ hP₁S
    have hx₁_eq : x₁ = x := hP₁x
    subst hx₁_eq
    have hcurve₁ : y₁ ^ 2 + y₁ = x₁ ^ 3 - x₁ ^ 2 - 10 * x₁ - 20 :=
      (equation_curve11a2_iff x₁ y₁).mp hns₁.1
    by_cases h1 : Fx.card ≤ 1
    · have hroot : (fiberPoly j0).IsRoot x₁ := isRoot_fiberPoly_of_J1_eq hcurve₁ hx₁ hj₁
      have hpos : 0 < (fiberPoly j0).roots.count x₁ := by
        rw [Multiset.count_pos, Polynomial.mem_roots (fiberPoly_ne_zero j0)]
        exact hroot
      omega
    · have hgt : 1 < Fx.card := lt_of_not_ge h1
      obtain ⟨P₂, hP₂, hne⟩ := Finset.exists_mem_ne hgt (.some x₁ y₁ hns₁)
      have hP₂S : P₂ ∈ S := (Finset.mem_filter.mp hP₂).1
      have hP₂x : pointX P₂ = x₁ := (Finset.mem_filter.mp hP₂).2
      obtain ⟨x₂, y₂, hns₂, rfl, _, hj₂⟩ := hS P₂ hP₂S
      have hx₂_eq : x₂ = x₁ := hP₂x
      subst hx₂_eq
      have hyne : y₁ ≠ y₂ := fun h ↦ hne (by subst h; rfl)
      have hcard2 : Fx.card ≤ 2 := by
        have hsub : Fx ⊆ {.some x₂ y₁ hns₁, .some x₂ y₂ hns₂} := by
          intro Q hQ
          obtain ⟨xq, yq, hnsq, rfl, _, _⟩ := hS Q (Finset.mem_filter.mp hQ).1
          have hxq : xq = x₂ := (Finset.mem_filter.mp hQ).2
          subst hxq
          have hq : yq ^ 2 + yq = xq ^ 3 - xq ^ 2 - 10 * xq - 20 :=
            (equation_curve11a2_iff xq yq).mp hnsq.1
          have h2 : y₂ ^ 2 + y₂ = xq ^ 3 - xq ^ 2 - 10 * xq - 20 :=
            (equation_curve11a2_iff xq y₂).mp hns₂.1
          have hfac1 : (yq - y₁) * (yq + y₁ + 1) = 0 := by linear_combination hq - hcurve₁
          have hfac2 : (y₂ - y₁) * (y₂ + y₁ + 1) = 0 := by linear_combination h2 - hcurve₁
          have hy2eq : y₂ + y₁ + 1 = 0 :=
            (mul_eq_zero.mp hfac2).resolve_left (sub_ne_zero.mpr hyne.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton, Affine.Point.some.injEq, true_and]
          rcases mul_eq_zero.mp hfac1 with h | h
          · exact Or.inl (sub_eq_zero.mp h)
          · exact Or.inr (by linear_combination h - hy2eq)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hdvd2 := sq_dvd_fiberPoly_of_two_J1_eq hx₁ hyne hj₁ hj₂
      have hcount2 : 2 ≤ (fiberPoly j0).roots.count x₂ := by
        rw [Polynomial.count_roots]
        exact (Polynomial.le_rootMultiplicity_iff (fiberPoly_ne_zero j0)).mpr hdvd2
      exact hcard2.trans hcount2
  have hsum_le : ∑ x ∈ S.image pointX, (fiberPoly j0).roots.count x ≤
      (fiberPoly j0).roots.card := by
    classical
    calc ∑ x ∈ S.image pointX, (fiberPoly j0).roots.count x
        ≤ ∑ x ∈ (fiberPoly j0).roots.toFinset, (fiberPoly j0).roots.count x := by
            refine Finset.sum_le_sum_of_ne_zero fun x _ hne ↦ ?_
            rw [Multiset.mem_toFinset, ← Multiset.count_pos]
            exact Nat.pos_of_ne_zero hne
      _ = (fiberPoly j0).roots.card := by
            rw [← Multiset.toFinset_sum_count_eq (fiberPoly j0).roots]
  calc S.card
      = ∑ x ∈ S.image pointX, (S.filter (fun P ↦ pointX P = x)).card := hdecomp
    _ ≤ ∑ x ∈ S.image pointX, (fiberPoly j0).roots.count x := hle
    _ ≤ (fiberPoly j0).roots.card := hsum_le
    _ ≤ (fiberPoly j0).natDegree := Polynomial.card_roots' _
    _ = 12 := natDegree_fiberPoly j0

/-- The fiber `{P = (x, y) ∈ 11a1(F) : x ≠ 16 ∧ J₁(x, y) = j₀}` is finite. -/
theorem finite_fiber_J1 {F : Type*} [Field F] (j0 : F) :
    {P : (curve11a2⁄F).toAffine.Point |
      ∃ x y h, P = .some x y h ∧ x ≠ 16 ∧ J1 x y = j0}.Finite := by
  classical
  set S : Set (curve11a2⁄F).toAffine.Point :=
    {P | ∃ x y h, P = .some x y h ∧ x ≠ 16 ∧ J1 x y = j0}
  have hfinX : {x : F | (fiberPoly j0).IsRoot x}.Finite :=
    (fiberPoly j0).roots.toFinset.finite_toSet.subset fun x hx ↦ by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (fiberPoly_ne_zero j0)]
      exact hx
  have hsub : S ⊆ ⋃ x ∈ {x : F | (fiberPoly j0).IsRoot x}, {P ∈ S | pointX P = x} := by
    rintro P ⟨x, y, h, rfl, hx, hj⟩
    exact Set.mem_biUnion
      (isRoot_fiberPoly_of_J1_eq ((equation_curve11a2_iff x y).mp h.1) hx hj)
      ⟨⟨x, y, h, rfl, hx, hj⟩, rfl⟩
  refine (hfinX.biUnion fun x _ ↦ ?_).subset hsub
  by_cases hex : ∃ y, ∃ h : (curve11a2⁄F).toAffine.Nonsingular x y, True
  · obtain ⟨y₁, hns₁, -⟩ := hex
    have hcurve₁ : y₁ ^ 2 + y₁ = x ^ 3 - x ^ 2 - 10 * x - 20 :=
      (equation_curve11a2_iff x y₁).mp hns₁.1
    have hpair : {P ∈ S | pointX P = x} ⊆ {.some x y₁ hns₁, -.some x y₁ hns₁} := by
      rintro P ⟨⟨x', y', hns', rfl, _, _⟩, hPx⟩
      have hx' : x' = x := hPx
      subst hx'
      have hcurve' : y' ^ 2 + y' = x' ^ 3 - x' ^ 2 - 10 * x' - 20 :=
        (equation_curve11a2_iff x' y').mp hns'.1
      have hfac : (y' - y₁) * (y' + y₁ + 1) = 0 := by linear_combination hcurve' - hcurve₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Affine.Point.neg_some,
        Affine.Point.some.injEq, Affine.negY, E11_a₁, E11_a₃, zero_mul, sub_zero, true_and]
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (by linear_combination h)
    exact ((Set.finite_singleton _).insert _).subset hpair
  · refine Set.finite_empty.subset ?_
    rintro P ⟨⟨x', y', hns', rfl, _, _⟩, hPx⟩
    have hx' : x' = x := hPx
    subst hx'
    exact hex ⟨y', hns', trivial⟩

/-- **Degree-12 fiber bound (`Set.ncard` form)**: the fiber of `J₁` over `j₀` (off `x = 16`)
has at most `12` points. -/
theorem ncard_fiber_J1_le_twelve {F : Type*} [Field F] (j0 : F) :
    {P : (curve11a2⁄F).toAffine.Point |
      ∃ x y h, P = .some x y h ∧ x ≠ 16 ∧ J1 x y = j0}.ncard ≤ 12 := by
  classical
  have hfin := finite_fiber_J1 j0
  rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]
  exact card_fiber_J1_le_twelve j0 hfin.toFinset (fun P hP ↦ hfin.mem_toFinset.mp hP)

/-! ## Section 3: Universal integrality of `X, Y` from integrality of `J₁` -/

/-- The monic degree-12 polynomial `-fiberPoly j₀` lifted to `ℤ[j₀]`. -/
private noncomputable def monicFiberPoly {F : Type*} [Field F] (j0 : F) :
    (Algebra.adjoin ℤ ({j0} : Set F))[X] :=
  -(Q0.map (Int.castRingHom (Algebra.adjoin ℤ ({j0} : Set F)))) +
    Polynomial.C (⟨j0, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin ℤ ({j0} : Set F)) *
      (2 * U11.map (Int.castRingHom _) - V11.map (Int.castRingHom _)) -
    Polynomial.C ((⟨j0, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin ℤ ({j0} : Set F)) ^ 2) *
      (Polynomial.X - Polynomial.C 16) ^ 11

private lemma monicFiberPoly_monic {F : Type*} [Field F] (j0 : F) :
    (monicFiberPoly j0).Monic := by
  set A := Algebra.adjoin ℤ ({j0} : Set F)
  set jA : A := ⟨j0, Algebra.subset_adjoin rfl⟩
  have hdegQ : (-(Q0.map (Int.castRingHom A))).natDegree = 12 := by
    rw [Polynomial.natDegree_neg, natDegree_map_Q0]
  have hlcQ : (-(Q0.map (Int.castRingHom A))).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_neg, leadingCoeff_map_Q0, neg_neg]
  have htail : (Polynomial.C jA *
      (2 * U11.map (Int.castRingHom A) - V11.map (Int.castRingHom A)) -
      Polynomial.C (jA ^ 2) * (Polynomial.X - Polynomial.C 16) ^ 11).natDegree ≤ 11 := by
    have hU : (U11.map (Int.castRingHom A)).natDegree ≤ 11 :=
      Polynomial.natDegree_map_le.trans natDegree_U11.le
    have hV : (V11.map (Int.castRingHom A)).natDegree ≤ 10 :=
      Polynomial.natDegree_map_le.trans natDegree_V11.le
    have h2U : ((2 : A[X]) * U11.map (Int.castRingHom A)).natDegree ≤ 11 :=
      Polynomial.natDegree_mul_le.trans (by simp; omega)
    have hUV : (2 * U11.map (Int.castRingHom A) - V11.map (Int.castRingHom A)).natDegree ≤ 11 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le h2U (hV.trans (by norm_num)))
    have hT1 : (Polynomial.C jA *
        (2 * U11.map (Int.castRingHom A) - V11.map (Int.castRingHom A))).natDegree ≤ 11 :=
      Polynomial.natDegree_mul_le.trans (by simp [hUV])
    have hT2 : (Polynomial.C (jA ^ 2) * (Polynomial.X - Polynomial.C (16 : A)) ^ 11).natDegree ≤
        11 :=
      Polynomial.natDegree_mul_le.trans (by simp)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hT1 hT2)
  have heq : monicFiberPoly j0 = -(Q0.map (Int.castRingHom A)) +
      (Polynomial.C jA * (2 * U11.map (Int.castRingHom A) - V11.map (Int.castRingHom A)) -
        Polynomial.C (jA ^ 2) * (Polynomial.X - Polynomial.C 16) ^ 11) := by
    simp only [monicFiberPoly, A, jA]; ring
  rw [Polynomial.Monic, heq, Polynomial.leadingCoeff_add_of_degree_lt']
  · exact hlcQ
  · exact (Polynomial.degree_le_natDegree.trans
      (WithBot.coe_le_coe.mpr htail)).trans_lt
      (by rw [Polynomial.degree_eq_natDegree (by
        intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlcQ; exact zero_ne_one hlcQ),
        hdegQ]; decide)

/-- **Universal integrality (`IsIntegral ℤ` form)**: if `(x, y)` lies on `11a1` over any field
`F` with `x ≠ 16` and `J₁(x, y)` is integral over `ℤ`, then both `x` and `y` are integral over
`ℤ`. -/
theorem isIntegral_XY_of_isIntegral_J1 {F : Type*} [Field F] {x y : F}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) (hx : x ≠ 16)
    (hj : IsIntegral ℤ (J1 x y)) :
    IsIntegral ℤ x ∧ IsIntegral ℤ y := by
  set j0 : F := J1 x y
  set A := Algebra.adjoin ℤ ({j0} : Set F)
  have : Algebra.IsIntegral ℤ A :=
    Algebra.IsIntegral.adjoin (by rintro z rfl; exact hj)
  have hxA : IsIntegral A x := by
    refine ⟨monicFiberPoly j0, monicFiberPoly_monic j0, ?_⟩
    have hroot : (fiberPoly j0).eval x = 0 := isRoot_fiberPoly_of_J1_eq hcurve hx rfl
    have hevMap : ∀ P : ℤ[X],
        Polynomial.eval₂ (algebraMap A F) x (P.map (Int.castRingHom A)) =
          (P.map (Int.castRingHom F)).eval x := fun P ↦ by
      rw [Polynomial.eval₂_map, Polynomial.eval_map]
      congr 1
    have heval : Polynomial.eval₂ (algebraMap A F) x (monicFiberPoly j0) =
        -(fiberPoly j0).eval x := by
      unfold monicFiberPoly fiberPoly
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
        Polynomial.eval₂_ofNat, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
        map_pow, map_ofNat]
      rw [hevMap Q0, hevMap U11, hevMap V11]
      change -(Polynomial.eval x (Q0.map (Int.castRingHom F))) +
        j0 * (2 * Polynomial.eval x (U11.map (Int.castRingHom F)) -
          Polynomial.eval x (V11.map (Int.castRingHom F))) -
        j0 ^ 2 * (x - 16) ^ 11 = _
      ring
    rw [heval, hroot, neg_zero]
  have hxZ : IsIntegral ℤ x := isIntegral_trans (R := ℤ) (A := A) x hxA
  have hyZ : IsIntegral ℤ y := by
    set B := Algebra.adjoin ℤ ({x} : Set F)
    have : Algebra.IsIntegral ℤ B :=
      Algebra.IsIntegral.adjoin (by rintro z rfl; exact hxZ)
    have hyB : IsIntegral B y := by
      set xB : B := ⟨x, Algebra.subset_adjoin rfl⟩
      set cB : B := xB ^ 3 - xB ^ 2 - 10 * xB - 20
      refine ⟨Polynomial.X ^ 2 + Polynomial.X - Polynomial.C cB, ?_, ?_⟩
      · have htail : (Polynomial.X - Polynomial.C cB : B[X]).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le
            (by rw [Polynomial.natDegree_C]; exact zero_le_one))
        rw [Polynomial.Monic, add_sub_assoc, Polynomial.leadingCoeff_add_of_degree_lt']
        · simp
        · exact (Polynomial.degree_le_natDegree.trans
            (WithBot.coe_le_coe.mpr htail)).trans_lt
            (by rw [Polynomial.degree_X_pow]; decide)
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C]
        simp only [cB, map_sub, map_pow, map_mul, map_ofNat]
        change y ^ 2 + y - (x ^ 3 - x ^ 2 - 10 * x - 20) = 0
        linear_combination hcurve
    exact isIntegral_trans (R := ℤ) (A := B) y hyB
  exact ⟨hxZ, hyZ⟩

private lemma valuation_intCast_le_one {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (n : ℤ) :
    v (n : F) ≤ 1 := by
  have hnat : ∀ k : ℕ, v (k : F) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (v.map_add _ _).trans (max_le ih (by simp))
  rcases Int.natAbs_eq n with h | h
  · rw [h, Int.cast_natCast]; exact hnat n.natAbs
  · rw [h, Int.cast_neg, Valuation.map_neg, Int.cast_natCast]; exact hnat n.natAbs

private lemma valuation_le_one_of_monic_root {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {P : F[X]} {x : F}
    (hlc : v P.leadingCoeff = 1) (hcoeff : ∀ k < P.natDegree, v (P.coeff k) ≤ 1)
    (hroot : P.eval x = 0) : v x ≤ 1 := by
  by_contra hgt
  have hvx : 1 < v x := lt_of_not_ge hgt
  set n := P.natDegree
  have hsum : P.coeff n * x ^ n + ∑ k ∈ Finset.range n, P.coeff k * x ^ k = 0 := by
    rw [add_comm, ← Finset.sum_range_succ, ← Polynomial.eval_eq_sum_range, hroot]
  have heq : P.coeff n * x ^ n = -(∑ k ∈ Finset.range n, P.coeff k * x ^ k) :=
    eq_neg_of_add_eq_zero_left hsum
  have hlhs : v (P.coeff n * x ^ n) = v x ^ n := by
    rw [map_mul, map_pow, show P.coeff n = P.leadingCoeff from rfl, hlc, one_mul]
  have hlt_each : ∀ k ∈ Finset.range n, v (P.coeff k * x ^ k) < v x ^ n := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    calc v (P.coeff k * x ^ k)
        = v (P.coeff k) * v x ^ k := by rw [map_mul, map_pow]
      _ ≤ 1 * v x ^ k := mul_le_mul_of_nonneg_right (hcoeff k hkn) zero_le
      _ = v x ^ k := one_mul _
      _ < v x ^ n := pow_lt_pow_right₀ hvx hkn
  have hsum_lt : ∀ s : Finset ℕ, (∀ k ∈ s, v (P.coeff k * x ^ k) < v x ^ n) →
      v (∑ k ∈ s, P.coeff k * x ^ k) < v x ^ n := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      simpa using pow_pos (zero_lt_one.trans hvx) n
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact (v.map_add _ _).trans_lt (max_lt (hs a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)))
  have hrhs := hsum_lt (Finset.range n) hlt_each
  rw [heq, Valuation.map_neg] at hlhs
  exact hlhs.not_lt hrhs

/-- **Universal integrality (valuation form)**: for any nonarchimedean valuation `v` on any
field `F`, if `(x, y)` lies on `11a1` with `x ≠ 16` and `v (J₁ x y) ≤ 1`, then `v x ≤ 1` and
`v y ≤ 1`. -/
theorem valuation_XY_le_one_of_J1 {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {x y : F}
    (hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) (hx : x ≠ 16)
    (hj : v (J1 x y) ≤ 1) : v x ≤ 1 ∧ v y ≤ 1 := by
  set j0 := J1 x y
  have hv_int := valuation_intCast_le_one v
  have hv_coeff_map : ∀ (P : ℤ[X]) (k : ℕ), v ((P.map (Int.castRingHom F)).coeff k) ≤ 1 := by
    intro P k
    rw [Polynomial.coeff_map]
    exact hv_int _
  have hv_fiber : ∀ k, v ((fiberPoly j0).coeff k) ≤ 1 := by
    intro k
    have hX16 : ((Polynomial.X - Polynomial.C (16 : F)) ^ 11).coeff k =
        (((Polynomial.X - Polynomial.C (16 : ℤ)) ^ 11).map (Int.castRingHom F)).coeff k := by
      congr 2
      simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat,
        map_ofNat]
    simp only [fiberPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_ofNat_mul, hX16]
    have h1 : v ((Q0.map (Int.castRingHom F)).coeff k) ≤ 1 := hv_coeff_map Q0 k
    have h2 : v (j0 * (2 * (U11.map (Int.castRingHom F)).coeff k -
        (V11.map (Int.castRingHom F)).coeff k)) ≤ 1 := by
      rw [map_mul]
      refine mul_le_one' hj ?_
      refine (v.map_sub _ _).trans (max_le ?_ (hv_coeff_map V11 k))
      rw [map_mul]
      exact mul_le_one' (by simpa using hv_int 2) (hv_coeff_map U11 k)
    have h3 : v (j0 ^ 2 * (((Polynomial.X - Polynomial.C (16 : ℤ)) ^ 11).map
        (Int.castRingHom F)).coeff k) ≤ 1 := by
      rw [map_mul, map_pow]
      exact mul_le_one' (pow_le_one' hj 2) (hv_coeff_map _ k)
    exact (v.map_add _ _).trans (max_le ((v.map_sub _ _).trans (max_le h1 h2)) h3)
  have hvx : v x ≤ 1 :=
    valuation_le_one_of_monic_root v
      (by rw [leadingCoeff_fiberPoly, Valuation.map_neg, map_one])
      (fun k _ ↦ hv_fiber k)
      (isRoot_fiberPoly_of_J1_eq hcurve hx rfl)
  have hvy : v y ≤ 1 := by
    set c : F := x ^ 3 - x ^ 2 - 10 * x - 20
    have hvc : v c ≤ 1 := by
      have h1 : v (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hvx 3
      have h2 : v (x ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hvx 2
      have h3 : v (10 * x) ≤ 1 := by
        rw [map_mul]; exact mul_le_one' (by simpa using hv_int 10) hvx
      have h4 : v (20 : F) ≤ 1 := by simpa using hv_int 20
      exact (v.map_sub _ _).trans (max_le ((v.map_sub _ _).trans
        (max_le ((v.map_sub _ _).trans (max_le h1 h2)) h3)) h4)
    set Py : F[X] := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c
    have htail : (Polynomial.X - Polynomial.C c : F[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hdegPy : Py.natDegree = 2 := by
      rw [show Py = Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C c) by simp only [Py]; ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
    have hlcPy : Py.leadingCoeff = 1 := by
      rw [show Py = Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C c) by simp only [Py]; ring,
        Polynomial.leadingCoeff_add_of_degree_lt']
      · simp
      · exact (Polynomial.degree_le_natDegree.trans
          (WithBot.coe_le_coe.mpr htail)).trans_lt (by rw [Polynomial.degree_X_pow]; decide)
    refine valuation_le_one_of_monic_root v (by rw [hlcPy, map_one]) (fun k hk ↦ ?_) ?_
    · rw [hdegPy] at hk
      interval_cases k
      · simp [Py, hvc]
      · simp [Py]
    · simp only [Py, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, c]
      linear_combination hcurve
  exact ⟨hvx, hvy⟩

/-! ## Section 4: Fricke involution `w₁₁` acts on `11a1` as `P ↦ T₁₁ − P` -/

/-- The Fricke involution `w₁₁(τ) = −1/(11τ)` on `ℍ`. -/
noncomputable def w11 (τ : ℍ) : ℍ := frickeGL ℝ 11 • τ

theorem coe_w11 (τ : ℍ) : ((w11 τ : ℍ) : ℂ) = -1 / (11 * (τ : ℂ)) := by
  simpa [w11] using TauTrack.Heegner.coe_frickeGL_smul (N := 11) τ

theorem w11_w11 (τ : ℍ) : w11 (w11 τ) = τ := by
  apply UpperHalfPlane.ext
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [coe_w11, coe_w11]
  field_simp

private lemma w11_eq_S_smul_scaleGL (τ : ℍ) : w11 τ = S • (scaleGL 11 • τ) := by
  apply UpperHalfPlane.ext
  rw [coe_w11, UpperHalfPlane.modular_S_smul]
  simp only [coe_scaleGL_smul]
  norm_num
  ring

private lemma tendsto_scaleGL_atImInfty (n : ℕ) [NeZero n] :
    Tendsto (fun τ : ℍ ↦ scaleGL n • τ) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have him : ∀ τ : ℍ, (scaleGL n • τ).im = (n : ℝ) * τ.im := by
    intro τ
    show ((scaleGL n • τ : ℍ) : ℂ).im = (n : ℝ) * (τ : ℂ).im
    rw [coe_scaleGL_smul (d := n) τ]
    simp
  rw [Function.comp_def]
  simp_rw [him]
  exact tendsto_comap.const_mul_atTop hn

private lemma coe_ofComplex_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos hz]

/-- **Fricke transformation of the Eichler integral**:
`𝓔(w₁₁ τ) + 𝓔(τ) = −2πi ∫₀^{i∞} f(z) dz` for every `τ ∈ ℍ`. -/
theorem eich_w11_add_eich (τ : ℍ) :
    eich (w11 τ) + eich τ = -(2 * π * I * cuspIntegral eta11Form 𝟎 ∞) := by
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let φ : ℂ → ℂ := fun z ↦ (eich ∘ ofComplex) (-1 / (11 * z)) + (eich ∘ ofComplex) z
  have hφ_of : ∀ z ∈ U, φ z = eich (w11 (ofComplex z)) + eich (ofComplex z) := by
    intro z hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have h2 : ((w11 (ofComplex z) : ℍ) : ℂ) = -1 / (11 * z) := by rw [coe_w11, h1]
    simp only [φ, Function.comp_apply, ← h2, ofComplex_apply]
  have hE := UpperHalfPlane.mdifferentiable_iff.mp mdiff_eich
  have hφ_deriv : ∀ z ∈ U, HasDerivAt φ 0 z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [U, h] at hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have hw_coe : ((w11 (ofComplex z) : ℍ) : ℂ) = -1 / (11 * z) := by rw [coe_w11, h1]
    have hw_im : 0 < (-1 / (11 * z)).im := by
      rw [← hw_coe]
      exact (w11 (ofComplex z)).im_pos
    have hinv : HasDerivAt (fun s : ℂ ↦ -1 / (11 * s)) (1 / (11 * z ^ 2)) z := by
      have h11 : (11 : ℂ) ≠ 0 := by norm_num
      have hmul : HasDerivAt (fun s : ℂ ↦ (11 : ℂ) * s) 11 z := by
        simpa using (hasDerivAt_id z).const_mul (11 : ℂ)
      refine ((hasDerivAt_const z (-1 : ℂ)).div hmul (mul_ne_zero h11 hz0)).congr_deriv ?_
      field_simp
      ring
    have hEw : HasDerivAt (eich ∘ ofComplex) (2 * π * I * eta11Form (w11 (ofComplex z)))
        (-1 / (11 * z)) := by
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hw_im)).hasDerivAt
      have he1 := deriv_comp_ofComplex eich (w11 (ofComplex z))
      rw [hw_coe, D_eich] at he1
      rwa [he1] at hdiff
    have hEz : HasDerivAt (eich ∘ ofComplex) (2 * π * I * eta11Form (ofComplex z)) z := by
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
      have he1 := deriv_comp_ofComplex eich (ofComplex z)
      rw [h1, D_eich] at he1
      rwa [he1] at hdiff
    refine ((hEw.comp z hinv).add hEz).congr_deriv ?_
    have hfr := gF_fricke (ofComplex z)
    have hg : eta11Form (w11 (ofComplex z)) = -(11 * z ^ 2) * eta11Form (ofComplex z) := by
      simpa [w11, h1] using hfr
    rw [hg]
    field_simp
    ring
  obtain ⟨c, hc⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz ↦ (hφ_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hφ_deriv z hz).deriv)
  have hconst : ∀ τ' : ℍ, eich (w11 τ') + eich τ' = c := by
    intro τ'
    have h := hc (τ' : ℂ) τ'.im_pos
    rw [hφ_of (τ' : ℂ) τ'.im_pos, ofComplex_apply] at h
    exact h
  have hlim : Tendsto (fun τ' : ℍ ↦ eich (w11 τ') + eich τ') atImInfty
      (𝓝 (-(2 * π * I * cuspIntegral eta11Form 𝟎 ∞))) := by
    have hS : Tendsto (fun τ' : ℍ ↦ eich (w11 τ')) atImInfty
        (𝓝 (-(2 * π * I * cuspIntegral eta11Form 𝟎 ∞))) := by
      have h1 := (tendsto_eich_smul S).comp (tendsto_scaleGL_atImInfty 11)
      rw [period11_S, mul_neg] at h1
      exact h1.congr fun τ' ↦ by simp [Function.comp_apply, w11_eq_S_smul_scaleGL]
    simpa using hS.add tendsto_eich
  have hc_eq : c = -(2 * π * I * cuspIntegral eta11Form 𝟎 ∞) :=
    tendsto_nhds_unique (by simp [hconst]) hlim
  rw [hconst τ, hc_eq]

/-- The change of variables carrying `Lf.weierstrassCurve` to `curve11a2⁄ℂ`:
`(x, y) ↦ (x − 1/3, y + 1/2)`. -/
noncomputable def varChange11 : WeierstrassCurve.VariableChange ℂ :=
  ⟨1, -1 / 3, 0, 1 / 2⟩

private lemma g₂_g₃_Lf_val : Lf.g₂ = 124 / 3 ∧ Lf.g₃ = 2501 / 27 := by
  obtain ⟨Λ, -, h₂, h₃⟩ := exists_periodPair_E11C
  exact g₂_g₃_Lf h₂ h₃

lemma varChange11_smul_Lf : varChange11 • Lf.weierstrassCurve = curve11a2⁄ℂ := by
  obtain ⟨hg₂, hg₃⟩ := g₂_g₃_Lf_val
  ext <;>
    simp [varChange11, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, PeriodPair.weierstrassCurve_a₄,
      PeriodPair.weierstrassCurve_a₆, hg₂, hg₃] <;>
    norm_num

section ComplexGroup

open scoped Classical

/-- The complex exponential homomorphism `ℂ →+ 11a1(ℂ)` with kernel `2πi·Λ_f`, sending
`𝓔(τ) ↦ point11C τ`. -/
noncomputable def exp11 : ℂ →+ (curve11a2⁄ℂ).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
    varChange11_smul_Lf).toAddMonoidHom.comp
    ((Affine.Point.addEquivVariableChange Lf.weierstrassCurve
      varChange11).symm.toAddMonoidHom.comp Lf.weierstrassPointHom)

private lemma exp11_eq_some_iff {z x y : ℂ} (hns : (curve11a2⁄ℂ).toAffine.Nonsingular x y) :
    exp11 z = .some x y hns ↔ z ∉ Lf.lattice ∧ ℘[Lf] z = x - 1 / 3 ∧ ℘'[Lf] z / 2 = y + 1 / 2 := by
  have heq : exp11 z = .some x y hns ↔
      Lf.weierstrassPoint z =
        Affine.Point.addEquivVariableChange Lf.weierstrassCurve varChange11
          ((AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
            varChange11_smul_Lf).symm (.some x y hns)) := by
    simp only [exp11, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      PeriodPair.weierstrassPointHom_apply]
    constructor
    · intro h
      rw [← h, AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
    · intro h
      rw [h, AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
  rw [heq]
  have hcast :
      (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
        varChange11_smul_Lf).symm (.some x y hns) =
        .some x y (varChange11_smul_Lf.symm ▸ hns) := by
    rw [AddEquiv.cast_symm_apply]
    exact Affine.Point.cast_some varChange11_smul_Lf.symm hns
  rw [hcast, Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]
  by_cases hz : z ∈ Lf.lattice
  · rw [Lf.weierstrassPoint_of_mem hz]
    exact ⟨fun h ↦ absurd h.symm (Affine.Point.some_ne_zero _), fun h ↦ absurd hz h.1⟩
  · rw [Lf.weierstrassPoint_of_notMem hz, Affine.Point.some.injEq]
    simp only [varChange11, Units.val_one, one_pow, one_mul, zero_mul, add_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hz, by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- **`exp11 (eich τ) = point11C τ`** for every `τ ∈ ℍ`. -/
theorem exp11_eich (τ : ℍ) : exp11 (eich τ) = point11C τ := by
  obtain ⟨Λ, -, h₂, h₃⟩ := exists_periodPair_E11C
  rw [point11C_eq_some, exp11_eq_some_iff]
  refine ⟨eich_notMem_Lf h₂ h₃ τ, ?_, ?_⟩
  · rw [weierstrassP_Lf_eich h₂ h₃]; rfl
  · rw [derivWeierstrassP_Lf_eich h₂ h₃, Q, Y]
    ring

/-- The cusp `0` maps under `exp11` to `T₁₁ = (16, −61)`. -/
theorem exp11_neg_cusp_zero :
    exp11 (-(2 * π * I * cuspIntegral eta11Form 𝟎 ∞)) = T11 := by
  obtain ⟨Λ, -, h₂, h₃⟩ := exists_periodPair_E11C
  obtain ⟨hnot, hwp, _⟩ := cusp_zero_torsion h₂ h₃
  set κ₀ : ℂ := 2 * π * I * cuspIntegral eta11Form 𝟎 ∞
  have hnot' : -κ₀ ∉ Lf.lattice := fun h ↦ hnot (by simpa using neg_mem h)
  have hwp' : ℘[Lf] (-κ₀) = 47 / 3 := by rw [Lf.weierstrassP_neg, hwp]
  have hsq : ℘'[Lf] (-κ₀) ^ 2 = 121 ^ 2 := by
    have hde := Lf.derivWeierstrassP_sq (-κ₀) hnot'
    rw [g₂_g₃_Lf_val.1, g₂_g₃_Lf_val.2, hwp'] at hde
    linear_combination hde
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · -- Case `℘'(-κ₀) = 121`, giving `(16, 60)` — ruled out by `sturm12W` at `tauQ`.
    exfalso
    have hns60 : (curve11a2⁄ℂ).toAffine.Nonsingular 16 60 :=
      ElevenFive.nonsingular_E11 (by norm_num) (by norm_num)
    have hT60 : exp11 (-κ₀) = .some 16 60 hns60 := by
      rw [exp11_eq_some_iff]
      refine ⟨hnot', by rw [hwp']; norm_num, by rw [hpos]; norm_num⟩
    have hfrQ : point11C (w11 tauQ) = .some 16 60 hns60 - point11C tauQ := by
      rw [← exp11_eich, ← hT60, ← exp11_eich, ← map_sub]
      congr 1
      linear_combination eich_w11_add_eich tauQ
    have hXne : (16 : ℂ) ≠ X tauQ := by
      rw [X_tauQ]
      intro h
      have him := congrArg Complex.im h
      simp [s7_im] at him
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]
    have hsub : .some 16 60 hns60 - point11C tauQ =
        .some 16 60 hns60 + .some (X tauQ) ((curve11a2⁄ℂ).toAffine.negY (X tauQ) (Y tauQ))
          ((Affine.nonsingular_neg ..).mpr (nonsingular_XY tauQ)) := by
      rw [sub_eq_add_neg, point11C_eq_some, Affine.Point.neg_some]
    rw [hsub, Affine.Point.add_of_X_ne hXne, point11C_eq_some, Affine.Point.some.injEq] at hfrQ
    have hX_from_60 : X (w11 tauQ) =
        ((60 - (-Y tauQ - 1)) / (16 - X tauQ)) ^ 2 - 16 - X tauQ + 1 := by
      have h1 := hfrQ.1
      rw [Affine.addX, Affine.slope_of_X_ne hXne] at h1
      simp only [Affine.negY, E11_a₁, E11_a₂, E11_a₃, zero_mul, sub_zero] at h1
      linear_combination h1
    have hX_from_W : (X tauQ - 16) ^ 2 * X (w11 tauQ) =
        16 * X tauQ ^ 2 + 214 * X tauQ - 260 - 121 * Y tauQ := by
      have h12 := sturm12W_apply tauQ
      have hg := gF_ne_zero tauQ
      rw [w11, X_fricke]
      simp only [X, Y] at h12 ⊢
      field_simp
      linear_combination h12
    have hdiff : (121 : ℂ) * (2 * Y tauQ + 1) = 0 := by
      have hX16 : (16 : ℂ) - X tauQ ≠ 0 := sub_ne_zero.mpr hXne
      have hcurve := curve_identity tauQ
      have h1 : (X tauQ - 16) ^ 2 * X (w11 tauQ) =
          (61 + Y tauQ) ^ 2 + (-15 - X tauQ) * (X tauQ - 16) ^ 2 := by
        rw [hX_from_60]
        field_simp
        ring
      linear_combination (hX_from_W - h1) - hcurve
    have hY_ne : 2 * Y tauQ + 1 ≠ 0 := by
      rw [XY_tauQ.2]
      intro h
      have him := congrArg Complex.im h
      simp [s7_im] at him
    exact hY_ne ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))
  · -- Case `℘'(-κ₀) = -121`, giving `T₁₁ = (16, −61)`.
    rw [T11_eq_some, exp11_eq_some_iff]
    refine ⟨hnot', by rw [hwp']; norm_num, by rw [hneg]; norm_num⟩

/-- **Fricke action on `11a1(ℂ)`**: `point11C (w11 τ) = T₁₁ − point11C τ` for every `τ ∈ ℍ`. -/
theorem point11C_w11 (τ : ℍ) : point11C (w11 τ) = T11 - point11C τ := by
  rw [← exp11_eich, ← exp11_neg_cusp_zero, ← exp11_eich, ← map_sub]
  congr 1
  linear_combination eich_w11_add_eich τ

/-- No point of `ℍ` maps to the cusp `0` image `T₁₁ = (16, −61)`. -/
theorem point11C_ne_T11 (τ : ℍ) : point11C τ ≠ T11 := by
  intro h
  have h0 : point11C (w11 τ) = 0 := by rw [point11C_w11, h, sub_self]
  exact Affine.Point.some_ne_zero _ h0

/-- **`J₂(point11C τ) = j(11τ)`** for every `τ ∈ ℍ` with `X(w₁₁ τ) ≠ 16`. -/
theorem J2_XY_eq_j_eleven {τ : ℍ} (hXw : X (w11 τ) ≠ 16) :
    J2 (point11C τ) = TauCeti.ModularForm.j (scaleGL 11 • τ) := by
  rw [J2, ← point11C_w11, point11C_eq_some]
  dsimp only
  rw [J1_XY_eq_j hXw, w11_eq_S_smul_scaleGL, TauCeti.ModularForm.j_smul_SL2Z]

end ComplexGroup

/-! ## Section 5: Hecke Eichler-integral identity for `(S2)` -/

/-- The diagonal Hecke representative `!![ℓ, 0; 0, 1]` of determinant `ℓ`. -/
def heckeScaleMat (ℓ : ℕ) : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) :=
  ⟨!![(ℓ : ℤ), 0; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The upper-triangular Hecke representative `!![1, k; 0, ℓ]` of determinant `ℓ`. -/
def heckeUpperTriMat (ℓ : ℕ) (k : Fin ℓ) : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) :=
  ⟨!![1, (k : ℤ); 0, (ℓ : ℤ)], by simp [Matrix.det_fin_two_of]⟩

section HeckeSection

open scoped Classical

/-- The `ℓ + 1` Hecke coset representatives of determinant `ℓ`:
`{!![ℓ, 0; 0, 1]} ∪ {!![1, k; 0, ℓ] | k < ℓ}`. -/
noncomputable def heckeReps11 (ℓ : ℕ) : Finset (FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)) :=
  insert (heckeScaleMat ℓ) (Finset.univ.image (heckeUpperTriMat ℓ))

private lemma heckeScaleMat_notMem_image {ℓ : ℕ} (hℓ : 1 < ℓ) :
    heckeScaleMat ℓ ∉ Finset.univ.image (heckeUpperTriMat ℓ) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro k hk
  have h00 := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) ↦ M.val 0 0) hk
  simp [heckeScaleMat, heckeUpperTriMat] at h00
  omega

private lemma heckeUpperTriMat_injective (ℓ : ℕ) : Function.Injective (heckeUpperTriMat ℓ) := by
  intro a b h
  have h01 := congrArg (fun M : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) ↦ M.val 0 1) h
  simp only [heckeUpperTriMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Nat.cast_inj] at h01
  exact Fin.ext h01

/-- For a prime `ℓ`, `heckeReps11 ℓ` coincides with `FixedDetMatrices.primitiveReps (ℓ : ℤ)`. -/
theorem heckeReps11_eq_primitiveReps {ℓ : ℕ} (hℓ : ℓ.Prime) :
    heckeReps11 ℓ = FixedDetMatrices.primitiveReps (ℓ : ℤ) := by
  ext A
  simp only [heckeReps11, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    FixedDetMatrices.mem_primitiveReps]
  constructor
  · rintro (rfl | ⟨k, rfl⟩)
    · refine ⟨⟨rfl, by simp [heckeScaleMat, hℓ.pos], le_refl 0, by simp [heckeScaleMat]⟩, ?_⟩
      exact ⟨{ toFun := fun M ↦ M 1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }, rfl⟩
    · refine ⟨⟨rfl, zero_lt_one, Int.natCast_nonneg _, ?_⟩, ?_⟩
      · show |(k : ℤ)| < |(ℓ : ℤ)|
        rw [abs_of_nonneg (Int.natCast_nonneg k), abs_of_nonneg (Int.natCast_nonneg ℓ)]
        exact_mod_cast k.isLt
      · exact ⟨{ toFun := fun M ↦ M 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
          rfl⟩
  · rintro ⟨⟨h10, h00, h01, h11⟩, _⟩
    have hprod : A.val 0 0 * A.val 1 1 = (ℓ : ℤ) := by
      have h := A.property
      rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at h
      exact h
    have h11pos : 0 < A.val 1 1 :=
      pos_of_mul_pos_right (hprod.symm ▸ Nat.cast_pos.mpr hℓ.pos) h00.le
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h00.le
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h11pos.le
    have had : a * d = ℓ := by exact_mod_cast (by rwa [ha, hd] at hprod : (a : ℤ) * d = ℓ)
    rcases (Nat.dvd_prime hℓ).mp ⟨d, had.symm⟩ with ha1 | haℓ
    · subst ha1
      have hdℓ : d = ℓ := by nlinarith [hℓ.pos]
      rw [hdℓ] at hd
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le h01
      have hblt : b < ℓ := by
        rw [hb, hd, abs_of_nonneg (Int.natCast_nonneg ℓ)] at h11
        exact_mod_cast h11
      refine Or.inr ⟨⟨b, hblt⟩, Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [heckeUpperTriMat, ha, hb, h10, hd]
    · rw [haℓ] at had ha
      have hd1 : d = 1 := by nlinarith [hℓ.pos]
      subst hd1
      have hb0 : A.val 0 1 = 0 := by
        rw [hd] at h11; norm_num at h11; omega
      refine Or.inl (Subtype.ext ?_)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [heckeScaleMat, ha, hb0, h10, hd]

private lemma toGLReal_heckeScaleMat_smul {ℓ : ℕ} [NeZero ℓ] (hℓ : 0 < ℓ) (τ : ℍ) :
    FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne') (heckeScaleMat ℓ) • τ =
      scaleGL ℓ • τ := by
  apply UpperHalfPlane.ext
  have hdet : 0 < ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne')
      (heckeScaleMat ℓ)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hℓ
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet, coe_scaleGL_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
  simp [heckeScaleMat]

private lemma toGLReal_heckeUpperTriMat_smul {ℓ : ℕ} (hℓ : 0 < ℓ) (k : Fin ℓ) (τ : ℍ) :
    FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne') (heckeUpperTriMat ℓ k) • τ =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (HeckeRing.GL2.upperTriRep ℓ k) • τ := by
  apply UpperHalfPlane.ext
  have hdet : 0 < ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne')
      (heckeUpperTriMat ℓ k)).det : ℝ) := by
    rw [FixedDetMatrices.det_toGLReal]; exact_mod_cast hℓ
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet, HeckeRing.GL2.coe_upperTriRep_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
  simp [heckeUpperTriMat]

private lemma coe_heckeUpperTriMat_smul {ℓ : ℕ} (hℓ : 0 < ℓ) (k : Fin ℓ) (τ : ℍ) :
    ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne') (heckeUpperTriMat ℓ k) • τ : ℍ) : ℂ) =
      ((τ : ℂ) + (k : ℂ)) / (ℓ : ℂ) := by
  rw [toGLReal_heckeUpperTriMat_smul hℓ, HeckeRing.GL2.coe_upperTriRep_smul]

/-- Pointwise Hecke eigenform identity for `eta11Form` at a prime `ℓ ≠ 11`:
`ℓ · g(ℓτ) + ∑_{k < ℓ} ℓ⁻¹ · g((τ + k)/ℓ) = a_ℓ · g(τ)`. -/
private lemma eta11Form_hecke_pointwise {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hℓ11 : ℓ ≠ 11) (τ : ℍ) :
    (ℓ : ℂ) * eta11Form (scaleGL ℓ • τ) +
      ∑ k : Fin ℓ, (ℓ : ℂ)⁻¹ *
        eta11Form (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
          (heckeUpperTriMat ℓ k) • τ) =
      (newform11 ℓ : ℂ) * eta11Form τ := by
  have hcop : Nat.Coprime ℓ 11 :=
    (Nat.Prime.coprime_iff_not_dvd hℓ).mpr fun hd ↦
      hℓ11 ((Nat.prime_dvd_prime_iff_eq hℓ (by norm_num)).mp hd)
  have heig := congrFun (congrArg DFunLike.coe (hecke11_eta11Form hℓ.ne_zero)) τ
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coeff11, newform11_spec] at heig
  rw [← heig]
  have h1 : hecke11 ℓ eta11Form τ =
      ((HeckeRing.GL2.heckeRingHomCuspCharSpace 2 (1 : (ZMod 11)ˣ →* ℂˣ)
        (HeckeRing.GL2.heckeTGeneratorGamma0 11 ℓ)
        ((cuspFormCharSpaceOneEquiv 11 2).symm eta11Form) :
          CuspForm ((Gamma1 11).map (mapGL ℝ)) 2) : ℍ → ℂ) τ := by
    simp only [hecke11, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      HeckeRing.GL2.heckeTCompositeGamma0_prime 11 hℓ]
    exact congrFun (coe_cuspFormCharSpaceOneEquiv_apply _) τ
  rw [h1, HeckeRing.GL2.heckeTGeneratorGamma0_eq_single 11 hℓ.pos,
    HeckeRing.GL2.heckeRingHomCuspCharSpace_apply,
    HeckeRing.GL2.twistedHeckeSlashCuspFormCharLinearMap_single, one_smul]
  have h2 := congrFun (HeckeRing.GL2.coe_twistedHeckeSlashCuspFormCharEnd 2
    (1 : (ZMod 11)ˣ →* ℂˣ) (HeckeRing.GL2.diagCosetGamma0 11 ![1, ℓ] fun _ ↦
      Nat.coprime_one_left 11) ((cuspFormCharSpaceOneEquiv 11 2).symm eta11Form)) τ
  rw [h2]
  set f₁ : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2 :=
    ((cuspFormCharSpaceOneEquiv 11 2).symm eta11Form).val
  have hf₁ : ⇑f₁ = ⇑eta11Form := by
    simp [f₁]
  have hmem : ⇑f₁ ∈ TauCeti.functionCharSpace 2 (1 : (ZMod 11)ˣ →* ℂˣ) :=
    (TauCeti.mem_functionCharSpace_iff 2 _ _).mpr
      ((TauCeti.mem_cuspFormCharSpace_iff_nebentypus 2 _ _).mp
        ((cuspFormCharSpaceOneEquiv 11 2).symm eta11Form).property)
  have hsum := congrFun (HeckeRing.GL2.twistedHeckeSlashSum_diagCosetGamma0_of_prime 2
    (1 : (ZMod 11)ˣ →* ℂˣ) hℓ hcop hmem) τ
  rw [hsum, Pi.add_apply, Pi.smul_apply, MonoidHom.one_apply, Units.val_one, one_smul, hf₁,
    HeckeRing.GL2.heckeSlashUpperTri_apply, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [HeckeRing.GL2.slash_upperTriRep_apply, toGLReal_heckeUpperTriMat_smul hℓ.pos]
  · rw [ModularForm.rat_slash_apply_of_det_pos 2 (HeckeRing.GL2.det_scaleRep_pos ℓ)]
    have hmat : (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (HeckeRing.GL2.scaleRep ℓ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(ℓ : ℝ), 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [HeckeRing.GL2.coe_scaleRep ℓ hℓ.pos]
    have hdet : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (HeckeRing.GL2.scaleRep ℓ)).det : ℝ) = (ℓ : ℝ) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hmat, Matrix.det_fin_two_of]
      ring
    have hden : denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (HeckeRing.GL2.scaleRep ℓ)) τ = 1 := by
      simp [UpperHalfPlane.denom, HeckeRing.GL2.coe_scaleRep ℓ hℓ.pos]
    have hsm : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (HeckeRing.GL2.scaleRep ℓ) • τ = scaleGL ℓ • τ := by
      apply UpperHalfPlane.ext
      have hdetp : 0 < ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
          (HeckeRing.GL2.scaleRep ℓ)).det : ℝ) := by
        rw [hdet]; exact_mod_cast hℓ.pos
      rw [UpperHalfPlane.coe_smul_of_det_pos hdetp, coe_scaleGL_smul]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, HeckeRing.GL2.coe_scaleRep ℓ hℓ.pos]
    rw [hdet, hden, hsm, abs_of_nonneg (Nat.cast_nonneg ℓ), Complex.ofReal_natCast]
    norm_num
    ring

private lemma tendsto_heckeUpperTriMat_atImInfty {ℓ : ℕ} (hℓ : 0 < ℓ) (k : Fin ℓ) :
    Tendsto (fun τ : ℍ ↦
      FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne') (heckeUpperTriMat ℓ k) • τ)
      atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have hℓr : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have him : ∀ τ : ℍ,
      (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne') (heckeUpperTriMat ℓ k) • τ).im =
        τ.im / (ℓ : ℝ) := by
    intro τ
    show ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne')
      (heckeUpperTriMat ℓ k) • τ : ℍ) : ℂ).im = (τ : ℂ).im / (ℓ : ℝ)
    rw [coe_heckeUpperTriMat_smul hℓ k τ, show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) from by norm_cast,
      Complex.div_ofReal_im]
    simp
  rw [Function.comp_def]
  simp_rw [him]
  exact tendsto_comap.atTop_div_const hℓr

/-- **Hecke Eichler-integral identity** over `heckeReps11 ℓ` for every prime `ℓ ≠ 11`:
`∑ A ∈ heckeReps11 ℓ, eich (toGLReal _ A • τ) = newform11 ℓ * eich τ`. -/
theorem sum_eich_heckeReps11 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ11 : ℓ ≠ 11) (τ : ℍ) :
    ∑ A ∈ heckeReps11 ℓ,
        eich (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ) =
      (newform11 ℓ : ℂ) * eich τ := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hsum_split : ∀ τ' : ℍ,
      ∑ A ∈ heckeReps11 ℓ,
          eich (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ') =
        eich (scaleGL ℓ • τ') + ∑ k : Fin ℓ,
          eich (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
            (heckeUpperTriMat ℓ k) • τ') := by
    intro τ'
    rw [heckeReps11, Finset.sum_insert (heckeScaleMat_notMem_image hℓ.one_lt),
      Finset.sum_image (fun a _ b _ h ↦ heckeUpperTriMat_injective ℓ h),
      toGLReal_heckeScaleMat_smul hℓ.pos]
  rw [hsum_split τ]
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let ψ : ℂ → ℂ := fun z ↦
    (eich ∘ ofComplex) ((ℓ : ℂ) * z) +
      (∑ k : Fin ℓ, (eich ∘ ofComplex) ((z + (k : ℂ)) / (ℓ : ℂ))) -
      (newform11 ℓ : ℂ) * (eich ∘ ofComplex) z
  have hψ_of : ∀ z ∈ U,
      ψ z = eich (scaleGL ℓ • ofComplex z) +
        (∑ k : Fin ℓ, eich (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
          (heckeUpperTriMat ℓ k) • ofComplex z)) -
        (newform11 ℓ : ℂ) * eich (ofComplex z) := by
    intro z hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have hsc : ((scaleGL ℓ • ofComplex z : ℍ) : ℂ) = (ℓ : ℂ) * z := by
      rw [coe_scaleGL_smul, h1]
    have hut : ∀ k : Fin ℓ,
        ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
          (heckeUpperTriMat ℓ k) • ofComplex z : ℍ) : ℂ) = (z + (k : ℂ)) / (ℓ : ℂ) := fun k ↦ by
      rw [coe_heckeUpperTriMat_smul hℓ.pos, h1]
    simp only [ψ, Function.comp_apply, ← hsc, ← hut, ofComplex_apply]
  have hE := UpperHalfPlane.mdifferentiable_iff.mp mdiff_eich
  have hψ_deriv : ∀ z ∈ U, HasDerivAt ψ 0 z := by
    intro z hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have hsc_coe : ((scaleGL ℓ • ofComplex z : ℍ) : ℂ) = (ℓ : ℂ) * z := by
      rw [coe_scaleGL_smul, h1]
    have hsc_im : 0 < ((ℓ : ℂ) * z).im := by
      rw [← hsc_coe]; exact (scaleGL ℓ • ofComplex z).im_pos
    have hd_sc : HasDerivAt (fun s ↦ (eich ∘ ofComplex) ((ℓ : ℂ) * s))
        (2 * π * I * ((ℓ : ℂ) * eta11Form (scaleGL ℓ • ofComplex z))) z := by
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hsc_im)).hasDerivAt
      have he := deriv_comp_ofComplex eich (scaleGL ℓ • ofComplex z)
      rw [hsc_coe, D_eich] at he
      rw [he] at hdiff
      have hm : HasDerivAt (fun s : ℂ ↦ (ℓ : ℂ) * s) (ℓ : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (ℓ : ℂ)
      refine (hdiff.comp z hm).congr_deriv ?_
      ring
    have hd_ut : ∀ k : Fin ℓ,
        HasDerivAt (fun s ↦ (eich ∘ ofComplex) ((s + (k : ℂ)) / (ℓ : ℂ)))
          (2 * π * I * ((ℓ : ℂ)⁻¹ *
            eta11Form (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
              (heckeUpperTriMat ℓ k) • ofComplex z))) z := by
      intro k
      have hk_coe :
          ((FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
            (heckeUpperTriMat ℓ k) • ofComplex z : ℍ) : ℂ) = (z + (k : ℂ)) / (ℓ : ℂ) := by
        rw [coe_heckeUpperTriMat_smul hℓ.pos, h1]
      have hk_im : 0 < ((z + (k : ℂ)) / (ℓ : ℂ)).im := by
        rw [← hk_coe]
        exact (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
          (heckeUpperTriMat ℓ k) • ofComplex z).im_pos
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hk_im)).hasDerivAt
      have he := deriv_comp_ofComplex eich
        (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
          (heckeUpperTriMat ℓ k) • ofComplex z)
      rw [hk_coe, D_eich] at he
      rw [he] at hdiff
      have ha : HasDerivAt (fun s : ℂ ↦ (s + (k : ℂ)) / (ℓ : ℂ)) (ℓ : ℂ)⁻¹ z := by
        simpa [one_div] using ((hasDerivAt_id z).add_const (k : ℂ)).div_const (ℓ : ℂ)
      refine (hdiff.comp z ha).congr_deriv ?_
      ring
    have hd_z : HasDerivAt (fun s ↦ (newform11 ℓ : ℂ) * (eich ∘ ofComplex) s)
        (2 * π * I * ((newform11 ℓ : ℂ) * eta11Form (ofComplex z))) z := by
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
      have he := deriv_comp_ofComplex eich (ofComplex z)
      rw [h1, D_eich] at he
      rw [he] at hdiff
      refine (hdiff.const_mul (newform11 ℓ : ℂ)).congr_deriv ?_
      ring
    have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hd_ut k
    refine ((hd_sc.add hd_sum).sub hd_z).congr_deriv ?_
    have hpt := eta11Form_hecke_pointwise hℓ hℓ11 (ofComplex z)
    rw [← Finset.mul_sum, ← mul_add, hpt, sub_self]
  obtain ⟨c, hc⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz ↦ (hψ_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hψ_deriv z hz).deriv)
  have hconst : ∀ τ' : ℍ,
      eich (scaleGL ℓ • τ') +
        (∑ k : Fin ℓ, eich (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
          (heckeUpperTriMat ℓ k) • τ')) -
        (newform11 ℓ : ℂ) * eich τ' = c := by
    intro τ'
    have h := hc (τ' : ℂ) τ'.im_pos
    rw [hψ_of (τ' : ℂ) τ'.im_pos, ofComplex_apply] at h
    exact h
  have hlim : Tendsto (fun τ' : ℍ ↦
      eich (scaleGL ℓ • τ') +
        (∑ k : Fin ℓ, eich (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
          (heckeUpperTriMat ℓ k) • τ')) -
        (newform11 ℓ : ℂ) * eich τ') atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun τ' : ℍ ↦ eich (scaleGL ℓ • τ')) atImInfty (𝓝 0) :=
      tendsto_eich.comp (tendsto_scaleGL_atImInfty ℓ)
    have h2 : ∀ s : Finset (Fin ℓ), Tendsto (fun τ' : ℍ ↦ ∑ k ∈ s,
        eich (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero)
          (heckeUpperTriMat ℓ k) • τ')) atImInfty (𝓝 0) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (tendsto_eich.comp (tendsto_heckeUpperTriMat_atImInfty hℓ.pos a)).add ih
    have h3 : Tendsto (fun τ' : ℍ ↦ (newform11 ℓ : ℂ) * eich τ') atImInfty (𝓝 0) := by
      simpa using tendsto_eich.const_mul (newform11 ℓ : ℂ)
    simpa using (h1.add (h2 Finset.univ)).sub h3
  have hc0 : c = 0 :=
    tendsto_nhds_unique (by simp [hconst]) hlim
  exact sub_eq_zero.mp ((hconst τ).trans hc0)

/-- **Hecke Eichler-integral identity** over `FixedDetMatrices.primitiveReps (ℓ : ℤ)` for every
prime `ℓ ≠ 11`. -/
theorem sum_eich_primitiveReps {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ11 : ℓ ≠ 11) (τ : ℍ) :
    ∑ A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ),
        eich (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ) =
      (newform11 ℓ : ℂ) * eich τ := by
  rw [← heckeReps11_eq_primitiveReps hℓ]
  exact sum_eich_heckeReps11 hℓ hℓ11 τ

/-- **Hecke action on `11a1(ℂ)`** over `heckeReps11 ℓ` for every prime `ℓ ≠ 11`:
`∑ A ∈ heckeReps11 ℓ, point11C (toGLReal _ A • τ) = newform11 ℓ • point11C τ`. -/
theorem sum_point11C_heckeReps11 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ11 : ℓ ≠ 11) (τ : ℍ) :
    ∑ A ∈ heckeReps11 ℓ,
        point11C (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ) =
      newform11 ℓ • point11C τ := by
  have h := congrArg exp11 (sum_eich_heckeReps11 hℓ hℓ11 τ)
  rw [map_sum, ← zsmul_eq_mul, map_zsmul] at h
  simpa only [exp11_eich] using h

/-- **Hecke action on `11a1(ℂ)`** over `FixedDetMatrices.primitiveReps (ℓ : ℤ)` for every prime
`ℓ ≠ 11`. -/
theorem sum_point11C_primitiveReps {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ11 : ℓ ≠ 11) (τ : ℍ) :
    ∑ A ∈ FixedDetMatrices.primitiveReps (ℓ : ℤ),
        point11C (FixedDetMatrices.toGLReal (by exact_mod_cast hℓ.ne_zero) A • τ) =
      newform11 ℓ • point11C τ := by
  rw [← heckeReps11_eq_primitiveReps hℓ]
  exact sum_point11C_heckeReps11 hℓ hℓ11 τ

end HeckeSection

/-! ## Section 6: Complex conjugation of `X, Y` and `point11C` -/

/-- Reflection in the imaginary axis `τ ↦ −conj τ` on `ℍ`. -/
def negConj (τ : ℍ) : ℍ :=
  ⟨-starRingEnd ℂ (τ : ℂ), by simp [τ.im_pos]⟩

theorem coe_negConj (τ : ℍ) : ((negConj τ : ℍ) : ℂ) = -starRingEnd ℂ (τ : ℂ) :=
  rfl

theorem negConj_eq_J_smul (τ : ℍ) : negConj τ = J • τ := by
  apply UpperHalfPlane.ext
  rw [coe_negConj, coe_J_smul]

theorem negConj_negConj (τ : ℍ) : negConj (negConj τ) = τ := by
  apply UpperHalfPlane.ext
  simp [coe_negConj]

private lemma modularForm_negConj_of_real_qExpansion {k : ℤ} (f : ModularForm Γ₁₁ k)
    (hreal : ∀ m : ℕ, starRingEnd ℂ ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (τ : ℍ) : f (negConj τ) = starRingEnd ℂ (f τ) := by
  have hq : Function.Periodic.qParam 1 ((negConj τ : ℍ) : ℂ) =
      starRingEnd ℂ (Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, coe_negConj, ← Complex.exp_conj]
    simp [map_ofNat]
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Γ₁₁
  have h₁ := UpperHalfPlane.hasSum_qExpansion one_pos hper (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f) (negConj τ)
  have h₂ := Complex.hasSum_conj'.2 (UpperHalfPlane.hasSum_qExpansion one_pos hper
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) τ)
  rw [hq] at h₁
  simp only [smul_eq_mul, map_mul, map_pow, hreal] at h₂
  exact h₁.unique h₂

private lemma gF_negConj (τ : ℍ) : gF (negConj τ) = starRingEnd ℂ (gF τ) := by
  refine modularForm_negConj_of_real_qExpansion gF (fun m ↦ ?_) τ
  rw [← map_gZ, PowerSeries.coeff_map, eq_intCast, map_intCast]

private lemma F4_negConj (τ : ℍ) : F4 (negConj τ) = starRingEnd ℂ (F4 τ) := by
  refine modularForm_negConj_of_real_qExpansion F4 (fun m ↦ ?_) τ
  have h := congrArg (PowerSeries.coeff m) map_FZ
  have hmul : ((12000 : PowerSeries ℂ) * qExpansion 1 F4).coeff m =
      (12000 : ℂ) * (qExpansion 1 F4).coeff m := by
    rw [show (12000 : PowerSeries ℂ) = PowerSeries.C 12000 from
      (map_ofNat PowerSeries.C 12000).symm, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_map, eq_intCast, hmul] at h
  have h' : (qExpansion 1 F4).coeff m = ((FZ.coeff m : ℤ) : ℂ) / 12000 :=
    eq_div_of_mul_eq (by norm_num) (by linear_combination -h)
  rw [h', map_div₀, map_intCast, map_ofNat]

private lemma G8_negConj (τ : ℍ) : G8 (negConj τ) = starRingEnd ℂ (G8 τ) := by
  refine modularForm_negConj_of_real_qExpansion G8 (fun m ↦ ?_) τ
  have hG : PowerSeries.map (Int.castRingHom ℂ) GZ = 12000 * qExpansion 1 G8 := by
    rw [GZ, map_sub, map_mul, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
      map_FZ, map_gZ, qExpansion_G8, map_ofNat,
      show (12000 : PowerSeries ℂ) = PowerSeries.C 12000 from
        (map_ofNat PowerSeries.C 12000).symm,
      Szpiro.Cartier.theta_C_mul, Szpiro.EichlerShimura.cartier_theta_eq,
      Szpiro.EichlerShimura.cartier_theta_eq, PowerSeries.smul_eq_C_mul, map_ofNat PowerSeries.C 2]
    ring
  have h := congrArg (PowerSeries.coeff m) hG
  have hmul : ((12000 : PowerSeries ℂ) * qExpansion 1 G8).coeff m =
      (12000 : ℂ) * (qExpansion 1 G8).coeff m := by
    rw [show (12000 : PowerSeries ℂ) = PowerSeries.C 12000 from
      (map_ofNat PowerSeries.C 12000).symm, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_map, eq_intCast, hmul] at h
  have h' : (qExpansion 1 G8).coeff m = ((GZ.coeff m : ℤ) : ℂ) / 12000 :=
    eq_div_of_mul_eq (by norm_num) (by linear_combination -h)
  rw [h', map_div₀, map_intCast, map_ofNat]

/-- **`X(-conj τ) = conj (X τ)`**. -/
theorem X_negConj (τ : ℍ) : X (negConj τ) = starRingEnd ℂ (X τ) := by
  simp only [X, F4_negConj, gF_negConj, map_div₀, map_pow]

/-- **`Y(-conj τ) = conj (Y τ)`**. -/
theorem Y_negConj (τ : ℍ) : Y (negConj τ) = starRingEnd ℂ (Y τ) := by
  simp only [Y, G8_negConj, gF_negConj, map_div₀, map_sub, map_pow, map_one, map_ofNat]

theorem X_J_smul (τ : ℍ) : X (J • τ) = starRingEnd ℂ (X τ) := by
  rw [← negConj_eq_J_smul, X_negConj]

theorem Y_J_smul (τ : ℍ) : Y (J • τ) = starRingEnd ℂ (Y τ) := by
  rw [← negConj_eq_J_smul, Y_negConj]

/-- **`point11C (-conj τ) = conj (point11C τ)`** (with `Complex.conjAe.toAlgHom : ℂ →ₐ[ℝ] ℂ`). -/
theorem point11C_negConj (τ : ℍ) :
    point11C (negConj τ) =
      Affine.Point.map (W' := curve11a2.toAffine) Complex.conjAe.toAlgHom (point11C τ) := by
  simp only [point11C_eq_some, Affine.Point.map_some, Affine.Point.some.injEq, X_negConj, Y_negConj]
  exact ⟨rfl, rfl⟩

/-- The same statement with `RingHom.toIntAlgHom (starRingEnd ℂ) : ℂ →ₐ[ℤ] ℂ`. -/
theorem point11C_negConj_int (τ : ℍ) :
    point11C (negConj τ) =
      Affine.Point.map (W' := curve11a2.toAffine)
        (RingHom.toIntAlgHom (starRingEnd ℂ)) (point11C τ) := by
  simp only [point11C_eq_some, Affine.Point.map_some, Affine.Point.some.injEq, X_negConj, Y_negConj]
  exact ⟨rfl, rfl⟩

theorem point11C_J_smul (τ : ℍ) :
    point11C (J • τ) =
      Affine.Point.map (W' := curve11a2.toAffine) Complex.conjAe.toAlgHom (point11C τ) := by
  rw [← negConj_eq_J_smul, point11C_negConj]

end TauTrack.Heegner.Level11JMap
