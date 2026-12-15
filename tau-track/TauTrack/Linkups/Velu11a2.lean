import TauTrack.Szpiro.Differential11
import TauTrack.Szpiro.KernelPoint11
import TauTrack.S52.BSD11Three
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.WorkedExamples

/-!
# Vélu's 5-isogeny `11a1 → 11a2`

**Labels.** Cremona's labels are used throughout. `E₁ = 11a1 = X₀(11)` is TauCeti's `curve11a2`
(S52's `W1`), `y² + y = x³ − x² − 10x − 20`; `E₂ = 11a2` (LMFDB 11.a1) is TauCeti's `curve11a1`
(`TateAlgorithm/WorkedExamples.lean`), `y² + y = x³ − x² − 7820x − 263580`, of discriminant `−11`.

**Theorem** (Vélu 1971). The rational point `P = (5, 5)` of `E₁` has order 5:
`2P = (16, −61)`, `3P = (16, 60)`, `4P = (5, −6) = −P`. Vélu's formulas for `Φ = ⟨P⟩` are

* `X = N(x)/D(x)²`, `D = (x − 5)(x − 16) = x² − 21x + 80`,
  `N = x⁵ − 42x⁴ + 2163x³ − 30420x² + 170498x − 324599`;
* `Y = M(x, y)/D(x)³`, `M = yx⁶ − 63yx⁵ + (y − 781)x⁴ + (1977y + 10659)x³ + (7626y − 58707)x²`
  `+ (11654y + 207427)x + 6682y − 252659`,

and `(X, Y)` satisfies `Y² + Y = X³ − X² − 7820X − 263580`, the equation of `E₂`. Hence:

* `veluCurve_Φ11a2`: **`E₁/Φ` is `E₂`** on the nose;
* `phi11a2 : Isogeny W1 W2`, `degree_phi11a2`: the 5-isogeny `φ : E₁ → E₂` with kernel `Φ`;
* `pullbackDifferential_phi11a2`: `φ^*ω₂ = ω₁` (Vélu's normalisation), since
  `dX/dx = (x³ − 59x² − 211x − 257)(x³ − 4x² − 24x − 26)/((x − 5)³(x − 16)³)` and
  `2Y + 1 = (2y + 1)·dX/dx` as rational functions;
* `pointMap_phi11a2_eq_zero_iff`: `ker φ ∩ E₁(ℚ) = Φ`; hence `φ(E₁(ℚ)) = 0`.

The rational maps are those of PARI's `ellisogeny(E₁, [5, 5])`; every identity is checked in Lean.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
open TauCeti.WorkedExamples (curve11a1 curve11a2 curve11a3)

namespace TauTrack.Linkups.Velu11a2

open TauTrack.S52

/-- Cremona's 11a2 (TauCeti's `curve11a1`, LMFDB 11.a1) over `ℚ`, as an affine curve. -/
noncomputable abbrev W2 : Affine ℚ := (curve11a1.baseChange ℚ).toAffine

/-! ### The five points of `Φ = ⟨(5, 5)⟩` on `11a1 : y² + y = x³ − x² − 10x − 20` -/

theorem equation_W1_iff (x y : ℚ) :
    (W1⁄ℚ).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 := by
  show (curve11a2.map (algebraMap ℤ ℚ)).toAffine.Equation x y ↔ _
  rw [Affine.equation_iff]
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

theorem nonsingular_W1 {x y : ℚ} (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20) :
    (W1⁄ℚ).toAffine.Nonsingular x y :=
  Affine.equation_iff_nonsingular.1 ((equation_W1_iff x y).2 h)

theorem negY_W1 (x y : ℚ) : (W1⁄ℚ).toAffine.negY x y = -y - 1 := by
  show (curve11a2.map (algebraMap ℤ ℚ)).toAffine.negY x y = _
  simp [Affine.negY]

/-- `P = (5, 5)`, a point of order 5. -/
noncomputable def P : (W1⁄ℚ).toAffine.Point := .some 5 5 (nonsingular_W1 (by norm_num))

/-- `P' = (5, −6) = −P`. -/
noncomputable def P' : (W1⁄ℚ).toAffine.Point := .some 5 (-6) (nonsingular_W1 (by norm_num))

/-- `Q = (16, 60) = 3P`. -/
noncomputable def Q : (W1⁄ℚ).toAffine.Point := .some 16 60 (nonsingular_W1 (by norm_num))

/-- `Q' = (16, −61) = 2P = −Q`. -/
noncomputable def Q' : (W1⁄ℚ).toAffine.Point := .some 16 (-61) (nonsingular_W1 (by norm_num))

theorem neg_P : -P = P' := by
  rw [P, P', Point.neg_some]
  congr 1
  rw [negY_W1]
  norm_num

theorem neg_Q : -Q = Q' := by
  rw [Q, Q', Point.neg_some]
  congr 1
  rw [negY_W1]
  norm_num

/-- `P + P = Q'`: the tangent at `(5, 5)` has slope 5. -/
theorem P_add_P : P + P = Q' := by
  have hy : (5 : ℚ) ≠ (W1⁄ℚ).toAffine.negY 5 5 := by rw [negY_W1]; norm_num
  rw [P, Q', Point.add_self_of_Y_ne hy, Point.some.injEq]
  show (curve11a2.map (algebraMap ℤ ℚ)).toAffine.addX 5 5
      ((curve11a2.map (algebraMap ℤ ℚ)).toAffine.slope 5 5 5 5) = 16 ∧
    (curve11a2.map (algebraMap ℤ ℚ)).toAffine.addY 5 5 5
      ((curve11a2.map (algebraMap ℤ ℚ)).toAffine.slope 5 5 5 5) = -61
  constructor <;> norm_num [Affine.addX, Affine.addY, Affine.negAddY, Affine.slope, Affine.negY]

/-- `P + Q' = Q`: the chord through `(5, 5)` and `(16, −61)` has slope `−6`. -/
theorem P_add_Q' : P + Q' = Q := by
  have hx : (5 : ℚ) ≠ 16 := by norm_num
  rw [P, Q', Q, Point.add_of_X_ne hx, Point.some.injEq]
  show (curve11a2.map (algebraMap ℤ ℚ)).toAffine.addX 5 16
      ((curve11a2.map (algebraMap ℤ ℚ)).toAffine.slope 5 16 5 (-61)) = 16 ∧
    (curve11a2.map (algebraMap ℤ ℚ)).toAffine.addY 5 16 5
      ((curve11a2.map (algebraMap ℤ ℚ)).toAffine.slope 5 16 5 (-61)) = 60
  constructor <;> norm_num [Affine.addX, Affine.addY, Affine.negAddY, Affine.slope, Affine.negY]

theorem two_nsmul_P : 2 • P = Q' := by rw [two_nsmul, P_add_P]

theorem three_nsmul_P : 3 • P = Q := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul_P, one_nsmul, add_comm, P_add_Q']

theorem five_nsmul_P : 5 • P = 0 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, add_nsmul, three_nsmul_P, two_nsmul_P, ← neg_Q,
    add_neg_cancel]

theorem four_nsmul_P : 4 • P = P' := by
  rw [← neg_P, eq_neg_iff_add_eq_zero, ← succ_nsmul, five_nsmul_P]

theorem zsmul_P_eq_emod (k : ℤ) : k • P = (k % 5) • P := by
  conv_lhs => rw [← Int.emod_add_mul_ediv k 5]
  rw [add_zsmul, mul_comm, mul_zsmul, show ((5 : ℤ) • P) = 0 by exact_mod_cast five_nsmul_P,
    zsmul_zero, add_zero]

/-- **The kernel `Φ = ⟨P⟩ = {O, P, 2P, 3P, 4P}`** of Vélu's isogeny. -/
noncomputable def Φ11a2 : AddSubgroup (W1⁄ℚ).toAffine.Point := AddSubgroup.zmultiples P

theorem mem_Φ11a2 {R : (W1⁄ℚ).toAffine.Point} :
    R ∈ Φ11a2 ↔ R = 0 ∨ R = P ∨ R = P' ∨ R = Q ∨ R = Q' := by
  constructor
  · rintro ⟨k, rfl⟩
    have h0 := Int.emod_nonneg k (by norm_num : (5 : ℤ) ≠ 0)
    have h5 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 5)
    simp only [zsmul_P_eq_emod k]
    interval_cases (k % 5)
    · simp
    · simp
    · right; right; right; right; exact_mod_cast two_nsmul_P
    · right; right; right; left; exact_mod_cast three_nsmul_P
    · right; right; left; exact_mod_cast four_nsmul_P
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples P
    · exact ⟨4, by exact_mod_cast four_nsmul_P⟩
    · exact ⟨3, by exact_mod_cast three_nsmul_P⟩
    · exact ⟨2, by exact_mod_cast two_nsmul_P⟩

theorem coe_Φ11a2 : (Φ11a2 : Set (W1⁄ℚ).toAffine.Point) = {0, P, P', Q, Q'} := by
  ext R
  simp only [SetLike.mem_coe, mem_Φ11a2, Set.mem_insert_iff, Set.mem_singleton_iff]

instance : Finite Φ11a2 := Set.finite_coe_iff.2 (coe_Φ11a2 ▸ Set.toFinite _)

attribute [local instance] Fintype.ofFinite

theorem P_ne_zero : P ≠ 0 := Point.some_ne_zero _
theorem P'_ne_zero : P' ≠ 0 := Point.some_ne_zero _
theorem Q_ne_zero : Q ≠ 0 := Point.some_ne_zero _
theorem Q'_ne_zero : Q' ≠ 0 := Point.some_ne_zero _

open Classical in
/-- A sum over `Φ` is the sum of its five terms. -/
theorem sum_Φ11a2 {M : Type*} [AddCommMonoid M] (f : (W1⁄ℚ).toAffine.Point → M) :
    ∑ R : Φ11a2, f R = f 0 + f P + f P' + f Q + f Q' := by
  rw [← Finset.sum_subtype ({0, P, P', Q, Q'} : Finset _) (fun x => by simp [mem_Φ11a2])]
  rw [Finset.sum_insert (by simp [P_ne_zero.symm, P'_ne_zero.symm, Q_ne_zero.symm,
      Q'_ne_zero.symm]),
    Finset.sum_insert (by norm_num [P, P', Q, Q']), Finset.sum_insert (by norm_num [P', Q, Q']),
    Finset.sum_insert (by norm_num [Q, Q']), Finset.sum_singleton]
  simp only [add_assoc]

/-! ### Vélu's coordinates -/

local notation "𝐱" => W1.genericX
local notation "𝐲" => W1.genericY

/-- The equation of 11a1 at its generic point. -/
theorem generic_eq_W1 : 𝐲 ^ 2 + 𝐲 = 𝐱 ^ 3 - 𝐱 ^ 2 - 10 * 𝐱 - 20 := by
  have h := W1.equation_genericX_genericY
  rw [Affine.equation_iff] at h
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h
  linear_combination h

theorem genericX_W1_sub_ne_zero (c : ℚ) : 𝐱 - algebraMap ℚ W1.FunctionField c ≠ 0 :=
  sub_ne_zero.2 (genericX_ne_algebraMap W1 c)

theorem genericX_W1_sub_five_ne_zero : 𝐱 - 5 ≠ 0 := by
  simpa using genericX_W1_sub_ne_zero 5

theorem genericX_W1_sub_sixteen_ne_zero : 𝐱 - 16 ≠ 0 := by
  simpa using genericX_W1_sub_ne_zero 16

/-- The common denominator `D = (x − 5)(x − 16)`. -/
noncomputable def velD : W1.FunctionField := (𝐱 - 5) * (𝐱 - 16)

/-- The numerator of Vélu's `X`. -/
noncomputable def velNX : W1.FunctionField :=
  𝐱 ^ 5 - 42 * 𝐱 ^ 4 + 2163 * 𝐱 ^ 3 - 30420 * 𝐱 ^ 2 + 170498 * 𝐱 - 324599

/-- The numerator of Vélu's `Y`. -/
noncomputable def velNY : W1.FunctionField :=
  𝐲 * 𝐱 ^ 6 - 63 * 𝐲 * 𝐱 ^ 5 + (𝐲 - 781) * 𝐱 ^ 4 + (1977 * 𝐲 + 10659) * 𝐱 ^ 3 +
    (7626 * 𝐲 - 58707) * 𝐱 ^ 2 + (11654 * 𝐲 + 207427) * 𝐱 + (6682 * 𝐲 - 252659)

/-- Vélu's `X = N/D²`. -/
noncomputable def veluX11a2 : W1.FunctionField := velNX / velD ^ 2

/-- Vélu's `Y = M/D³`. -/
noncomputable def veluY11a2 : W1.FunctionField := velNY / velD ^ 3

theorem velD_ne_zero : velD ≠ 0 :=
  mul_ne_zero genericX_W1_sub_five_ne_zero genericX_W1_sub_sixteen_ne_zero

/-- **`veluX W1 Φ` is `N/D²`.** -/
theorem veluX_Φ11a2 : veluX W1 Φ11a2 = veluX11a2 := by
  rw [veluX, sum_Φ11a2 (fun R => translation W1 R 𝐱 -
    algebraMap ℚ W1.FunctionField (Point.xCoord R))]
  rw [P, P', Q, Q', translation_apply_genericX_some, translation_apply_genericX_some,
    translation_apply_genericX_some, translation_apply_genericX_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W1 5),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W1 5),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W1 16),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W1 16)]
  have h0 := genericX_W1_sub_five_ne_zero
  have h1 := genericX_W1_sub_sixteen_ne_zero
  have hE := generic_eq_W1
  simp only [translation_zero, AlgEquiv.one_apply, Point.xCoord_zero, Point.xCoord_some,
    map_zero, sub_zero]
  simp [Affine.addX]
  rw [veluX11a2, velNX, velD]
  field_simp
  linear_combination (2 * (𝐱 - 16) ^ 2 + 2 * (𝐱 - 5) ^ 2) * hE

/-- **`veluY W1 Φ` is `M/D³`.** -/
theorem veluY_Φ11a2 : veluY W1 Φ11a2 = veluY11a2 := by
  rw [veluY, sum_Φ11a2 (fun R => translation W1 R 𝐲 -
    algebraMap ℚ W1.FunctionField (Point.yCoord R))]
  rw [P, P', Q, Q', translation_apply_genericY_some, translation_apply_genericY_some,
    translation_apply_genericY_some, translation_apply_genericY_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W1 5),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W1 5),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W1 16),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W1 16)]
  have h0 := genericX_W1_sub_five_ne_zero
  have h1 := genericX_W1_sub_sixteen_ne_zero
  have hE := generic_eq_W1
  simp only [translation_zero, AlgEquiv.one_apply, Point.yCoord_zero, Point.yCoord_some,
    map_zero, map_neg, sub_zero]
  simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  rw [veluY11a2, velNY, velD]
  field_simp
  linear_combination -(2 * 𝐱 - 21) * (2 * 𝐲 + 1) * (𝐱 ^ 2 - 21 * 𝐱 + 201) * hE

/-- **Vélu's identity, cleared of denominators**: modulo the equation of 11a1, with a cofactor
`c(x)` of degree 12. -/
theorem velu11a2_cleared :
    velNY ^ 2 + velNY * velD ^ 3 =
      velNX ^ 3 - velNX ^ 2 * velD ^ 2 - 7820 * velNX * velD ^ 4 - 263580 * velD ^ 6 := by
  rw [velNX, velNY, velD]
  linear_combination (𝐱 ^ 12 - 126 * 𝐱 ^ 11 + 3971 * 𝐱 ^ 10 + 3828 * 𝐱 ^ 9 - 233849 * 𝐱 ^ 8 -
    933614 * 𝐱 ^ 7 + 2468741 * 𝐱 ^ 6 + 29334580 * 𝐱 ^ 5 + 104249156 * 𝐱 ^ 4 +
    204167436 * 𝐱 ^ 3 + 237729580 * 𝐱 ^ 2 + 155744056 * 𝐱 + 44649124) * generic_eq_W1

/-- **Vélu's coordinates satisfy the equation of 11a2**, `Y² + Y = X³ − X² − 7820X − 263580`. -/
theorem equation_veluX11a2_veluY11a2 :
    ((curve11a1.baseChange ℚ)⁄W1.FunctionField).toAffine.Equation veluX11a2 veluY11a2 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hD := velD_ne_zero
  have key := velu11a2_cleared
  have e : veluY11a2 ^ 2 + veluY11a2 -
      (veluX11a2 ^ 3 - veluX11a2 ^ 2 - 7820 * veluX11a2 - 263580) =
      (velNY ^ 2 + velNY * velD ^ 3 - (velNX ^ 3 - velNX ^ 2 * velD ^ 2 -
        7820 * velNX * velD ^ 4 - 263580 * velD ^ 6)) / velD ^ 6 := by
    rw [veluX11a2, veluY11a2]
    field_simp
  rw [key, sub_self, zero_div] at e
  simp
  linear_combination e

/-! ### The isogeny -/

/-- **The quotient curve `11a1/Φ` is 11a2** (TauCeti's `curve11a1`). -/
theorem veluCurve_Φ11a2 : veluCurve W1 Φ11a2 = curve11a1.baseChange ℚ := by
  refine (eq_veluCurve_of_equation W1 Φ11a2 ?_).symm
  rw [veluX_Φ11a2, veluY_Φ11a2]
  exact equation_veluX11a2_veluY11a2

theorem one_smul_veluCurve_Φ11a2 :
    (1 : VariableChange ℚ) • (veluCurve W1 Φ11a2).toAffine = W2 := by
  rw [one_smul, veluCurve_Φ11a2]

/-- **Vélu's 5-isogeny `φ : 11a1 → 11a2`** with kernel `Φ = ⟨(5, 5)⟩`. -/
noncomputable def phi11a2 : Isogeny W1 W2 :=
  (Isogeny.variableChangeIsogeny 1 one_smul_veluCurve_Φ11a2).comp (veluIsogeny W1 Φ11a2)

/-- **`φ` has degree 5.** -/
theorem degree_phi11a2 : phi11a2.degree = 5 := by
  rw [phi11a2, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, degree_veluIsogeny,
    one_mul, Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_ones,
    sum_Φ11a2 (fun _ => 1)]

theorem degree_ofIsogeny_phi11a2 : (Hom.ofIsogeny phi11a2).degree = 5 := by
  rw [Hom.degree_ofIsogeny, degree_phi11a2]

/-! ### The invariant differential -/

local notation "𝐃" => KaehlerDifferential.D ℚ W1.FunctionField

theorem aeval_genericX_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : aeval 𝐱 p ≠ 0 := fun h ↦
  transcendental_genericX W1 ⟨p, hp, h⟩

/-- Vélu's `X` as a quotient of polynomials in `x`. -/
theorem veluX11a2_eq_aeval : veluX11a2 =
    aeval 𝐱 (X ^ 5 - C 42 * X ^ 4 + C 2163 * X ^ 3 - C 30420 * X ^ 2 + C 170498 * X -
        C 324599 : ℚ[X]) /
      aeval 𝐱 (X ^ 4 - C 42 * X ^ 3 + C 601 * X ^ 2 - C 3360 * X + C 6400 : ℚ[X]) := by
  rw [veluX11a2, velNX, velD]
  simp [map_ofNat]
  ring

/-- `r = dX/dx = (x³ − 59x² − 211x − 257)(x³ − 4x² − 24x − 26)/((x − 5)³(x − 16)³)`. -/
noncomputable def veluR11a2 : W1.FunctionField :=
  (𝐱 ^ 3 - 59 * 𝐱 ^ 2 - 211 * 𝐱 - 257) * (𝐱 ^ 3 - 4 * 𝐱 ^ 2 - 24 * 𝐱 - 26) /
    ((𝐱 - 5) ^ 3 * (𝐱 - 16) ^ 3)

/-- **`dX = r dx`.** -/
theorem D_veluX11a2 : 𝐃 veluX11a2 = veluR11a2 • 𝐃 𝐱 := by
  rw [veluX11a2_eq_aeval, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval,
    smul_smul, smul_smul, ← sub_smul, smul_smul, veluR11a2]
  congr 1
  have h0 := genericX_W1_sub_five_ne_zero
  have h1 := genericX_W1_sub_sixteen_ne_zero
  have hN : aeval 𝐱 (X ^ 5 - C 42 * X ^ 4 + C 2163 * X ^ 3 - C 30420 * X ^ 2 + C 170498 * X -
      C 324599 : ℚ[X]) =
      𝐱 ^ 5 - 42 * 𝐱 ^ 4 + 2163 * 𝐱 ^ 3 - 30420 * 𝐱 ^ 2 + 170498 * 𝐱 - 324599 := by
    simp [map_ofNat]
  have hN' : aeval 𝐱 (derivative (X ^ 5 - C 42 * X ^ 4 + C 2163 * X ^ 3 - C 30420 * X ^ 2 +
      C 170498 * X - C 324599 : ℚ[X])) =
      5 * 𝐱 ^ 4 - 168 * 𝐱 ^ 3 + 6489 * 𝐱 ^ 2 - 60840 * 𝐱 + 170498 := by
    simp [map_ofNat]
    ring
  have hQ : aeval 𝐱 (X ^ 4 - C 42 * X ^ 3 + C 601 * X ^ 2 - C 3360 * X + C 6400 : ℚ[X]) =
      ((𝐱 - 5) * (𝐱 - 16)) ^ 2 := by
    simp [map_ofNat]
    ring
  have hQ' : aeval 𝐱 (derivative
      (X ^ 4 - C 42 * X ^ 3 + C 601 * X ^ 2 - C 3360 * X + C 6400 : ℚ[X])) =
      4 * 𝐱 ^ 3 - 126 * 𝐱 ^ 2 + 1202 * 𝐱 - 3360 := by
    simp [map_ofNat]
    ring
  rw [hN, hN', hQ, hQ']
  field_simp
  ring

theorem veluR11a2_ne_zero : veluR11a2 ≠ 0 := by
  have h0 := genericX_W1_sub_five_ne_zero
  have h1 := genericX_W1_sub_sixteen_ne_zero
  have hA : 𝐱 ^ 3 - 59 * 𝐱 ^ 2 - 211 * 𝐱 - 257 ≠ 0 := by
    have h := aeval_genericX_ne_zero (p := X ^ 3 - C 59 * X ^ 2 - C 211 * X - C 257) (fun h ↦ by
      have := congrArg (Polynomial.eval 0) h
      norm_num at this)
    simpa [map_ofNat] using h
  have hB : 𝐱 ^ 3 - 4 * 𝐱 ^ 2 - 24 * 𝐱 - 26 ≠ 0 := by
    have h := aeval_genericX_ne_zero (p := X ^ 3 - C 4 * X ^ 2 - C 24 * X - C 26) (fun h ↦ by
      have := congrArg (Polynomial.eval 0) h
      norm_num at this)
    simpa [map_ofNat] using h
  rw [veluR11a2]
  exact div_ne_zero (mul_ne_zero hA hB) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1))

/-- **`2Y + 1 = (2y + 1)·r`**, an identity of rational functions. -/
theorem two_mul_veluY11a2_add_one : 2 * veluY11a2 + 1 = (2 * 𝐲 + 1) * veluR11a2 := by
  have h0 := genericX_W1_sub_five_ne_zero
  have h1 := genericX_W1_sub_sixteen_ne_zero
  rw [veluY11a2, velNY, velD, veluR11a2]
  field_simp
  ring

/-- **Vélu's isogeny preserves the invariant differential**: `φ^*(dX/(2Y + 1)) = dx/(2y + 1)`. -/
theorem pullbackDifferential_veluIsogeny_W1 :
    (veluIsogeny W1 Φ11a2).pullbackDifferential
        (invariantDifferential (veluCurve W1 Φ11a2).toAffine) = invariantDifferential W1 := by
  have ha₁ : (veluCurve W1 Φ11a2).a₁ = 0 := by rw [veluCurve_Φ11a2]; simp
  have ha₃ : (veluCurve W1 Φ11a2).a₃ = 1 := by rw [veluCurve_Φ11a2]; simp
  rw [invariantDifferential_def, invariantDifferential_def, Isogeny.pullbackDifferential_smul,
    Isogeny.pullbackDifferential_D, map_inv₀, invariantDifferentialDenom_def,
    invariantDifferentialDenom_def]
  simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, fieldPullback_veluIsogeny_genericX,
    fieldPullback_veluIsogeny_genericY, veluX_Φ11a2, veluY_Φ11a2]
  rw [ha₁, ha₃, D_veluX11a2, smul_smul]
  have hWa₁ : (W1.a₁ : ℚ) = 0 := by simp
  have hWa₃ : (W1.a₃ : ℚ) = 1 := by simp
  rw [hWa₁, hWa₃]
  congr 1
  simp only [map_zero, map_one, zero_mul, add_zero]
  rw [two_mul_veluY11a2_add_one, mul_inv, mul_assoc, inv_mul_cancel₀ veluR11a2_ne_zero, mul_one]

/-- **`φ^*ω₂ = ω₁`** for Vélu's `φ : 11a1 → 11a2`. -/
theorem pullbackDifferential_phi11a2 :
    phi11a2.pullbackDifferential (invariantDifferential W2) = invariantDifferential W1 := by
  rw [phi11a2, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  simp only [map_smul, pullbackDifferential_veluIsogeny_W1]
  rw [show ((1 : VariableChange ℚ).u : ℚ) = 1 from rfl, one_smul]

theorem pullbackDifferential_phi11a2_eq_one_smul :
    phi11a2.pullbackDifferential (invariantDifferential W2) =
      (1 : ℚ) • invariantDifferential W1 := by
  rw [one_smul]
  exact pullbackDifferential_phi11a2

/-! ### The kernel, as points -/

open TauTrack.Szpiro.KernelPoint in
/-- **`ker φ ∩ E₁(ℚ) = Φ`** for `φ : 11a1 → 11a2`. -/
theorem pointMap_phi11a2_eq_zero_iff (R : W1.Point) :
    (Hom.ofIsogeny phi11a2).pointMap R = 0 ↔ Point.equivBaseChangeSelf W1 R ∈ Φ11a2 := by
  rw [← pointMap_veluIsogeny_eq_zero_iff, phi11a2, ← Hom.ofIsogeny_comp_ofIsogeny,
    Hom.comp_pointMap]
  set S := (Hom.ofIsogeny (veluIsogeny W1 Φ11a2)).pointMap R
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Hom.pointMap_zero]⟩
  have hinv := Isogeny.variableChangeIsogeny_inv_comp (1 : VariableChange ℚ)
    one_smul_veluCurve_Φ11a2 (by rw [inv_one, one_smul, ← one_smul_veluCurve_Φ11a2, one_smul])
  have h' := congrArg (fun f ↦ (Hom.ofIsogeny f).pointMap S) hinv
  simp only [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, h, Hom.pointMap_zero] at h'
  rw [← Hom.id_def, Hom.id_pointMap] at h'
  exact h'.symm

/-- The point `P = (5, 5)` of `E₁(ℚ)`. -/
noncomputable def P₀ : W1.Point := (Point.equivBaseChangeSelf W1).symm P

theorem P₀_ne_zero : P₀ ≠ 0 := fun h ↦ P_ne_zero (by
  rw [← (Point.equivBaseChangeSelf W1).apply_symm_apply P, ← P₀, h, map_zero])

/-- **`φ(P) = O`.** -/
theorem pointMap_phi11a2_P₀ : (Hom.ofIsogeny phi11a2).pointMap P₀ = 0 :=
  (pointMap_phi11a2_eq_zero_iff P₀).2 (by
    rw [P₀, AddEquiv.apply_symm_apply]
    exact AddSubgroup.mem_zmultiples P)

/-- **`E₁(ℚ) = ⟨P⟩`**: `E₁(ℚ)` has prime order 5 and `P ≠ O`. -/
theorem zmultiples_P₀ : AddSubgroup.zmultiples P₀ = ⊤ := by
  have hc : Nat.card W1.Point = 5 := S52.card_point_curve11a2
  have : Fact (Nat.card W1.Point).Prime := ⟨by rw [hc]; norm_num⟩
  exact (AddSubgroup.zmultiples P₀).eq_bot_or_eq_top_of_prime_card.resolve_left
    fun h ↦ P₀_ne_zero (AddSubgroup.zmultiples_eq_bot.1 h)

/-- **`φ(E₁(ℚ)) = 0`**: the rational points of 11a1 are the kernel of `φ`. -/
theorem range_pointMapHom_phi11a2_eq_bot : (Hom.ofIsogeny phi11a2).pointMapHom.range = ⊥ := by
  have hker : P₀ ∈ (Hom.ofIsogeny phi11a2).pointMapHom.ker :=
    (Hom.mem_ker_pointMapHom_iff _ _).2 pointMap_phi11a2_P₀
  rw [eq_bot_iff]
  rintro _ ⟨R, rfl⟩
  have hR : R ∈ AddSubgroup.zmultiples P₀ := zmultiples_P₀ ▸ AddSubgroup.mem_top R
  exact (AddSubgroup.zmultiples_le_of_mem hker hR : R ∈ _)

theorem pointMap_phi11a2_eq_zero (R : W1.Point) : (Hom.ofIsogeny phi11a2).pointMap R = 0 := by
  have h : (Hom.ofIsogeny phi11a2).pointMapHom R ∈ (Hom.ofIsogeny phi11a2).pointMapHom.range :=
    ⟨R, rfl⟩
  rw [range_pointMapHom_phi11a2_eq_bot, AddSubgroup.mem_bot] at h
  rwa [Hom.pointMapHom_apply] at h

end TauTrack.Linkups.Velu11a2
