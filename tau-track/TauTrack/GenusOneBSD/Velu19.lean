module

public import TauTrack.GenusOneBSD.Selmer19a3
public import TauTrack.BSDLadder.Curve19a1
public import TauTrack.BSDLadder.ShaTwoCremona
public import TauTrack.BSDBridge.AnalyticCurves
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Isogeny
import all Mathlib.ModelTheory.Syntax
import all Mathlib.Tactic.ITauto
import all Mathlib.Tactic.TermCongr
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Coordinates

/-!
# Vélu's 3-isogeny `19a3 → 19a1`, rank 0, `Ш(19a1)[2] = 0`, and unconditional `WeakBSD`

On `E₃ : y² + y = x³ + x² + x` (Cremona's 19a3, `curve19a3`), the point `A = (0, 0)` has order 3:
`2A = (0, −1) = −A` and `3A = O`. TauCeti's Vélu construction (`veluIsogeny`) gives a 3-isogeny
`φ : 19a3 → veluCurve 19a3 Φ19` with kernel `Φ19 = {O, (0, 0), (0, −1)}` and coordinates

* `X′ = x + 2/x + 1/x² = (x³ + 2x + 1) / x²`,
* `Y′ = y − (2y + 1)(x + 1) / x³ = (y x³ − (2y + 1)(x + 1)) / x³`,

which satisfy `Y′² + Y′ = X′³ + X′² − 9X′ − 15`, the equation of `19a1` (`Level19.E19Q`).

* `Φ19`, `mem_Φ19`, `sum_Φ19`: the 3-torsion subgroup `⟨(0, 0)⟩`.
* `veluCurve_Φ19`: **`19a3 / Φ19 = 19a1`** (`Level19.E19Q`).
* `phi19`, `degree_phi19`: **the isogeny `φ : 19a3 → 19a1` of degree 3.**
* `finrank_point_E19Q`: **`rank 19a1(ℚ) = 0`**, from `finrank_point_curve19a3 = 0`.
* `sha_torsionBy_two_E19Q`: **`Ш(19a1)[2] = 0`**, from `sha_torsionBy_two_curve19a3` and
  `gcd(2, 3) = 1`.
* `weakBSD_curve19a1`: **unconditional `FormalConjectures.WeakBSD` for `19a1`.**
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny Module
open TauTrack.BSDLadder

namespace TauTrack.GenusOneBSD

/-- 19a3 over `ℚ`, as an affine curve. -/
noncomputable abbrev W19a3 : Affine ℚ := (curve19a3.baseChange ℚ).toAffine

/-- 19a1 over `ℚ` (`Level19.E19Q`), as an affine curve. -/
noncomputable abbrev W19a1 : Affine ℚ := Level19.E19Q.toAffine

/-! ### The 3-torsion subgroup `Φ19 = {O, (0, 0), (0, −1)}` on `19a3 : y² + y = x³ + x² + x` -/

theorem nonsingular_A19 : (W19a3⁄ℚ).toAffine.Nonsingular 0 0 := by
  show (curve19a3.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 0 0
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp

theorem nonsingular_A19' : (W19a3⁄ℚ).toAffine.Nonsingular 0 (-1) := by
  show (curve19a3.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 0 (-1)
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

/-- `A = (0, 0)`, a point of order 3 on 19a3. -/
noncomputable def A19 : (W19a3⁄ℚ).toAffine.Point := .some 0 0 nonsingular_A19

/-- `A' = (0, −1) = −A`. -/
noncomputable def A19' : (W19a3⁄ℚ).toAffine.Point := .some 0 (-1) nonsingular_A19'

theorem neg_A19 : -A19 = A19' := by
  rw [A19, A19', Point.neg_some]
  congr 1
  simp [Affine.negY]

/-- `A + A = A'`: the tangent at `(0, 0)` is `y = x`. -/
theorem A19_add_A19 : A19 + A19 = A19' := by
  rw [A19, A19', Point.add_some (by simp [Affine.negY])]
  simp only [Point.some.injEq]
  constructor
  · simp [Affine.addX, Affine.slope, Affine.negY]
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY]

theorem two_nsmul_A19 : 2 • A19 = A19' := by rw [two_nsmul, A19_add_A19]

theorem three_nsmul_A19 : 3 • A19 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul_A19, one_nsmul, ← neg_A19,
    neg_add_cancel]

theorem zsmul_A19_eq_emod (k : ℤ) : k • A19 = (k % 3) • A19 := by
  conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
  rw [add_zsmul, mul_comm, mul_zsmul, show ((3 : ℤ) • A19) = 0 by exact_mod_cast three_nsmul_A19,
    zsmul_zero, add_zero]

/-- **The kernel `Φ19 = ⟨(0, 0)⟩ = {O, (0, 0), (0, −1)}`** of Vélu's 3-isogeny. -/
noncomputable def Φ19 : AddSubgroup (W19a3⁄ℚ).toAffine.Point := AddSubgroup.zmultiples A19

theorem mem_Φ19 {P : (W19a3⁄ℚ).toAffine.Point} :
    P ∈ Φ19 ↔ P = 0 ∨ P = A19 ∨ P = A19' := by
  constructor
  · rintro ⟨k, rfl⟩
    have h0 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
    simp only [zsmul_A19_eq_emod k]
    interval_cases (k % 3)
    · simp
    · simp
    · right; right; exact_mod_cast two_nsmul_A19
  · rintro (rfl | rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples A19
    · exact ⟨2, by exact_mod_cast two_nsmul_A19⟩

theorem coe_Φ19 : (Φ19 : Set (W19a3⁄ℚ).toAffine.Point) = {0, A19, A19'} := by
  ext P
  simp only [SetLike.mem_coe, mem_Φ19, Set.mem_insert_iff, Set.mem_singleton_iff]

instance : Finite Φ19 := Set.finite_coe_iff.2 (coe_Φ19 ▸ Set.toFinite _)

attribute [local instance] Fintype.ofFinite

theorem A19_ne_zero : A19 ≠ 0 := Point.some_ne_zero _
theorem A19'_ne_zero : A19' ≠ 0 := Point.some_ne_zero _

open Classical in
/-- A sum over `Φ19` is the sum of its three terms. -/
theorem sum_Φ19 {M : Type*} [AddCommMonoid M] (f : (W19a3⁄ℚ).toAffine.Point → M) :
    ∑ Q : Φ19, f Q = f 0 + f A19 + f A19' := by
  rw [← Finset.sum_subtype ({0, A19, A19'} : Finset _) (fun x => by simp [mem_Φ19])]
  rw [Finset.sum_insert (by simp [A19_ne_zero.symm, A19'_ne_zero.symm]),
    Finset.sum_insert (by simp [A19, A19']), Finset.sum_singleton]
  simp only [add_assoc]

/-! ### Vélu's coordinates and quotient curve -/

local notation "𝐱" => W19a3.genericX
local notation "𝐲" => W19a3.genericY

/-- The equation of 19a3 at its generic point. -/
theorem generic_eq_W19a3 : 𝐲 ^ 2 + 𝐲 = 𝐱 ^ 3 + 𝐱 ^ 2 + 𝐱 := by
  have h := W19a3.equation_genericX_genericY
  rw [Affine.equation_iff] at h
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h
  linear_combination h

theorem genericX_W19a3_ne_zero : 𝐱 ≠ 0 := by
  intro h
  have hv := W19a3.infinityPlace_genericX
  rw [h, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

/-- The numerator of Vélu's `X′`: `x³ + 2x + 1`. -/
noncomputable def velNX19 : W19a3.FunctionField := 𝐱 ^ 3 + 2 * 𝐱 + 1

/-- The numerator of Vélu's `Y′`: `y x³ − (2y + 1)(x + 1)`. -/
noncomputable def velNY19 : W19a3.FunctionField := 𝐲 * 𝐱 ^ 3 - (2 * 𝐲 + 1) * (𝐱 + 1)

/-- Vélu's `X′ = (x³ + 2x + 1) / x² = x + 2/x + 1/x²`. -/
noncomputable def veluX19 : W19a3.FunctionField := velNX19 / 𝐱 ^ 2

/-- Vélu's `Y′ = (y x³ − (2y + 1)(x + 1)) / x³`. -/
noncomputable def veluY19 : W19a3.FunctionField := velNY19 / 𝐱 ^ 3

theorem veluX_Φ19 : veluX W19a3 Φ19 = veluX19 := by
  rw [veluX, sum_Φ19 (fun Q => translation W19a3 Q 𝐱 -
    algebraMap ℚ W19a3.FunctionField (Point.xCoord Q))]
  rw [A19, A19', translation_apply_genericX_some, translation_apply_genericX_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W19a3 0),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W19a3 0)]
  have h0 := genericX_W19a3_ne_zero
  have hE := generic_eq_W19a3
  simp only [translation_zero, AlgEquiv.one_apply, Point.xCoord_zero, Point.xCoord_some,
    map_zero, sub_zero]
  simp [Affine.addX]
  rw [veluX19, velNX19]
  field_simp
  linear_combination 2 * hE

theorem veluY_Φ19 : veluY W19a3 Φ19 = veluY19 := by
  rw [veluY, sum_Φ19 (fun Q => translation W19a3 Q 𝐲 -
    algebraMap ℚ W19a3.FunctionField (Point.yCoord Q))]
  rw [A19, A19', translation_apply_genericY_some, translation_apply_genericY_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W19a3 0),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W19a3 0)]
  have h0 := genericX_W19a3_ne_zero
  have hE := generic_eq_W19a3
  simp only [translation_zero, AlgEquiv.one_apply, Point.yCoord_zero, Point.yCoord_some,
    map_zero, map_one, map_neg, sub_zero]
  simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  rw [veluY19, velNY19]
  field_simp
  linear_combination (-1 - 2 * 𝐲) * hE

/-- **Vélu's identity, cleared of denominators**: modulo the equation of 19a3. -/
theorem velu19_cleared :
    velNY19 ^ 2 + velNY19 * 𝐱 ^ 3 =
      velNX19 ^ 3 + velNX19 ^ 2 * 𝐱 ^ 2 - 9 * velNX19 * 𝐱 ^ 4 - 15 * 𝐱 ^ 6 := by
  rw [velNX19, velNY19]
  linear_combination (4 + 8 * 𝐱 + 4 * 𝐱 ^ 2 - 4 * 𝐱 ^ 3 - 4 * 𝐱 ^ 4 + 𝐱 ^ 6) * generic_eq_W19a3

/-- **Vélu's coordinates satisfy the equation of 19a1.** -/
theorem equation_veluX19_veluY19 :
    (Level19.E19Q⁄W19a3.FunctionField).toAffine.Equation veluX19 veluY19 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have h0 := genericX_W19a3_ne_zero
  have key := velu19_cleared
  have e : veluY19 ^ 2 + veluY19 - (veluX19 ^ 3 + veluX19 ^ 2 - 9 * veluX19 - 15) =
      (velNY19 ^ 2 + velNY19 * 𝐱 ^ 3 - (velNX19 ^ 3 + velNX19 ^ 2 * 𝐱 ^ 2 -
        9 * velNX19 * 𝐱 ^ 4 - 15 * 𝐱 ^ 6)) / 𝐱 ^ 6 := by
    rw [veluX19, veluY19]
    field_simp
  rw [key, sub_self, zero_div] at e
  simp
  linear_combination e

/-- **The quotient curve `19a3/Φ19` is 19a1** (`Level19.E19Q`). -/
theorem veluCurve_Φ19 : veluCurve W19a3 Φ19 = Level19.E19Q := by
  refine (eq_veluCurve_of_equation W19a3 Φ19 ?_).symm
  rw [veluX_Φ19, veluY_Φ19]
  exact equation_veluX19_veluY19

theorem one_smul_veluCurve_Φ19 : (1 : VariableChange ℚ) • (veluCurve W19a3 Φ19).toAffine = W19a1 := by
  rw [one_smul, veluCurve_Φ19]

/-- **Vélu's 3-isogeny `19a3 → 19a1`** as an `Isogeny`. -/
noncomputable def isogeny19 : Isogeny W19a3 W19a1 :=
  (Isogeny.variableChangeIsogeny 1 one_smul_veluCurve_Φ19).comp (veluIsogeny W19a3 Φ19)

/-- **`isogeny19` has degree 3.** -/
theorem degree_isogeny19 : isogeny19.degree = 3 := by
  rw [isogeny19, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, degree_veluIsogeny,
    one_mul, Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_ones,
    sum_Φ19 (fun _ => 1)]

/-- **Vélu's 3-isogeny `φ : 19a3 → 19a1`** as an `Isogeny.Hom`. -/
noncomputable def phi19 : Isogeny.Hom (curve19a3.baseChange ℚ).toAffine Level19.E19Q.toAffine :=
  Hom.ofIsogeny isogeny19

/-- **`φ` has degree 3.** -/
theorem degree_phi19 : phi19.degree = 3 := by
  rw [phi19, Hom.degree_ofIsogeny, degree_isogeny19]

theorem phi19_ne_zero : phi19 ≠ 0 := Hom.ofIsogeny_ne_zero isogeny19

/-! ### Rank 0, `Ш(19a1)[2] = 0`, and unconditional `WeakBSD` for `19a1` -/

/-- **The rank of 19a1 over `ℚ` is 0**: it is 3-isogenous to 19a3, whose rank is 0. -/
theorem finrank_point_E19Q : Module.finrank ℤ Level19.E19Q.toAffine.Point = 0 := by
  have hfg1 : AddGroup.FG W19a1.Point := fg_point_of_numberField (W := W19a1)
  have : Module.Finite ℤ W19a1.Point := Module.Finite.iff_addGroup_fg.mpr hfg1
  have h := Isogeny.Hom.finrank_pointModTorsion_eq phi19_ne_zero
  have h3 : finrank ℤ (PointModTorsion W19a3) = 0 := by
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ W19a3.Point)
    have h0 : finrank ℤ W19a3.Point = 0 := finrank_point_curve19a3
    change finrank ℤ (W19a3.Point ⧸ Submodule.torsion ℤ W19a3.Point) = 0
    omega
  rw [h3] at h
  have hq := Submodule.finrank_quotient_add_finrank (Submodule.torsion ℤ W19a1.Point)
  have ht : finrank ℤ (Submodule.torsion ℤ W19a1.Point) = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr
      (Submodule.torsion_isTorsion (R := ℤ) (M := W19a1.Point))
  have h1 : finrank ℤ (W19a1.Point ⧸ Submodule.torsion ℤ W19a1.Point) = 0 := h.symm
  change finrank ℤ W19a1.Point = 0
  omega

/-- **For `n` prime to 3, `Ш(19a1)[n] = 0` iff `Ш(19a3)[n] = 0`**, via `φ` and its dual. -/
theorem torsionBy_sha_E19Q_eq_bot_iff {n : ℕ} (hn : n.Coprime 3) :
    AddSubgroup.torsionBy Level19.E19Q.sha n = ⊥ ↔
      AddSubgroup.torsionBy (curve19a3.baseChange ℚ).sha n = ⊥ :=
  ⟨torsionBy_sha_eq_bot_of_hom_dual phi19 (by rwa [degree_phi19]),
    torsionBy_sha_eq_bot_of_hom phi19 (by rwa [degree_phi19])⟩

/-- **`Ш(19a1)[2] = 0`**: transferred from `Ш(19a3)[2] = 0` across the 3-isogeny `φ`. -/
theorem sha_torsionBy_two_E19Q : AddSubgroup.torsionBy Level19.E19Q.sha 2 = ⊥ :=
  (torsionBy_sha_E19Q_eq_bot_iff (by norm_num)).2 sha_torsionBy_two_curve19a3

/-- **Unconditional `WeakBSD` for `19a1`** (`y² + y = x³ + x² − 9x − 15`, rank 0) in the
vocabulary of `google-deepmind/formal-conjectures`. -/
theorem weakBSD_curve19a1 : BSDBridge.FormalConjectures.WeakBSD Level19.E19Q.toAffine :=
  BSDBridge.weakBSD_19a1_iff_finrank_eq_zero.mpr finrank_point_E19Q

end TauTrack.GenusOneBSD
