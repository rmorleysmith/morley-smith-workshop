/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.IsogenyBSD.OddPrimeIsogenyDescent
import TauTrack.IsogenyBSD.Curve19a3
import TauTrack.BSDBridge.StrongBSDCurves
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `19a2` and the isogeny class of `X₀(19)`

Cremona's isogeny class **`19a`** consists of three elliptic curves of conductor `19`:

* **`19a1 = X₀(19)`** (`Level19.E19Q`, `[0, 1, 1, -9, -15]`, `Δ = -19³`, `c₁₉ = 3`, `#tors = 3`):
  proved in `BSDBridge.StrongBSDCurves.strongBSD_curve19a1`.
* **`19a3`** (`[0, 1, 1, 1, 0]`, `Δ = -19`, `c₁₉ = 1`, `#tors = 3`):
  proved in `IsogenyBSD.Curve19a3.strongBSD_curve19a3`.
* **`19a2`** (`[0, 1, 1, -769, -8470]`, `Δ = -19`, `c₁₉ = 1`, `#tors = 1`):
  connected to `19a1` by Vélu's 3-isogeny `isogeny19a2 : 19a1 → 19a2` with kernel
  `Φ19a2 = {O, (5, 9), (5, −10)}` and `φ^* ω₂ = ω₁`. Its dual `φ̂ : 19a2 → 19a1` has kernel `μ₃`.

Applying the general odd prime-degree descent (`card_selmerGroup_dual_le_of_odd_prime_isogeny`,
`p = 3`, `N = 19`) bounds `#Sel_{φ̂}(19a2) ≤ 3 = [19a1(ℚ) : φ̂(19a2(ℚ))]`, and the general rank-0
transfer (`strongBSD_target_of_isogeny_of_dual_selmer_le`) gives unconditional `StrongBSD` for
`19a2` and the full isogeny class `19a`.

## Main results

* `isogeny19a2`, `degree_isogeny19a2`, `pullbackDifferential_isogeny19a2`: Vélu's 3-isogeny
  `19a1 → 19a2` with `φ^* ω₂ = ω₁`.
* `strongBSD_curve19a2`: unconditional `FormalConjectures.StrongBSD` for `19a2`.
* `strongBSD_isogenyClass_X₀_19`: unconditional `FormalConjectures.StrongBSD` for all three curves
  in Cremona's isogeny class `19a`.
-/

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open TauCeti TauCeti.Isogeny TauCeti.GlobalNumberFields
open TauTrack.BSDLadder TauTrack.GenusOneBSD TauTrack.BSDBridge
open TauTrack.Szpiro.Places

namespace TauTrack.IsogenyBSD

/-! ### 1. Model, global minimality, Tamagawa invariants, and torsion of `19a2` -/

section Curve19a2Model

/-- Cremona's minimal Weierstrass model for **`19a2`**: `y² + y = x³ + x² − 769x − 8470`. -/
abbrev curve19a2 : WeierstrassCurve ℤ := ⟨0, 1, 1, -769, -8470⟩

/-- The rational curve **`19a2`** over `ℚ`. -/
noncomputable abbrev E19a2 : WeierstrassCurve ℚ := curve19a2.baseChange ℚ

/-- `19a2` over `ℚ`, as an affine curve. -/
noncomputable abbrev W19a2 : Affine ℚ := E19a2.toAffine

theorem Δ_curve19a2 : curve19a2.Δ = -19 := by decide

theorem c₄_curve19a2 : curve19a2.c₄ = 36928 := by decide

instance isElliptic_E19a2 : E19a2.IsElliptic :=
  LargeImage.isElliptic_Q curve19a2 (by rw [Δ_curve19a2]; norm_num)

/-- `19a2` is globally minimal over `ℤ`: `c₄ = 36928` and `Δ = −19` are coprime. -/
theorem isGlobalMinimal_curve19a2 : IsGlobalMinimal ℤ E19a2 := by
  refine isGlobalMinimal_of_coprime_c4_Δ curve19a2 ?_
  rw [c₄_curve19a2, Δ_curve19a2, Int.isCoprime_iff_gcd_eq_one]
  decide

private theorem isTateTerminal_curve19a2 :
    ((⟨1, 5, 0, 9⟩ : VariableChange ℤ) • curve19a2).IsTateTerminal (19 : ℤ) (.I 1) := by
  simp only [isTateTerminal_I_add_one, variableChange_def, curve19a2, Δ, b₂, b₄, b₆, b₈]
  norm_num

/-- **`c₁₉(19a2) = 1`**: type `I₁` at `19` via the shift `(1, 5, 0, 9)`. -/
theorem tamagawaNumberAt_19_E19a2 :
    E19a2.tamagawaNumberAt (place ⟨19, by norm_num⟩) = 1 :=
  tamagawaNumberAt_of_I1_abs curve19a2 (N := 19) (by norm_num)
    (by rw [Δ_curve19a2]; norm_num) ⟨1, 5, 0, 9⟩ isTateTerminal_curve19a2

/-- **`∏_v c_v(19a2) = 1`**: good reduction outside `19`, type `I₁` at `19`. -/
theorem tamagawaProduct_curve19a2 : E19a2.tamagawaProduct (R := ℤ) = 1 :=
  tamagawaProduct_of_I1_abs curve19a2 (N := 19) (by norm_num)
    (by rw [Δ_curve19a2]; norm_num) ⟨1, 5, 0, 9⟩ isTateTerminal_curve19a2

private theorem E19a2_equation_iff (x y : ℚ) :
    W19a2.Equation x y ↔ y ^ 2 + y = x ^ 3 + x ^ 2 - 769 * x - 8470 := by
  rw [Affine.equation_iff]
  simp only [W19a2, E19a2, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem cubic19a2_int_ne_zero (x : ℤ) :
    x ^ 3 + x ^ 2 - 769 * x - 8470 ≠ 0 := by
  intro h
  have h' : ((x ^ 3 + x ^ 2 - 769 * x - 8470 : ℤ) : ZMod 19) = 0 := by rw [h]; rfl
  push_cast at h'
  generalize (x : ZMod 19) = t at h'
  revert t h'
  decide

private theorem cubic19a2_two_ne_zero (u : ℤ) :
    u ^ 3 + 4 * u ^ 2 - 12304 * u - 542064 ≠ 0 := by
  intro h
  have h' : ((u ^ 3 + 4 * u ^ 2 - 12304 * u - 542064 : ℤ) : ZMod 5) = 0 := by rw [h]; rfl
  push_cast at h'
  generalize (u : ZMod 5) = t at h'
  revert t h'
  decide

/-- **Nagell–Lutz for `19a2`**: there is no rational affine torsion point. -/
private theorem not_isOfFinAddOrder_19a2 {x y : ℚ} (h : W19a2.Nonsingular x y) :
    ¬ IsOfFinAddOrder (Affine.Point.some x y h) := by
  intro htor
  have heq := (E19a2_equation_iff x y).mp h.1
  rcases isInteger_or_order_two_of_torsion_rat h htor with
    ⟨⟨x₀, rfl⟩, ⟨y₀, rfl⟩⟩ | ⟨h2, ⟨u, hu⟩, -⟩
  · -- Integral coordinates: `(2y₀ + 1)² ∣ 4Δ = −76`, so `(2y₀ + 1)² = 1`, `y₀ ∈ {0, −1}`
    have hd := evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_rat h htor rfl rfl
    rw [WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY, Δ_curve19a2] at hd
    simp only [algebraMap_int_eq, eq_intCast] at heq hd
    have heq' : y₀ ^ 2 + y₀ = x₀ ^ 3 + x₀ ^ 2 - 769 * x₀ - 8470 := by exact_mod_cast heq
    have hd' : 2 * y₀ + 1 = 0 ∨ (2 * y₀ + 1) ^ 2 ∣ 4 * -19 := by simpa [curve19a2] using hd
    rcases hd' with h0 | hdvd
    · omega
    have hle : (2 * y₀ + 1) ^ 2 ≤ 76 := Int.le_of_dvd (by norm_num) (dvd_neg.2 hdvd)
    have hy₁ : -5 ≤ y₀ := by nlinarith
    have hy₂ : y₀ ≤ 4 := by nlinarith
    have hy : y₀ = 0 ∨ y₀ = -1 := by
      interval_cases y₀ <;>
        first | (left; rfl) | (right; rfl) | exact absurd hdvd (by decide)
    refine cubic19a2_int_ne_zero x₀ ?_
    rcases hy with rfl | rfl <;> linear_combination -heq'
  · -- Order two: `y = −1/2` and `u = 4x ∈ ℤ` satisfies `u³ + 4u² − 12304u − 542064 = 0`
    have h0 : Affine.Point.some x y h + Affine.Point.some x y h = 0 := by
      rw [← two_nsmul, ← h2, addOrderOf_nsmul_eq_zero]
    rw [add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq] at h0
    have hneg : W19a2.negY x y = -y - 1 := by
      simp [Affine.negY, W19a2, E19a2, WeierstrassCurve.baseChange]
    rw [hneg] at h0
    simp only [algebraMap_int_eq, eq_intCast] at hu
    obtain rfl : y = -1 / 2 := by linarith [h0.2]
    obtain rfl : x = u / 4 := by linarith
    refine cubic19a2_two_ne_zero u ?_
    exact_mod_cast (by push_cast; linear_combination -64 * heq :
      ((u ^ 3 + 4 * u ^ 2 - 12304 * u - 542064 : ℤ) : ℚ) = 0)

/-- **`19a2(ℚ)_tors = 0`**. -/
theorem torsion_curve19a2_eq_bot : AddCommGroup.torsion W19a2.Point = ⊥ := by
  rw [eq_bot_iff]
  rintro (_ | ⟨x, y, h⟩) hR
  · exact zero_mem _
  · exact absurd hR (not_isOfFinAddOrder_19a2 h)

/-- **`#19a2(ℚ)_tors = 1`**. -/
theorem card_torsion_curve19a2 : Nat.card (AddCommGroup.torsion W19a2.Point) = 1 := by
  rw [torsion_curve19a2_eq_bot, AddSubgroup.card_bot]

end Curve19a2Model

/-! ### 2. Vélu's 3-isogeny `19a1 → 19a2` with kernel `{O, (5, 9), (5, −10)}` -/

section Velu19a2

private theorem equation_W19a1_iff (x y : ℚ) :
    (W19a1⁄ℚ).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15 := by
  show (Level19.curve19a1.map (algebraMap ℤ ℚ)).toAffine.Equation x y ↔ _
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem nonsingular_W19a1 {x y : ℚ} (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 9 * x - 15) :
    (W19a1⁄ℚ).toAffine.Nonsingular x y :=
  Affine.equation_iff_nonsingular.1 ((equation_W19a1_iff x y).2 h)

private theorem negY_W19a1 (x y : ℚ) : (W19a1⁄ℚ).toAffine.negY x y = -y - 1 := by
  show (Level19.curve19a1.map (algebraMap ℤ ℚ)).toAffine.negY x y = _
  simp [Affine.negY]

/-- `P = (5, 9)`, a point of order `3` on `19a1`. -/
noncomputable def P19a1 : (W19a1⁄ℚ).toAffine.Point := .some 5 9 (nonsingular_W19a1 (by norm_num))

/-- `P' = (5, −10) = −P`. -/
noncomputable def P19a1' : (W19a1⁄ℚ).toAffine.Point := .some 5 (-10) (nonsingular_W19a1 (by norm_num))

theorem neg_P19a1 : -P19a1 = P19a1' := by
  rw [P19a1, P19a1', Point.neg_some]
  congr 1
  rw [negY_W19a1]; norm_num

theorem P19a1_add_P19a1 : P19a1 + P19a1 = P19a1' := by
  have hy : (9 : ℚ) ≠ (W19a1⁄ℚ).toAffine.negY 5 9 := by rw [negY_W19a1]; norm_num
  rw [P19a1, P19a1', Point.add_self_of_Y_ne hy, Point.some.injEq]
  show (Level19.curve19a1.map (algebraMap ℤ ℚ)).toAffine.addX 5 5
      ((Level19.curve19a1.map (algebraMap ℤ ℚ)).toAffine.slope 5 5 9 9) = 5 ∧
    (Level19.curve19a1.map (algebraMap ℤ ℚ)).toAffine.addY 5 5 9
      ((Level19.curve19a1.map (algebraMap ℤ ℚ)).toAffine.slope 5 5 9 9) = -10
  constructor <;> norm_num [Affine.addX, Affine.addY, Affine.negAddY, Affine.slope, Affine.negY]

theorem two_nsmul_P19a1 : 2 • P19a1 = P19a1' := by rw [two_nsmul, P19a1_add_P19a1]

theorem three_nsmul_P19a1 : 3 • P19a1 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul_P19a1, one_nsmul, ← neg_P19a1,
    neg_add_cancel]

private theorem zsmul_P19a1_eq_emod (k : ℤ) : k • P19a1 = (k % 3) • P19a1 := by
  conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
  rw [add_zsmul, mul_comm, mul_zsmul, show ((3 : ℤ) • P19a1) = 0 by exact_mod_cast three_nsmul_P19a1,
    zsmul_zero, add_zero]

/-- **The kernel `Φ19a2 = ⟨(5, 9)⟩ = {O, (5, 9), (5, −10)}`** of Vélu's 3-isogeny `19a1 → 19a2`. -/
noncomputable def Φ19a2 : AddSubgroup (W19a1⁄ℚ).toAffine.Point := AddSubgroup.zmultiples P19a1

theorem mem_Φ19a2 {P : (W19a1⁄ℚ).toAffine.Point} :
    P ∈ Φ19a2 ↔ P = 0 ∨ P = P19a1 ∨ P = P19a1' := by
  constructor
  · rintro ⟨k, rfl⟩
    have h0 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
    simp only [zsmul_P19a1_eq_emod k]
    interval_cases (k % 3)
    · simp
    · simp
    · right; right; exact_mod_cast two_nsmul_P19a1
  · rintro (rfl | rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples P19a1
    · exact ⟨2, by exact_mod_cast two_nsmul_P19a1⟩

theorem coe_Φ19a2 : (Φ19a2 : Set (W19a1⁄ℚ).toAffine.Point) = {0, P19a1, P19a1'} := by
  ext P
  simp only [SetLike.mem_coe, mem_Φ19a2, Set.mem_insert_iff, Set.mem_singleton_iff]

instance : Finite Φ19a2 := Set.finite_coe_iff.2 (coe_Φ19a2 ▸ Set.toFinite _)

attribute [local instance] Fintype.ofFinite

theorem P19a1_ne_zero : P19a1 ≠ 0 := Point.some_ne_zero _
theorem P19a1'_ne_zero : P19a1' ≠ 0 := Point.some_ne_zero _

open Classical in
theorem sum_Φ19a2 {M : Type*} [AddCommMonoid M] (f : (W19a1⁄ℚ).toAffine.Point → M) :
    ∑ Q : Φ19a2, f Q = f 0 + f P19a1 + f P19a1' := by
  rw [← Finset.sum_subtype ({0, P19a1, P19a1'} : Finset _) (fun x ↦ by simp [mem_Φ19a2])]
  rw [Finset.sum_insert (by simp [P19a1_ne_zero.symm, P19a1'_ne_zero.symm]),
    Finset.sum_insert (by simp [P19a1, P19a1']; norm_num), Finset.sum_singleton]
  simp only [add_assoc]

local notation "𝐱" => W19a1.genericX
local notation "𝐲" => W19a1.genericY
local notation "𝐃" => KaehlerDifferential.D ℚ W19a1.FunctionField

private theorem W19a1_a₁ : W19a1.a₁ = 0 := rfl
private theorem W19a1_a₂ : W19a1.a₂ = 1 := rfl
private theorem W19a1_a₃ : W19a1.a₃ = 1 := rfl
private theorem W19a1_a₄ : W19a1.a₄ = -9 := rfl
private theorem W19a1_a₆ : W19a1.a₆ = -15 := rfl

private theorem W19a1_FF_a₁ : (W19a1.baseChange W19a1.FunctionField).a₁ = 0 := by
  change algebraMap ℚ W19a1.FunctionField W19a1.a₁ = 0; rw [W19a1_a₁, map_zero]
private theorem W19a1_FF_a₂ : (W19a1.baseChange W19a1.FunctionField).a₂ = 1 := by
  change algebraMap ℚ W19a1.FunctionField W19a1.a₂ = 1; rw [W19a1_a₂, map_one]
private theorem W19a1_FF_a₃ : (W19a1.baseChange W19a1.FunctionField).a₃ = 1 := by
  change algebraMap ℚ W19a1.FunctionField W19a1.a₃ = 1; rw [W19a1_a₃, map_one]
private theorem W19a1_FF_a₄ : (W19a1.baseChange W19a1.FunctionField).a₄ = -9 := by
  change algebraMap ℚ W19a1.FunctionField W19a1.a₄ = -9; rw [W19a1_a₄]; simp
private theorem W19a1_FF_a₆ : (W19a1.baseChange W19a1.FunctionField).a₆ = -15 := by
  change algebraMap ℚ W19a1.FunctionField W19a1.a₆ = -15; rw [W19a1_a₆]; simp

private theorem generic_eq_W19a1 : 𝐲 ^ 2 + 𝐲 = 𝐱 ^ 3 + 𝐱 ^ 2 - 9 * 𝐱 - 15 := by
  have h := W19a1.equation_genericX_genericY
  rw [Affine.equation_iff] at h
  simp only [W19a1_FF_a₁, W19a1_FF_a₂, W19a1_FF_a₃, W19a1_FF_a₄, W19a1_FF_a₆] at h
  linear_combination h

private theorem genericX_W19a1_sub_five_ne_zero : 𝐱 - 5 ≠ 0 := by
  simpa using sub_ne_zero.2 (genericX_ne_algebraMap W19a1 5)

/-- The denominator `D = x − 5`. -/
noncomputable def velD19a2 : W19a1.FunctionField := 𝐱 - 5

/-- The numerator of Vélu's `X'`: `x³ − 10x² + 177x − 399`. -/
noncomputable def velNX19a2 : W19a1.FunctionField := 𝐱 ^ 3 - 10 * 𝐱 ^ 2 + 177 * 𝐱 - 399

/-- The numerator of Vélu's `Y'`: `y(x³ − 15x² − 77x − 87) − 76x + 19`. -/
noncomputable def velNY19a2 : W19a1.FunctionField :=
  𝐲 * (𝐱 ^ 3 - 15 * 𝐱 ^ 2 - 77 * 𝐱 - 87) - 76 * 𝐱 + 19

noncomputable def veluX19a2 : W19a1.FunctionField := velNX19a2 / velD19a2 ^ 2
noncomputable def veluY19a2 : W19a1.FunctionField := velNY19a2 / velD19a2 ^ 3

theorem veluX_Φ19a2 : veluX W19a1 Φ19a2 = veluX19a2 := by
  rw [veluX, sum_Φ19a2 (fun Q ↦ translation W19a1 Q 𝐱 -
    algebraMap ℚ W19a1.FunctionField (Point.xCoord Q))]
  rw [P19a1, P19a1', translation_apply_genericX_some, translation_apply_genericX_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W19a1 5),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W19a1 5)]
  have h0 := genericX_W19a1_sub_five_ne_zero
  have hE := generic_eq_W19a1
  simp only [translation_zero, AlgEquiv.one_apply, Point.xCoord_zero, Point.xCoord_some,
    map_zero, map_ofNat, sub_zero, Affine.addX, W19a1_FF_a₁, W19a1_FF_a₂, map_neg]
  rw [veluX19a2, velNX19a2, velD19a2]
  field_simp
  linear_combination 2 * hE

theorem veluY_Φ19a2 : veluY W19a1 Φ19a2 = veluY19a2 := by
  rw [veluY, sum_Φ19a2 (fun Q ↦ translation W19a1 Q 𝐲 -
    algebraMap ℚ W19a1.FunctionField (Point.yCoord Q))]
  rw [P19a1, P19a1', translation_apply_genericY_some, translation_apply_genericY_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W19a1 5),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W19a1 5)]
  have h0 := genericX_W19a1_sub_five_ne_zero
  have hE := generic_eq_W19a1
  simp only [translation_zero, AlgEquiv.one_apply, Point.yCoord_zero, Point.yCoord_some,
    map_zero, map_neg, map_ofNat, sub_zero, Affine.addY, Affine.negAddY, Affine.addX,
    Affine.negY, W19a1_FF_a₁, W19a1_FF_a₂, W19a1_FF_a₃]
  rw [veluY19a2, velNY19a2, velD19a2]
  field_simp
  linear_combination (-2 * 𝐲 - 1) * hE

private theorem velu19a2_cleared :
    velNY19a2 ^ 2 + velNY19a2 * velD19a2 ^ 3 =
      velNX19a2 ^ 3 + velNX19a2 ^ 2 * velD19a2 ^ 2 - 769 * velNX19a2 * velD19a2 ^ 4 -
        8470 * velD19a2 ^ 6 := by
  rw [velNX19a2, velNY19a2, velD19a2]
  linear_combination (𝐱 ^ 3 - 15 * 𝐱 ^ 2 - 77 * 𝐱 - 87) ^ 2 * generic_eq_W19a1

private theorem equation_veluX19a2_veluY19a2 :
    (E19a2⁄W19a1.FunctionField).toAffine.Equation veluX19a2 veluY19a2 := by
  rw [Affine.equation_iff]
  simp only [E19a2, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have h0 : velD19a2 ≠ 0 := genericX_W19a1_sub_five_ne_zero
  have key := velu19a2_cleared
  have e : veluY19a2 ^ 2 + veluY19a2 - (veluX19a2 ^ 3 + veluX19a2 ^ 2 - 769 * veluX19a2 - 8470) =
      (velNY19a2 ^ 2 + velNY19a2 * velD19a2 ^ 3 - (velNX19a2 ^ 3 + velNX19a2 ^ 2 * velD19a2 ^ 2 -
        769 * velNX19a2 * velD19a2 ^ 4 - 8470 * velD19a2 ^ 6)) / velD19a2 ^ 6 := by
    rw [veluX19a2, veluY19a2]
    field_simp
  rw [key, sub_self, zero_div] at e
  simp
  linear_combination e

/-- **The quotient curve `19a1 / Φ19a2` is `19a2` on the nose.** -/
theorem veluCurve_Φ19a2 : veluCurve W19a1 Φ19a2 = E19a2 := by
  refine (eq_veluCurve_of_equation W19a1 Φ19a2 ?_).symm
  rw [veluX_Φ19a2, veluY_Φ19a2]
  exact equation_veluX19a2_veluY19a2

theorem one_smul_veluCurve_Φ19a2 :
    (1 : VariableChange ℚ) • (veluCurve W19a1 Φ19a2).toAffine = W19a2 := by
  rw [one_smul, veluCurve_Φ19a2]

/-- **Vélu's 3-isogeny `19a1 → 19a2`** with kernel `{O, (5, 9), (5, −10)}`. -/
noncomputable def isogeny19a2 : Isogeny W19a1 W19a2 :=
  (Isogeny.variableChangeIsogeny 1 one_smul_veluCurve_Φ19a2).comp (veluIsogeny W19a1 Φ19a2)

/-- **`isogeny19a2` has degree `3`.** -/
theorem degree_isogeny19a2 : isogeny19a2.degree = 3 := by
  rw [isogeny19a2, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, degree_veluIsogeny,
    one_mul, Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_ones,
    sum_Φ19a2 (fun _ ↦ 1)]

private theorem aeval_genericX_W19a1_ne_zero {P : ℚ[X]} (hP : P ≠ 0) : aeval 𝐱 P ≠ 0 := fun h ↦
  transcendental_genericX W19a1 ⟨P, hP, h⟩

private noncomputable def veluR19a2 : W19a1.FunctionField :=
  (𝐱 ^ 3 - 15 * 𝐱 ^ 2 - 77 * 𝐱 - 87) / velD19a2 ^ 3

private theorem D_veluX19a2 : 𝐃 veluX19a2 = veluR19a2 • 𝐃 𝐱 := by
  have hX : veluX19a2 =
      aeval 𝐱 (X ^ 3 - C 10 * X ^ 2 + C 177 * X - C 399 : ℚ[X]) /
        aeval 𝐱 ((X - C 5) ^ 2 : ℚ[X]) := by
    rw [veluX19a2, velNX19a2, velD19a2]
    simp [map_ofNat]
  rw [hX, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval,
    smul_smul, smul_smul, ← sub_smul, smul_smul, veluR19a2, velD19a2]
  congr 1
  have h0 := genericX_W19a1_sub_five_ne_zero
  have hN : aeval 𝐱 (X ^ 3 - C 10 * X ^ 2 + C 177 * X - C 399 : ℚ[X]) =
      𝐱 ^ 3 - 10 * 𝐱 ^ 2 + 177 * 𝐱 - 399 := by simp [map_ofNat]
  have hN' : aeval 𝐱 (derivative (X ^ 3 - C 10 * X ^ 2 + C 177 * X - C 399 : ℚ[X])) =
      3 * 𝐱 ^ 2 - 20 * 𝐱 + 177 := by
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_C, zero_mul, zero_add, sub_zero, mul_one]
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, aeval_X]
    ring
  have hQ : aeval 𝐱 ((X - C 5) ^ 2 : ℚ[X]) = (𝐱 - 5) ^ 2 := by simp [map_ofNat]
  have hQ' : aeval 𝐱 (derivative ((X - C 5) ^ 2 : ℚ[X])) = 2 * (𝐱 - 5) := by
    simp only [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    simp only [map_mul, map_sub, map_pow, map_natCast, map_ofNat, aeval_X]
    ring
  rw [hN, hN', hQ, hQ']
  field_simp
  ring

private theorem veluR19a2_ne_zero : veluR19a2 ≠ 0 := by
  have h0 : velD19a2 ≠ 0 := genericX_W19a1_sub_five_ne_zero
  have hA : 𝐱 ^ 3 - 15 * 𝐱 ^ 2 - 77 * 𝐱 - 87 ≠ 0 := by
    have h := aeval_genericX_W19a1_ne_zero (P := X ^ 3 - C 15 * X ^ 2 - C 77 * X - C 87) (fun h ↦ by
      have := congrArg (Polynomial.eval 0) h
      simp at this)
    simpa [map_ofNat] using h
  rw [veluR19a2]
  exact div_ne_zero hA (pow_ne_zero _ h0)

/-- **`φ^* ω₂ = 1 • ω₁`** for Vélu's 3-isogeny `isogeny19a2 : 19a1 → 19a2`. -/
theorem pullbackDifferential_isogeny19a2 :
    isogeny19a2.pullbackDifferential (invariantDifferential W19a2) =
      (1 : ℚ) • invariantDifferential W19a1 := by
  have hvelu : (veluIsogeny W19a1 Φ19a2).pullbackDifferential
      (invariantDifferential (veluCurve W19a1 Φ19a2).toAffine) = invariantDifferential W19a1 := by
    have ha₁ : (veluCurve W19a1 Φ19a2).a₁ = 0 := by rw [veluCurve_Φ19a2]; simp
    have ha₃ : (veluCurve W19a1 Φ19a2).a₃ = 1 := by rw [veluCurve_Φ19a2]; simp
    rw [invariantDifferential_def, invariantDifferential_def, Isogeny.pullbackDifferential_smul,
      Isogeny.pullbackDifferential_D, map_inv₀, invariantDifferentialDenom_def,
      invariantDifferentialDenom_def]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, fieldPullback_veluIsogeny_genericX,
      fieldPullback_veluIsogeny_genericY, veluX_Φ19a2, veluY_Φ19a2]
    rw [ha₁, ha₃, D_veluX19a2, smul_smul]
    have hWa₁ : (W19a1.a₁ : ℚ) = 0 := by simp [W19a1, Level19.E19Q, WeierstrassCurve.baseChange]
    have hWa₃ : (W19a1.a₃ : ℚ) = 1 := by simp [W19a1, Level19.E19Q, WeierstrassCurve.baseChange]
    rw [hWa₁, hWa₃]
    congr 1
    simp only [map_zero, map_one, zero_mul, add_zero]
    have h2Y : 2 * veluY19a2 + 1 = (2 * 𝐲 + 1) * veluR19a2 := by
      have h0 := genericX_W19a1_sub_five_ne_zero
      rw [veluY19a2, velNY19a2, veluR19a2, velD19a2]
      field_simp
      ring
    rw [h2Y, mul_inv, mul_assoc, inv_mul_cancel₀ veluR19a2_ne_zero, mul_one]
  rw [one_smul, isogeny19a2, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  simp only [map_smul, hvelu]
  rw [show ((1 : VariableChange ℚ).u : ℚ) = 1 from rfl, one_smul]

/-- The rational kernel generator `(5, 9)` on `W19a1`. -/
noncomputable def P19a1₀ : W19a1.Point := (Point.equivBaseChangeSelf W19a1).symm P19a1

theorem P19a1₀_ne_zero : P19a1₀ ≠ 0 := fun h ↦ P19a1_ne_zero (by
  rw [← (Point.equivBaseChangeSelf W19a1).apply_symm_apply P19a1, ← P19a1₀, h, map_zero])

open TauTrack.Szpiro.KernelPoint in
theorem pointMap_isogeny19a2_P19a1₀ : (Hom.ofIsogeny isogeny19a2).pointMap P19a1₀ = 0 := by
  rw [isogeny19a2, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]
  have h : (Hom.ofIsogeny (veluIsogeny W19a1 Φ19a2)).pointMap P19a1₀ = 0 :=
    (pointMap_veluIsogeny_eq_zero_iff W19a1 Φ19a2 P19a1₀).2 (by
      rw [P19a1₀, AddEquiv.apply_symm_apply]
      exact AddSubgroup.mem_zmultiples P19a1)
  rw [h, Hom.pointMap_zero]

end Velu19a2

/-! ### 3. Rank 0, dual Selmer bound via Target 3, `Ш(19a2) = 0`, and `StrongBSD` -/

section BSD19a2

theorem finrank_point_curve19a2 : Module.finrank ℤ W19a2.Point = 0 :=
  (finrank_point_eq_of_isogeny isogeny19a2).symm.trans finrank_point_E19Q

/-- **`#19a2(ℚ) = 1`**: rank `0` and trivial torsion. -/
theorem card_point_curve19a2 : Nat.card W19a2.Point = 1 := by
  rw [card_point_eq_card_torsion_of_finrank_eq_zero E19a2 finrank_point_curve19a2,
    card_torsion_curve19a2]

/-- **`Sel_φ(19a1) = ⊥`** since `Ш(19a1) = ⊥` and `#19a2(ℚ) = 1`. -/
theorem selmerGroup_isogeny19a2_eq_bot
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    isogeny19a2.selmerGroup τ = ⊥ :=
  selmerGroup_eq_bot_of_sha_eq_bot_of_card_point_eq_one isogeny19a2 τ sha_E19Q_eq_bot
    card_point_curve19a2

/-- **`#Sel_{φ̂}(19a2) ≤ 3`**, instantiated from the general odd prime-degree `μ_p`-descent
theorem (`card_selmerGroup_dual_le_of_odd_prime_isogeny`, `p = 3, N = 19`). -/
theorem card_selmerGroup_dual_isogeny19a2_le
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card (isogeny19a2.dual.selmerGroup τ) ≤ 3 :=
  card_selmerGroup_dual_le_of_odd_prime_isogeny (p := 3) (N := 19) (k₁ := 3) (k₂ := 1)
    Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    Level19.curve19a1 curve19a2 (by norm_num) (by norm_num)
    (by rw [Level19.Δ_curve19a1]; norm_num) (by rw [Δ_curve19a2]; norm_num)
    isogeny19a2 degree_isogeny19a2 pullbackDifferential_isogeny19a2
    P19a1₀ P19a1₀_ne_zero pointMap_isogeny19a2_P19a1₀
    tamagawaNumberAt_19_E19Q tamagawaNumberAt_19_E19a2 τ (selmerGroup_isogeny19a2_eq_bot τ)

/-- **`[19a1(ℚ) : φ̂(19a2(ℚ))] = 3`**: `19a2(ℚ) = 0` and `#19a1(ℚ) = 3`. -/
theorem index_range_dual_isogeny19a2 :
    (Hom.ofIsogeny isogeny19a2.dual).pointMapHom.range.index = 3 := by
  have hsub : Subsingleton W19a2.Point := (Nat.card_eq_one_iff_unique.mp card_point_curve19a2).1
  have hbot : (Hom.ofIsogeny isogeny19a2.dual).pointMapHom.range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨Q, rfl⟩
    rw [Subsingleton.elim Q 0, map_zero]
    exact zero_mem _
  rw [hbot, AddSubgroup.index_bot]
  exact card_point_E19Q

/-- **`ker(φ_ℚ) = 19a1(ℚ)`**, so `#ker(φ_ℚ) = 3`. -/
theorem card_ker_isogeny19a2 :
    Nat.card (Hom.ofIsogeny isogeny19a2).pointMapHom.ker = 3 := by
  have hc : Nat.card W19a1.Point = 3 := card_point_E19Q
  have : Fact (Nat.card W19a1.Point).Prime := ⟨by rw [hc]; exact Nat.prime_three⟩
  have htop : AddSubgroup.zmultiples P19a1₀ = ⊤ :=
    (AddSubgroup.zmultiples P19a1₀).eq_bot_or_eq_top_of_prime_card.resolve_left
      fun h ↦ P19a1₀_ne_zero (AddSubgroup.zmultiples_eq_bot.1 h)
  have hker : P19a1₀ ∈ (Hom.ofIsogeny isogeny19a2).pointMapHom.ker :=
    (Hom.mem_ker_pointMapHom_iff _ _).2 pointMap_isogeny19a2_P19a1₀
  have hker_top : (Hom.ofIsogeny isogeny19a2).pointMapHom.ker = ⊤ := by
    rw [eq_top_iff]
    intro P _
    have hP : P ∈ AddSubgroup.zmultiples P19a1₀ := htop ▸ AddSubgroup.mem_top P
    exact AddSubgroup.zmultiples_le_of_mem hker hP
  rw [hker_top, AddSubgroup.card_top]
  exact hc

/-- **The real Kummer ratio of `isogeny19a2` is `1 / 3`**. -/
theorem realKummerRatio_isogeny19a2 : isogeny19a2.realKummerRatio = 1 / 3 := by
  have h := realKummerRatio_of_odd_prime_rational_ker isogeny19a2 (p := 3)
    degree_isogeny19a2 (by decide) card_ker_isogeny19a2
  simpa [one_div] using h

private theorem transfer_19a2 :
    Module.finrank ℤ W19a2.Point = 0 ∧
      E19a2.sha = ⊥ ∧
      E19a2.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD W19a2 := by
  refine strongBSD_target_of_isogeny_of_dual_selmer_le isogeny19a2
    isGlobalMinimal_E19Q isGlobalMinimal_curve19a2
    finrank_point_E19Q sha_E19Q_eq_bot
    birchSwinnertonDyer_E19Q Level19.exists_isContinuationOn_univ_E19Q
    TauTrack.Szpiro.ShaFive.τ₀
    (by rw [index_range_dual_isogeny19a2]; exact card_selmerGroup_dual_isogeny19a2_le _)
    pullbackDifferential_isogeny19a2 ?_
  rw [realKummerRatio_isogeny19a2, tamagawaProduct_E19Q, tamagawaProduct_curve19a2,
    card_torsion_E19Q, card_torsion_curve19a2]
  norm_num

/-- **`Ш(19a2/ℚ) = 0`**, unconditionally. -/
theorem sha_curve19a2_eq_bot : E19a2.sha = ⊥ := transfer_19a2.2.1

instance finite_sha_curve19a2 : Finite E19a2.sha := by rw [sha_curve19a2_eq_bot]; infer_instance

theorem tateShafarevich_curve19a2_eq_bot :
    FormalConjectures.tateShafarevich W19a2 = ⊥ :=
  tateShafarevich_eq_bot_of_sha_eq_bot _ sha_curve19a2_eq_bot

theorem birchSwinnertonDyer_curve19a2 : E19a2.BirchSwinnertonDyer := transfer_19a2.2.2.1

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `19a2`**
(`y² + y = x³ + x² − 769x − 8470`, conductor `19`). -/
theorem strongBSD_curve19a2 : FormalConjectures.StrongBSD W19a2 := transfer_19a2.2.2.2

end BSD19a2

/-! ### 4. The full isogeny class of `X₀(19)` -/

/-- **Unconditional Strong Birch–Swinnerton-Dyer for every curve in Cremona's isogeny class `19a`**
(`19a1 = X₀(19)`, `19a2`, `19a3`). -/
theorem strongBSD_isogenyClass_X₀_19 :
    FormalConjectures.StrongBSD Level19.E19Q.toAffine ∧
      FormalConjectures.StrongBSD E19a2.toAffine ∧
      FormalConjectures.StrongBSD (curve19a3.baseChange ℚ).toAffine :=
  ⟨strongBSD_curve19a1, strongBSD_curve19a2, strongBSD_curve19a3⟩

end TauTrack.IsogenyBSD
