module

public import TauTrack.BSDLadder.RankClause
public import TauTrack.BSDLadder.ShaTwoCremona
public import TauTrack.S52.Isogeny11
public import TauTrack.S52.Selmer11
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Coordinates

/-!
# Vélu's 5-isogeny `11a3 → 11a1`, of degree 5, and `Ш(11a1)[2] = 0`

On `E₃ : y² + y = x³ − x²` (Cremona's 11a3, TauCeti's `curve11a3`, S52's `W3`) the point
`A = (0, 0)` has order 5: `2A = (1, −1)`, `3A = (1, 0)`, `4A = (0, −1) = −A`. TauCeti's Vélu
construction (`veluIsogeny`, after J. Vélu, C. R. Acad. Sci. Paris 273 (1971) `[memory]`) gives an
isogeny `E₃ → veluCurve E₃ Φ` of degree `#Φ = 5` with kernel `Φ = ⟨A⟩`. Its coordinates are S52's
`veluX11`, `veluY11` (`X = x + 1/x² + 2/(x − 1) + 1/(x − 1)²`), which satisfy the equation of
11a1 (S52 `equation_veluX11_veluY11`), so the quotient curve is 11a1. S52's `isogeny11` has the
same coordinates but no degree; here the degree comes from Vélu's theorem.

* `A_add_A`, `A_add_B'`, `five_nsmul_A`, `mem_Φ11`, `sum_Φ11`: the subgroup `Φ = ⟨A⟩` of order 5.
* `veluX_Φ11`, `veluY_Φ11`: Vélu's coordinates are S52's `veluX11`, `veluY11`.
* `veluCurve_Φ11`: **`E₃/Φ` is 11a1** (`curve11a2.baseChange ℚ`, S48's `E11Q`).
* `phi11`, `degree_phi11`: **the isogeny `φ : 11a3 → 11a1` of degree 5.**
* `sha_torsionBy_two_curve11a3`: `Ш(11a3)[2] = 0` on the Cremona model (S52, via `y ↦ y − 1/2`).
* `torsionBy_sha_E11Q_eq_bot_iff`: for `gcd(n, 5) = 1`, `Ш(11a1)[n] = 0 ↔ Ш(11a3)[n] = 0`
  (`φ̂ ∘ φ = [5]`, Silverman X.4 `[memory]`).
* `sha_torsionBy_two_E11Q`: **`Ш(11a1)[2] = 0`.**
* `birchSwinnertonDyer_11a1_of_traces_odd`: BSD for 11a1 from the named inputs of
  `RankClause.lean` with `Ш[p] = 0` asked only for odd primes `p`.

Named inputs of `birchSwinnertonDyer_11a1_of_traces_odd`, all true and none containing the
conclusion: `a_p(11a1) = a_p(η(z)²η(11z)²)` for primes `p ≠ 11` (Eichler–Shimura `[memory]`);
Manin's lattice input `IsRealPeriod omegaLattice11 Ω` (Manin constant 1 `[memory]`);
`Ш(11a1)[p] = 0` for odd primes `p` (`#Ш(11a1) = 1` `[memory]`).

(S77, 7 Dec 2026)
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
open TauCeti.WorkedExamples (curve11a2 curve11a3)

namespace TauTrack.BSDLadder.Velu11

open TauTrack.S48 TauTrack.S52 TauTrack.S56

/-! ### The five points of order dividing 5 on `11a3 : y² + y = x³ − x²` -/

theorem nonsingular_A : (W3⁄ℚ).toAffine.Nonsingular 0 0 := by
  show (curve11a3.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 0 0
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp

theorem nonsingular_A' : (W3⁄ℚ).toAffine.Nonsingular 0 (-1) := by
  show (curve11a3.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 0 (-1)
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

theorem nonsingular_B : (W3⁄ℚ).toAffine.Nonsingular 1 0 := by
  show (curve11a3.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 1 0
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

theorem nonsingular_B' : (W3⁄ℚ).toAffine.Nonsingular 1 (-1) := by
  show (curve11a3.map (algebraMap ℤ ℚ)).toAffine.Nonsingular 1 (-1)
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

/-- `A = (0, 0)`, a point of order 5. -/
noncomputable def A : (W3⁄ℚ).toAffine.Point := .some 0 0 nonsingular_A

/-- `A' = (0, −1) = −A`. -/
noncomputable def A' : (W3⁄ℚ).toAffine.Point := .some 0 (-1) nonsingular_A'

/-- `B = (1, 0) = 3A`. -/
noncomputable def B : (W3⁄ℚ).toAffine.Point := .some 1 0 nonsingular_B

/-- `B' = (1, −1) = 2A = −B`. -/
noncomputable def B' : (W3⁄ℚ).toAffine.Point := .some 1 (-1) nonsingular_B'

theorem neg_A : -A = A' := by
  rw [A, A', Point.neg_some]
  congr 1
  simp [Affine.negY]

theorem neg_B : -B = B' := by
  rw [B, B', Point.neg_some]
  congr 1
  simp [Affine.negY]

/-- `A + A = B'`: the tangent at `(0, 0)` is `y = 0`. -/
theorem A_add_A : A + A = B' := by
  rw [A, B', Point.add_some (by simp [Affine.negY])]
  simp only [Point.some.injEq]
  constructor
  · simp [Affine.addX, Affine.slope, Affine.negY]
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY]

/-- `A + B' = B`: the chord through `(0, 0)` and `(1, −1)` is `y = −x`. -/
theorem A_add_B' : A + B' = B := by
  rw [A, B', B, Point.add_some (by simp [Affine.negY])]
  simp only [Point.some.injEq]
  constructor
  · simp [Affine.addX, Affine.slope]
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY]

theorem two_nsmul_A : 2 • A = B' := by rw [two_nsmul, A_add_A]

theorem three_nsmul_A : 3 • A = B := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul_A, one_nsmul, add_comm, A_add_B']

theorem five_nsmul_A : 5 • A = 0 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, add_nsmul, three_nsmul_A, two_nsmul_A, ← neg_B,
    add_neg_cancel]

theorem four_nsmul_A : 4 • A = A' := by
  rw [← neg_A, eq_neg_iff_add_eq_zero, ← succ_nsmul, five_nsmul_A]

theorem zsmul_A_eq_emod (k : ℤ) : k • A = (k % 5) • A := by
  conv_lhs => rw [← Int.emod_add_mul_ediv k 5]
  rw [add_zsmul, mul_comm, mul_zsmul, show ((5 : ℤ) • A) = 0 by exact_mod_cast five_nsmul_A,
    zsmul_zero, add_zero]

/-- **The kernel `Φ = ⟨A⟩ = {O, A, 2A, 3A, 4A}`** of Vélu's isogeny. -/
noncomputable def Φ11 : AddSubgroup (W3⁄ℚ).toAffine.Point := AddSubgroup.zmultiples A

theorem mem_Φ11 {P : (W3⁄ℚ).toAffine.Point} :
    P ∈ Φ11 ↔ P = 0 ∨ P = A ∨ P = A' ∨ P = B ∨ P = B' := by
  constructor
  · rintro ⟨k, rfl⟩
    have h0 := Int.emod_nonneg k (by norm_num : (5 : ℤ) ≠ 0)
    have h5 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 5)
    simp only [zsmul_A_eq_emod k]
    interval_cases (k % 5)
    · simp
    · simp
    · right; right; right; right; exact_mod_cast two_nsmul_A
    · right; right; right; left; exact_mod_cast three_nsmul_A
    · right; right; left; exact_mod_cast four_nsmul_A
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples A
    · exact ⟨4, by exact_mod_cast four_nsmul_A⟩
    · exact ⟨3, by exact_mod_cast three_nsmul_A⟩
    · exact ⟨2, by exact_mod_cast two_nsmul_A⟩

theorem coe_Φ11 : (Φ11 : Set (W3⁄ℚ).toAffine.Point) = {0, A, A', B, B'} := by
  ext P
  simp only [SetLike.mem_coe, mem_Φ11, Set.mem_insert_iff, Set.mem_singleton_iff]

instance : Finite Φ11 := Set.finite_coe_iff.2 (coe_Φ11 ▸ Set.toFinite _)

attribute [local instance] Fintype.ofFinite

theorem A_ne_zero : A ≠ 0 := Point.some_ne_zero _
theorem A'_ne_zero : A' ≠ 0 := Point.some_ne_zero _
theorem B_ne_zero : B ≠ 0 := Point.some_ne_zero _
theorem B'_ne_zero : B' ≠ 0 := Point.some_ne_zero _

open Classical in
/-- A sum over `Φ` is the sum of its five terms. -/
theorem sum_Φ11 {M : Type*} [AddCommMonoid M] (f : (W3⁄ℚ).toAffine.Point → M) :
    ∑ Q : Φ11, f Q = f 0 + f A + f A' + f B + f B' := by
  rw [← Finset.sum_subtype ({0, A, A', B, B'} : Finset _) (fun x => by simp [mem_Φ11])]
  rw [Finset.sum_insert (by simp [A_ne_zero.symm, A'_ne_zero.symm, B_ne_zero.symm,
      B'_ne_zero.symm]),
    Finset.sum_insert (by simp [A, A', B, B']), Finset.sum_insert (by simp [A', B, B']),
    Finset.sum_insert (by simp [B, B']), Finset.sum_singleton]
  simp only [add_assoc]

/-! ### Vélu's coordinates -/

local notation "𝐱" => W3.genericX
local notation "𝐲" => W3.genericY

theorem veluX_Φ11 : veluX W3 Φ11 = veluX11 := by
  rw [veluX, sum_Φ11 (fun Q => translation W3 Q 𝐱 -
    algebraMap ℚ W3.FunctionField (Point.xCoord Q))]
  rw [A, A', B, B', translation_apply_genericX_some, translation_apply_genericX_some,
    translation_apply_genericX_some, translation_apply_genericX_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W3 0),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W3 0),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W3 1),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W3 1)]
  have h0 := genericX_W3_ne_zero
  have h1 := genericX_W3_sub_one_ne_zero
  have hE := generic_eq_W3
  simp only [translation_zero, AlgEquiv.one_apply, Point.xCoord_zero, Point.xCoord_some,
    map_zero, map_one, sub_zero]
  simp [Affine.addX]
  rw [veluX11_eq]
  field_simp
  linear_combination (2 - 4 * 𝐱 + 4 * 𝐱 ^ 2) * hE

theorem veluY_Φ11 : veluY W3 Φ11 = veluY11 := by
  rw [veluY, sum_Φ11 (fun Q => translation W3 Q 𝐲 -
    algebraMap ℚ W3.FunctionField (Point.yCoord Q))]
  rw [A, A', B, B', translation_apply_genericY_some, translation_apply_genericY_some,
    translation_apply_genericY_some, translation_apply_genericY_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W3 0),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W3 0),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W3 1),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W3 1)]
  have h0 := genericX_W3_ne_zero
  have h1 := genericX_W3_sub_one_ne_zero
  have hE := generic_eq_W3
  simp only [translation_zero, AlgEquiv.one_apply, Point.yCoord_zero, Point.yCoord_some,
    map_zero, map_one, map_neg, sub_zero]
  simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  rw [veluY11, velNY11, velD11]
  field_simp
  linear_combination (-4 * 𝐱 ^ 3 * 𝐲 - 2 * 𝐱 ^ 3 + 6 * 𝐱 ^ 2 * 𝐲 + 3 * 𝐱 ^ 2 - 6 * 𝐱 * 𝐲 - 3 * 𝐱 +
    2 * 𝐲 + 1) * hE

/-- **The quotient curve `11a3/Φ` is 11a1**: Vélu's coordinates satisfy
`Y² + Y = X³ − X² − 10X − 20` (S52 `equation_veluX11_veluY11`). -/
theorem veluCurve_Φ11 : veluCurve W3 Φ11 = curve11a2.baseChange ℚ := by
  refine (eq_veluCurve_of_equation W3 Φ11 ?_).symm
  rw [veluX_Φ11, veluY_Φ11]
  exact equation_veluX11_veluY11

theorem one_smul_veluCurve_Φ11 : (1 : VariableChange ℚ) • (veluCurve W3 Φ11).toAffine = W1 := by
  rw [one_smul, veluCurve_Φ11]

/-- **Vélu's 5-isogeny `φ : 11a3 → 11a1`** with kernel `Φ = ⟨(0, 0)⟩`. -/
noncomputable def phi11 : Isogeny W3 W1 :=
  (Isogeny.variableChangeIsogeny 1 one_smul_veluCurve_Φ11).comp (veluIsogeny W3 Φ11)

/-- **`φ` has degree 5.** -/
theorem degree_phi11 : phi11.degree = 5 := by
  rw [phi11, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, degree_veluIsogeny,
    one_mul, Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_ones,
    sum_Φ11 (fun _ => 1)]

theorem degree_ofIsogeny_phi11 : (Hom.ofIsogeny phi11).degree = 5 := by
  rw [Hom.degree_ofIsogeny, degree_phi11]

/-! ### `Ш[n]` across the 5-isogeny -/

/-- **`Ш(11a3)[2] = 0`** for the Cremona model `y² + y = x³ − x²`, from S52's model
`y² = x³ − x² + 1/4` along `y ↦ y − 1/2`. -/
theorem sha_torsionBy_two_curve11a3 :
    AddSubgroup.torsionBy (curve11a3.baseChange ℚ).sha 2 = ⊥ :=
  ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange11 variableChange11_smul 2
    sha_torsionBy_two_curve11a3Model

/-- **For `n` prime to 5, `Ш(11a1)[n] = 0` if and only if `Ш(11a3)[n] = 0`**, through `φ` and
its dual. -/
theorem torsionBy_sha_E11Q_eq_bot_iff {n : ℕ} (hn : n.Coprime 5) :
    AddSubgroup.torsionBy E11Q.sha n = ⊥ ↔
      AddSubgroup.torsionBy (curve11a3.baseChange ℚ).sha n = ⊥ :=
  ⟨torsionBy_sha_eq_bot_of_hom_dual (Hom.ofIsogeny phi11) (by rwa [degree_ofIsogeny_phi11]),
    torsionBy_sha_eq_bot_of_hom (Hom.ofIsogeny phi11) (by rwa [degree_ofIsogeny_phi11])⟩

/-- **`Ш(11a1)[2] = 0`**, as TauCeti's BSD statement reads `Ш`. -/
theorem sha_torsionBy_two_E11Q : AddSubgroup.torsionBy E11Q.sha 2 = ⊥ :=
  (torsionBy_sha_E11Q_eq_bot_iff (by norm_num)).2 sha_torsionBy_two_curve11a3

/-- **BSD for 11a1** from the trace input, Manin's lattice input and `Ш[p] = 0` for the odd
primes `p`: the prime 2 is now proved. -/
theorem birchSwinnertonDyer_11a1_of_traces_odd
    (htr : ∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p)
    (hman : S51.IsRealPeriod S51.omegaLattice11 E11Q.minimalRealPeriod)
    (hsha : ∀ p : ℕ, p.Prime → p ≠ 2 → AddSubgroup.torsionBy E11Q.sha p = ⊥) :
    E11Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_11a1_of_traces htr hman fun p hp ↦ by
    rcases eq_or_ne p 2 with rfl | h2
    · exact sha_torsionBy_two_E11Q
    · exact hsha p hp h2

end TauTrack.BSDLadder.Velu11
