import TauTrack.Corners.FourCurves.Corners
import TauCeti.NumberTheory.Modular.Stabilizer
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# The fourth curve is the graph of an automorphism exactly at the corners

For `γ = [[a, b], [c, d]] ∈ SL₂(ℤ)` fixing `z ∈ ℍ`, `γ (z, 1)ᵀ = (cz + d)(z, 1)ᵀ`: multiplication by the
automorphy factor `u = cz + d` preserves the period lattice `ℤz + ℤ` and acts on the basis `(z, 1)` by
the matrix `γ`. In S51's coordinates for `Hom` (`(p + qz)·1 = p + qz`, `(p + qz)·z = r + sz`), `u` is
`homOfMatrix γ = (d, c, b, a)`.

* `smul_eq_self_iff`: **`γ • z = z` iff `homOfMatrix γ ∈ End(E_z)`** (the fixed-point equation
  `az + b = z(cz + d)` is the condition of `homLattice`); `degree_homOfMatrix`: its degree is
  `det γ = 1`.
* `stabilizerEquivAut`: **`Stab_{SL₂(ℤ)}(z) ≅ Aut(E_z) = {α ∈ End(E_z) : deg α = 1}`**, with inverse
  `α ↦ [[s, r], [q, p]]`.
* `card_aut_I`, `card_aut_rho`, `card_aut_of_orbit_ne`: with TauCeti's stabiliser counts, **`E_z` has
  4 automorphisms on the orbit of `i`, 6 on the orbit of `ρ`, and only `±1` elsewhere**. So the four
  curves `E × 0`, `0 × E`, `Δ`, `Γ_u` with `u` an automorphism other than `±1` exist exactly at the
  two corners of the modular triangle.
* `inter_classDiag_graphAut`: **`Δ·Γ_γ = deg(1 − u) = 2 − tr γ`**; `inter_graphAut_self`: `Γ_γ² = 0`;
  `inter_classEx0_graphAut`, `inter_class0xE_graphAut`: `(E × 0)·Γ_γ = (0 × E)·Γ_γ = 1`.
  `inter_classDiag_graphAut_mem`: for `γ ≠ ±1` (TauCeti's trace bound), `Δ·Γ_γ ∈ {1, 2, 3}`.
* **The corners.**
  - `S = [[0, −1], [1, 0]]` fixes `i` (`S_smul_I`), has order 4 (`orderOf_S`), automorphy factor
    `u = i` (`automorphy_S`, a primitive fourth root of unity), `homOfMatrix S = i`, and
    `graphAut_S`: **`Γ_S` is S43's `Γ_i`**, with `Δ·Γ_S = 2`.
  - `ST = [[0, −1], [1, 1]]` fixes `ρ` (`ST_smul_rho`), has order 6 (`orderOf_ST`), automorphy factor
    `u = ρ + 1 = −ρ²` (a primitive sixth root of unity), and `Δ·Γ_{ST} = 1`.
  - `(ST)² = [[−1, −1], [1, 0]]` has order 3 (`orderOf_ST_sq`), `u = ρ`, and `graphAut_ST_sq`:
    **`Γ_{(ST)²}` is Zeta12's `Γ_ρ`**, with `Δ·Γ_{(ST)²} = deg(1 − ρ) = 3`.
  - `coe_rho`: Mathlib's `UpperHalfPlane.ρ` is Zeta12's `rho`.

Classical: the stabiliser of a point of `ℍ` in `SL₂(ℤ)` is the unit group of the endomorphism ring of the
lattice (Serre, *A Course in Arithmetic*, VII.1; Silverman, *Advanced Topics*, I.4).
-/

namespace TauTrack.Corners.FourCurves

open TauTrack.S42 TauTrack.S43 TauTrack.S51 TauTrack.Zeta12 Sum UpperHalfPlane ModularGroup
  MulAction Matrix.SpecialLinearGroup
open scoped MatrixGroups

/-- `γ = [[a, b], [c, d]] ↦ (d, c, b, a)`: multiplication by `u = cz + d` in S51's coordinates. -/
def homOfMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ) : Fin 4 → ℤ := ![γ 1 1, γ 1 0, γ 0 1, γ 0 0]

/-- `deg u = det γ`. -/
theorem degree_homOfMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ) : degree (homOfMatrix γ) = γ.det := by
  rw [Matrix.det_fin_two]
  simp [degree, homOfMatrix]
  ring

/-- `deg(1 − u) = 1 − tr γ + det γ`. -/
theorem degree_one_sub_homOfMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ) :
    degree (![1, 0, 0, 1] - homOfMatrix γ) = 1 - γ.trace + γ.det := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp [degree, homOfMatrix]
  ring

/-- The fixed-point equation: `γ • z = z` iff `(d + cz) z = b + az`. -/
theorem smul_eq_self_iff (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = z ↔ ((γ 1 1 : ℂ) + γ 1 0 * z) * z = γ 0 1 + γ 0 0 * z := by
  have hden : ((γ 1 0 : ℂ) * z + γ 1 1) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, Complex.zero_im] at him
    have hc : γ 1 0 = 0 := by
      have : (γ 1 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right z.im_pos.ne'
      exact_mod_cast this
    rw [hc] at h0
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    have hdet := γ.2
    rw [Matrix.det_fin_two, hc, h0] at hdet
    simp at hdet
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden]
  constructor <;> intro h <;> linear_combination -h

/-- **`γ • z = z` iff `u = cz + d` is an endomorphism of `E_z`.** -/
theorem smul_eq_self_iff_mem (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = z ↔ homOfMatrix γ ∈ homLattice (z : ℂ) z := by
  rw [smul_eq_self_iff, mem_homLattice]
  simp [homOfMatrix]

/-- The automorphism of `E_z` given by `γ ∈ Stab(z)`. -/
def autOfStab {z : ℍ} (γ : stabilizer SL(2, ℤ) z) :
    {v : Fin 4 → ℤ // v ∈ homLattice (z : ℂ) z ∧ degree v = 1} :=
  ⟨homOfMatrix γ.1, (smul_eq_self_iff_mem γ.1 z).mp (mem_stabilizer_iff.mp γ.2),
    by rw [degree_homOfMatrix]; exact γ.1.2⟩

/-- The matrix `[[s, r], [q, p]]` of an automorphism `(p, q, r, s)`. -/
def matOfAut (v : Fin 4 → ℤ) (hv : degree v = 1) : SL(2, ℤ) :=
  ⟨!![v 3, v 2; v 1, v 0], by rw [Matrix.det_fin_two_of]; rw [degree] at hv; linarith⟩

theorem homOfMatrix_matOfAut (v : Fin 4 → ℤ) (hv : degree v = 1) :
    homOfMatrix (matOfAut v hv) = v := by
  ext i
  fin_cases i <;> rfl

/-- **`Stab_{SL₂(ℤ)}(z) ≅ Aut(E_z)`**: the automorphisms of `E_z` fixing `0` are the endomorphisms of
degree 1. -/
def stabilizerEquivAut (z : ℍ) :
    stabilizer SL(2, ℤ) z ≃ {v : Fin 4 → ℤ // v ∈ homLattice (z : ℂ) z ∧ degree v = 1} where
  toFun := autOfStab
  invFun v := ⟨matOfAut v.1 v.2.2, by
    rw [mem_stabilizer_iff, smul_eq_self_iff_mem, homOfMatrix_matOfAut]
    exact v.2.1⟩
  left_inv γ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv v := Subtype.ext (homOfMatrix_matOfAut v.1 v.2.2)

/-- **`E_i` has exactly 4 automorphisms** (`±1`, `±i`). -/
theorem card_aut_I :
    Nat.card {v : Fin 4 → ℤ // v ∈ homLattice ((UpperHalfPlane.I : ℍ) : ℂ) (UpperHalfPlane.I : ℍ) ∧
      degree v = 1} = 4 := by
  rw [← Nat.card_congr (stabilizerEquivAut UpperHalfPlane.I)]
  exact TauCeti.ModularGroup.card_stabilizer_I

/-- **`E_ρ` has exactly 6 automorphisms** (`±1`, `±ρ`, `±ρ²`). -/
theorem card_aut_rho :
    Nat.card {v : Fin 4 → ℤ // v ∈ homLattice ((ρ : ℍ) : ℂ) (ρ : ℍ) ∧ degree v = 1} = 6 := by
  rw [← Nat.card_congr (stabilizerEquivAut ρ)]
  exact TauCeti.ModularGroup.card_stabilizer_ρ

/-- **Away from the orbits of the two corners, `E_z` has only the automorphisms `±1`.** -/
theorem card_aut_of_orbit_ne (z : ℍ)
    (hi : (⟦z⟧ : orbitRel.Quotient SL(2, ℤ) ℍ) ≠ ⟦UpperHalfPlane.I⟧)
    (hρ : (⟦z⟧ : orbitRel.Quotient SL(2, ℤ) ℍ) ≠ ⟦ρ⟧) :
    Nat.card {v : Fin 4 → ℤ // v ∈ homLattice (z : ℂ) z ∧ degree v = 1} = 2 := by
  rw [← Nat.card_congr (stabilizerEquivAut z)]
  exact TauCeti.ModularGroup.card_stabilizer_eq_two_of_orbit_ne_I_of_orbit_ne_ρ z hi hρ

/-! ### The graph of an automorphism -/

/-- `Γ_γ`, the graph of the automorphism `u = cz + d`. -/
def graphAut (γ : Matrix (Fin 2) (Fin 2) ℤ) : L6 := graphClass (homOfMatrix γ)

/-- **`Γ_γ² = 0`.** -/
theorem inter_graphAut_self (γ : Matrix (Fin 2) (Fin 2) ℤ) : inter (graphAut γ) (graphAut γ) = 0 :=
  inter_graphClass_self _

/-- **`(E × 0)·Γ_γ = deg u = 1`.** -/
theorem inter_classEx0_graphAut (γ : SL(2, ℤ)) : inter classEx0 (graphAut γ) = 1 := by
  rw [graphAut, inter_classEx0_graphClass, degree_homOfMatrix]
  exact γ.2

/-- **`(0 × E)·Γ_γ = 1`.** -/
theorem inter_class0xE_graphAut (γ : Matrix (Fin 2) (Fin 2) ℤ) : inter class0xE (graphAut γ) = 1 :=
  inter_class0xE_graphClass _

/-- **`Δ·Γ_γ = deg(1 − u) = 2 − tr γ`.** -/
theorem inter_classDiag_graphAut (γ : SL(2, ℤ)) :
    inter classDiag (graphAut γ) = 2 - (γ : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  rw [graphAut, ← graphClass_one, inter_graphClass, degree_one_sub_homOfMatrix, γ.2]
  ring

/-- **For `γ ≠ ±1` fixing a point, `Δ·Γ_γ ∈ {1, 2, 3}`** (`|tr γ| ≤ 1`). -/
theorem inter_classDiag_graphAut_mem {γ : SL(2, ℤ)} {z : ℍ} (hz : γ • z = z)
    (hγ : γ ∉ Subgroup.center SL(2, ℤ)) :
    inter classDiag (graphAut γ) = 1 ∨ inter classDiag (graphAut γ) = 2 ∨
      inter classDiag (graphAut γ) = 3 := by
  have ht := TauCeti.ModularGroup.trace_sq_lt_four_of_smul_eq_self_of_not_mem_center hz hγ
  rw [inter_classDiag_graphAut]
  have h1 : (γ : Matrix (Fin 2) (Fin 2) ℤ).trace < 2 := by nlinarith
  have h2 : -2 < (γ : Matrix (Fin 2) (Fin 2) ℤ).trace := by nlinarith
  omega

/-- The number `u = d + cz` of `homOfMatrix γ`: the automorphy factor. -/
theorem automorphy (γ : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) :
    ((homOfMatrix γ 0 : ℤ) : ℂ) + (homOfMatrix γ 1 : ℤ) * z = γ 1 0 * z + γ 1 1 := by
  simp [homOfMatrix]
  ring

/-! ### The square corner -/

theorem S_smul_I : S • UpperHalfPlane.I = UpperHalfPlane.I := by
  rw [stabilizer_I]
  simp

/-- **`S` has order 4.** -/
theorem orderOf_S : orderOf S = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 1) <;> decide

theorem homOfMatrix_S : homOfMatrix S = ![0, 1, -1, 0] := by
  ext i
  fin_cases i <;> simp [homOfMatrix, coe_S]

/-- **The automorphy factor of `S` at `i` is `i`, a primitive fourth root of unity.** -/
theorem automorphy_S :
    ((homOfMatrix S 0 : ℤ) : ℂ) + (homOfMatrix S 1 : ℤ) * ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I ∧
      IsPrimitiveRoot Complex.I 4 := by
  refine ⟨?_, Complex.isPrimitiveRoot_I⟩
  rw [homOfMatrix_S]
  simp

/-- **`Γ_S` is S43's graph of `i`.** -/
theorem graphAut_S : graphAut S = classGraphI := by
  rw [graphAut, homOfMatrix_S, graphClass_I]

/-- **`Δ·Γ_S = 2`.** -/
theorem inter_classDiag_graphAut_S : inter classDiag (graphAut S) = 2 := by
  rw [inter_classDiag_graphAut, coe_S, Matrix.trace_fin_two_of]
  norm_num

/-! ### The hexagonal corner -/

/-- **Mathlib's `ρ` is Zeta12's `rho`.** -/
theorem coe_rho : ((ρ : ℍ) : ℂ) = rho := by
  apply Complex.ext <;> simp [rho, UpperHalfPlane.ρ]

theorem ST_smul_rho : (S * T) • ρ = ρ := by
  rw [stabilizer_ρ]
  simp

/-- **`ST` has order 6.** -/
theorem orderOf_ST : orderOf (S * T) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
  interval_cases m <;> decide

/-- **`(ST)²` has order 3.** -/
theorem orderOf_ST_sq : orderOf ((S * T) ^ 2) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime <;> decide

theorem homOfMatrix_ST : homOfMatrix (S * T) = ![1, 1, -1, 0] := by
  ext i
  fin_cases i <;> simp [homOfMatrix, coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two]

theorem homOfMatrix_ST_sq : homOfMatrix ((S * T) ^ 2) = rhoHom := by
  ext i
  fin_cases i <;> simp [homOfMatrix, coe_S, coe_T, pow_two, Matrix.mul_apply, Fin.sum_univ_two, rhoHom]

/-- **The automorphy factor of `ST` at `ρ` is `ρ + 1 = −ρ²`, a primitive sixth root of unity.** -/
theorem automorphy_ST :
    ((homOfMatrix (S * T) 0 : ℤ) : ℂ) + (homOfMatrix (S * T) 1 : ℤ) * ((ρ : ℍ) : ℂ) = (ρ : ℂ) + 1 ∧
      IsPrimitiveRoot ((ρ : ℂ) + 1) 6 := by
  refine ⟨?_, isPrimitiveRoot_ρ_add_one⟩
  rw [homOfMatrix_ST]
  simp
  ring

/-- **The automorphy factor of `(ST)²` at `ρ` is `ρ`.** -/
theorem automorphy_ST_sq :
    ((homOfMatrix ((S * T) ^ 2) 0 : ℤ) : ℂ) + (homOfMatrix ((S * T) ^ 2) 1 : ℤ) * ((ρ : ℍ) : ℂ) =
      (ρ : ℂ) := by
  rw [homOfMatrix_ST_sq]
  simp [rhoHom]

/-- **`Γ_{(ST)²}` is Zeta12's graph of `ρ`.** -/
theorem graphAut_ST_sq : graphAut ((S * T) ^ 2) = classGraphRho := by
  rw [graphAut, homOfMatrix_ST_sq, classGraphRho]

/-- **`Δ·Γ_{(ST)²} = deg(1 − ρ) = 3`.** -/
theorem inter_classDiag_graphAut_ST_sq : inter classDiag (graphAut ((S * T) ^ 2)) = 3 := by
  rw [graphAut_ST_sq, inter_classDiag_classGraphRho]

/-- **`Δ·Γ_{ST} = deg(1 − (ρ + 1)) = deg(−ρ) = 1`.** -/
theorem inter_classDiag_graphAut_ST : inter classDiag (graphAut (S * T)) = 1 := by
  rw [graphAut, ← graphClass_one, inter_graphClass, homOfMatrix_ST]
  simp [degree]

/-- **The corners in one statement.** `S` (order 4) and `(ST)²` (order 3, in `⟨ST⟩` of order 6)
fix `i` and `ρ`; their graphs are the fourth curves `Γ_i`, `Γ_ρ`, graphs of automorphisms, with
`Γ² = 0` and `Δ·Γ = deg(1 − u) = 2 − tr = 2` and `3`. -/
theorem corners_stabilisers :
    S • UpperHalfPlane.I = UpperHalfPlane.I ∧ orderOf S = 4 ∧ graphAut S = classGraphI ∧
      inter (graphAut S) (graphAut S) = 0 ∧ inter classDiag (graphAut S) = 2 ∧
      (S * T) • ρ = ρ ∧ orderOf (S * T) = 6 ∧ orderOf ((S * T) ^ 2) = 3 ∧
      graphAut ((S * T) ^ 2) = classGraphRho ∧
      inter (graphAut ((S * T) ^ 2)) (graphAut ((S * T) ^ 2)) = 0 ∧
      inter classDiag (graphAut ((S * T) ^ 2)) = 3 ∧ inter classDiag (graphAut (S * T)) = 1 :=
  ⟨S_smul_I, orderOf_S, graphAut_S, inter_graphAut_self _, inter_classDiag_graphAut_S, ST_smul_rho,
    orderOf_ST, orderOf_ST_sq, graphAut_ST_sq, inter_graphAut_self _, inter_classDiag_graphAut_ST_sq,
    inter_classDiag_graphAut_ST⟩

end TauTrack.Corners.FourCurves
