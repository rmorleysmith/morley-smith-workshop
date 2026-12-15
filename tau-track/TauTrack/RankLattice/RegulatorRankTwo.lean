/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLattice.CauchyBinet
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The rank-two regulator as a `Λ²`-value, and Gram determinants of sublattices

Let `E` be an elliptic curve over a field `K` with admissible absolute values (Tau Ceti's setting;
`K = ℚ` and number fields in practice), `M = E(K)/E(K)_tors`, and `⟨·, ·⟩` the Néron–Tate pairing
on `M` (Tau Ceti's `neronTatePairingModTorsion`, normalised so that `⟨P, P⟩ = ĥ(P)` with
`ĥ(P) = lim h(x(2ⁿP))/4ⁿ`). Tau Ceti defines `Reg(E) = |det Gram(b)|` for any basis `b` of `M`
(`regulator`, `regulator_eq_abs_det_neronTateGramMatrix`). Under Northcott finiteness for `ĥ` (an
instance over `ℚ`, from Northcott for the naive height), the Gram matrix of a basis is positive
definite (`posDef_neronTateGramMatrix`).

* `ntGram_eq_transpose_mul_mul`, `det_ntGram_eq`: for any family `Q` and basis `c`, with `A` the
  integral matrix of `Q` in `c`, `Gram(Q) = Aᵀ Gram(c) A` and `det Gram(Q) = (det A)² det Gram(c)`.
* `regulator_eq_of_basis_fin_two`, `gram_basis_fin_two_pos`, `regulator_eq_of_basis_fin_two_mk`:
  **in rank two, `Reg = ĥ(b₀) ĥ(b₁) − ⟨b₀, b₁⟩² > 0`** for a basis `b₀, b₁` of `M` (on classes or
  on representatives).
* `det_ntGram_eq_sum_plucker`, `regulator_eq_sum_plucker`: **`Reg = ĥ_{Λ²}(b₀ ∧ b₁)`**: the
  Cauchy–Binet identity of `RankLattice/CauchyBinet.lean` over `ℝ`, with `G` the Néron–Tate Gram
  matrix of any basis `c` and the integral Plücker coordinates of `b₀ ∧ b₁` in `c`. The first form
  holds for any two points, in any rank.
* `det_ntGram_eq_exteriorPower`, `regulator_eq_exteriorPower`: the same in any rank `r`, as the
  value of Mathlib's induced form `LinearMap.BilinForm.exteriorPower` on `x₀ ∧ ⋯ ∧ x_{r−1}`.
* `index_closure_range_eq_natAbs_det`, `index_closure_range_ne_zero`: for a free `ℤ`-module with
  basis `b` and an independent family `Q` of the same size, `[M : ⟨Q⟩] = |det_b Q| ≠ 0` (Mathlib's
  `Submodule.natAbs_det_basis_change`).
* `det_ntGram_eq_index_sq_mul_regulator`: **`det Gram(Q) = [M : ⟨Q⟩]² · Reg`** for an independent
  family `Q` of size the rank. This is the classical relation between the regulator and the Gram
  determinant of points generating a subgroup of finite index (J. Cremona, *Algorithms for
  Modular Elliptic Curves*, §3.5, recalled).

Experiment E3 of `docs/RANK-AND-GENUS.md` (STRUCTURES 1.302).
-/

open WeierstrassCurve WeierstrassCurve.Affine Height Matrix

namespace TauTrack.RankLattice

variable {F : Type*} [Field F] {W : Affine F} [AdmissibleAbsValues F] [DecidableEq F]
  [W.toAffine.IsElliptic]

section Gram

variable (W) in
/-- The Gram matrix of the Néron–Tate pairing on a family of points modulo torsion. -/
noncomputable def ntGram {ι : Type*} (Q : ι → PointModTorsion W) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ neronTatePairingModTorsion W (Q i) (Q j)

@[simp]
theorem ntGram_apply {ι : Type*} (Q : ι → PointModTorsion W) (i j : ι) :
    ntGram W Q i j = neronTatePairingModTorsion W (Q i) (Q j) :=
  rfl

theorem ntGram_basis {ι : Type*} (b : Module.Basis ι ℤ (PointModTorsion W)) :
    ntGram W b = neronTateGramMatrix W b := by
  ext i j
  simp

/-- **Change of family.** If `A` is the integral matrix of `Q` in the basis `c`, then
`Gram(Q) = Aᵀ Gram(c) A`. -/
theorem ntGram_eq_transpose_mul_mul {κ ι : Type*} [Fintype κ]
    (c : Module.Basis κ ℤ (PointModTorsion W)) (Q : ι → PointModTorsion W) :
    ntGram W Q = ((c.toMatrix Q).map (Int.cast : ℤ → ℝ))ᵀ * neronTateGramMatrix W c *
      (c.toMatrix Q).map (Int.cast : ℤ → ℝ) := by
  rw [neronTateGramMatrix_eq_toMatrix₂Aux]
  have h := LinearMap.toMatrix₂Aux_mul_map_basis_toMatrix (neronTatePairingModTorsion W) c c Q Q
  rw [algebraMap_int_eq, Int.coe_castRingHom] at h
  rw [h]
  ext i j
  simp

/-- **The Gram determinant of a family changes by the square of its determinant in a basis.** -/
theorem det_ntGram_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Module.Basis ι ℤ (PointModTorsion W)) (Q : ι → PointModTorsion W) :
    (ntGram W Q).det = ((c.toMatrix Q).det : ℝ) ^ 2 * (neronTateGramMatrix W c).det := by
  have h : ((c.toMatrix Q).map (Int.cast : ℤ → ℝ)).det = ((c.toMatrix Q).det : ℝ) :=
    ((Int.castRingHom ℝ).map_det (c.toMatrix Q)).symm
  rw [ntGram_eq_transpose_mul_mul c Q, det_mul, det_mul, det_transpose, h]
  ring

/-- A `2 × 2` Néron–Tate Gram determinant is `⟨Q₀, Q₀⟩⟨Q₁, Q₁⟩ − ⟨Q₀, Q₁⟩²`. -/
theorem det_ntGram_fin_two (Q : Fin 2 → PointModTorsion W) :
    (ntGram W Q).det = neronTatePairingModTorsion W (Q 0) (Q 0) *
      neronTatePairingModTorsion W (Q 1) (Q 1) - neronTatePairingModTorsion W (Q 0) (Q 1) ^ 2 := by
  rw [det_fin_two, ntGram_apply, ntGram_apply, ntGram_apply, ntGram_apply,
    neronTatePairingModTorsion_comm (Q 1) (Q 0)]
  ring

/-- The Plücker coordinates of an integral matrix, read in `ℝ`. -/
theorem plucker2_map_intCast {κ : Type*} (A : Matrix κ (Fin 2) ℤ) (ij : κ × κ) :
    plucker2 (A.map (Int.cast : ℤ → ℝ)) ij = ((plucker2 A ij : ℤ) : ℝ) := by
  rw [← Prod.mk.eta (p := ij), plucker2_apply, plucker2_apply]
  push_cast
  rfl

/-- **The Gram determinant of two points as a `Λ²`-value**, in any rank. If `c` is a basis of
`E(K)/E(K)_tors` and `Q₀, Q₁` have integral coordinates `X = [Q₀ Q₁]` in `c`, then
`⟨Q₀, Q₀⟩⟨Q₁, Q₁⟩ − ⟨Q₀, Q₁⟩² = ∑_{i<j, k<l} p_{ij}(X) (G_{ik} G_{jl} − G_{il} G_{jk}) p_{kl}(X)`
with `G` the Néron–Tate Gram matrix of `c` and `p_{ij}(X) ∈ ℤ` the Plücker coordinates of
`Q₀ ∧ Q₁` in the basis `c_i ∧ c_j` (`i < j`) of `Λ²`. -/
theorem det_ntGram_eq_sum_plucker {κ : Type*} [Fintype κ] [LinearOrder κ]
    (c : Module.Basis κ ℤ (PointModTorsion W)) (Q : Fin 2 → PointModTorsion W) :
    (ntGram W Q).det =
      ∑ ij ∈ {ij : κ × κ | ij.1 < ij.2}, ∑ kl ∈ {kl : κ × κ | kl.1 < kl.2},
        ((plucker2 (c.toMatrix Q) ij : ℤ) : ℝ) *
          (neronTateGramMatrix W c ij.1 kl.1 * neronTateGramMatrix W c ij.2 kl.2 -
            neronTateGramMatrix W c ij.1 kl.2 * neronTateGramMatrix W c ij.2 kl.1) *
          ((plucker2 (c.toMatrix Q) kl : ℤ) : ℝ) := by
  rw [ntGram_eq_transpose_mul_mul c, det_transpose_mul_mul_eq_sum_plucker]
  simp_rw [plucker2_map_intCast]

/-- **The Gram determinant of `n` points as a value of Mathlib's `Λⁿ` form.** With `x i ∈ ℝ^κ` the
coordinates of `Q i` in the basis `c`, `det Gram(Q) = (Λⁿ G)(x₀ ∧ ⋯ ∧ x_{n−1}, x₀ ∧ ⋯ ∧ x_{n−1})`,
where `G` is the Néron–Tate Gram matrix of `c` read as a bilinear form on `ℝ^κ` and `Λⁿ G` is
`LinearMap.BilinForm.exteriorPower`. -/
theorem det_ntGram_eq_exteriorPower {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Module.Basis κ ℤ (PointModTorsion W)) {n : ℕ} (Q : Fin n → PointModTorsion W) :
    (ntGram W Q).det =
      (Matrix.toBilin' (neronTateGramMatrix W c)).exteriorPower n
        (exteriorPower.ιMulti ℝ n fun i k ↦ (c.repr (Q i) k : ℝ))
        (exteriorPower.ιMulti ℝ n fun i k ↦ (c.repr (Q i) k : ℝ)) := by
  rw [LinearMap.BilinForm.bilinForm_ιMulti_ιMulti, ← det_transpose, ntGram_eq_transpose_mul_mul c]
  congr 1
  ext i j
  simp [Matrix.toBilin'_apply, Matrix.mul_apply, Module.Basis.toMatrix_apply, Finset.sum_mul]
  exact Finset.sum_comm

end Gram

section Regulator

variable [Module.Finite ℤ (PointModTorsion W)] [Northcott (Point.canonicalHeight (W := W))]

/-- Under Northcott finiteness the Gram determinant of any finite basis is the regulator (it is
positive, so the absolute value in the definition is not needed). -/
theorem regulator_eq_det_neronTateGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ (PointModTorsion W)) :
    regulator W = (neronTateGramMatrix W b).det := by
  rw [regulator_eq_abs_det_neronTateGramMatrix W b,
    abs_of_pos (posDef_neronTateGramMatrix W b).det_pos]

/-- **The rank-two regulator.** For a basis `b₀, b₁` of `E(K)/E(K)_tors`,
`Reg = ⟨b₀, b₀⟩⟨b₁, b₁⟩ − ⟨b₀, b₁⟩²`. -/
theorem regulator_eq_of_basis_fin_two (b : Module.Basis (Fin 2) ℤ (PointModTorsion W)) :
    regulator W = neronTatePairingModTorsion W (b 0) (b 0) *
      neronTatePairingModTorsion W (b 1) (b 1) - neronTatePairingModTorsion W (b 0) (b 1) ^ 2 := by
  rw [regulator_eq_det_neronTateGramMatrix b, ← ntGram_basis, det_ntGram_fin_two]

/-- **The rank-two regulator is positive**: `⟨b₀, b₀⟩⟨b₁, b₁⟩ − ⟨b₀, b₁⟩² > 0` on a basis. -/
theorem gram_basis_fin_two_pos (b : Module.Basis (Fin 2) ℤ (PointModTorsion W)) :
    0 < neronTatePairingModTorsion W (b 0) (b 0) * neronTatePairingModTorsion W (b 1) (b 1) -
      neronTatePairingModTorsion W (b 0) (b 1) ^ 2 := by
  rw [← regulator_eq_of_basis_fin_two b]
  exact regulator_pos W

/-- **The rank-two regulator on representatives.** If `b i` is the class of the point `P i`, then
`Reg = ĥ(P₀) ĥ(P₁) − ⟨P₀, P₁⟩²`. -/
theorem regulator_eq_of_basis_fin_two_mk (b : Module.Basis (Fin 2) ℤ (PointModTorsion W))
    (P : Fin 2 → W.Point) (hP : ∀ i, b i = Submodule.Quotient.mk (P i)) :
    regulator W = (P 0).canonicalHeight * (P 1).canonicalHeight -
      neronTatePairing W (P 0) (P 1) ^ 2 := by
  rw [regulator_eq_of_basis_fin_two b, hP, hP, neronTatePairingModTorsion_mk,
    neronTatePairingModTorsion_mk, neronTatePairingModTorsion_mk, neronTatePairing_self,
    neronTatePairing_self]

/-- **The rank-two regulator as a `Λ²`-value.** For a basis `b₀, b₁` of `E(K)/E(K)_tors` and any
basis `c`, `Reg = ∑_{i<j, k<l} p_{ij} (G_{ik} G_{jl} − G_{il} G_{jk}) p_{kl}` with `G` the Néron–Tate
Gram matrix of `c` and `p_{ij} ∈ ℤ` the Plücker coordinates of `b₀ ∧ b₁` in `c`: the regulator is
`ĥ_{Λ²}(b₀ ∧ b₁)`. -/
theorem regulator_eq_sum_plucker {κ : Type*} [Fintype κ] [LinearOrder κ]
    (c : Module.Basis κ ℤ (PointModTorsion W)) (b : Module.Basis (Fin 2) ℤ (PointModTorsion W)) :
    regulator W =
      ∑ ij ∈ {ij : κ × κ | ij.1 < ij.2}, ∑ kl ∈ {kl : κ × κ | kl.1 < kl.2},
        ((plucker2 (c.toMatrix b) ij : ℤ) : ℝ) *
          (neronTateGramMatrix W c ij.1 kl.1 * neronTateGramMatrix W c ij.2 kl.2 -
            neronTateGramMatrix W c ij.1 kl.2 * neronTateGramMatrix W c ij.2 kl.1) *
          ((plucker2 (c.toMatrix b) kl : ℤ) : ℝ) := by
  rw [regulator_eq_det_neronTateGramMatrix b, ← ntGram_basis, det_ntGram_eq_sum_plucker c]

/-- **The regulator in any rank `r` as a `Λʳ`-value**, in Mathlib's exterior power:
`Reg = (Λʳ G)(x₀ ∧ ⋯ ∧ x_{r−1}, x₀ ∧ ⋯ ∧ x_{r−1})`, with `x i ∈ ℝ^κ` the coordinates of `b i` in
the basis `c`. -/
theorem regulator_eq_exteriorPower {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Module.Basis κ ℤ (PointModTorsion W)) {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (PointModTorsion W)) :
    regulator W =
      (Matrix.toBilin' (neronTateGramMatrix W c)).exteriorPower r
        (exteriorPower.ιMulti ℝ r fun i k ↦ (c.repr (b i) k : ℝ))
        (exteriorPower.ιMulti ℝ r fun i k ↦ (c.repr (b i) k : ℝ)) := by
  rw [regulator_eq_det_neronTateGramMatrix b, ← ntGram_basis, det_ntGram_eq_exteriorPower c]

end Regulator

section Index

/-- An independent family has nonzero determinant in a basis of the same size. -/
theorem det_toMatrix_ne_zero {M ι : Type*} [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ M) {Q : ι → M} (hQ : LinearIndependent ℤ Q) :
    (b.toMatrix Q).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hsum : ∑ j, v j • Q j = 0 := by
    apply b.equivFun.injective
    ext i
    have := congrFun hAv i
    simp only [mulVec, dotProduct, Module.Basis.toMatrix_apply, Pi.zero_apply] at this
    rw [map_sum, Finset.sum_apply, map_zero, Pi.zero_apply, ← this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply, mul_comm]
  exact hv (funext (Fintype.linearIndependent_iff.mp hQ v hsum))

/-- **The index of the sublattice spanned by an independent family is its determinant in a
basis**: `[M : ⟨Q⟩] = |det_b Q|`. -/
theorem index_closure_range_eq_natAbs_det {M ι : Type*} [AddCommGroup M] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℤ M) {Q : ι → M} (hQ : LinearIndependent ℤ Q) :
    (AddSubgroup.closure (Set.range Q)).index = (b.det Q).natAbs := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have h := Submodule.natAbs_det_basis_change b (Submodule.span ℤ (Set.range Q))
    (Module.Basis.span hQ)
  have hQ' : ((↑) ∘ Module.Basis.span hQ : ι → M) = Q :=
    funext fun i ↦ by simp [Module.Basis.span_apply]
  rw [hQ'] at h
  rw [h, ← Submodule.span_int_eq_addSubgroupClosure]
  rfl

/-- The sublattice spanned by an independent family of full size has finite index. -/
theorem index_closure_range_ne_zero {M ι : Type*} [AddCommGroup M] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ M) {Q : ι → M} (hQ : LinearIndependent ℤ Q) :
    (AddSubgroup.closure (Set.range Q)).index ≠ 0 := by
  rw [index_closure_range_eq_natAbs_det b hQ, Module.Basis.det_apply]
  exact Int.natAbs_ne_zero.mpr (det_toMatrix_ne_zero b hQ)

variable [Module.Finite ℤ (PointModTorsion W)] [Northcott (Point.canonicalHeight (W := W))]

/-- **Gram determinant of a sublattice.** If `Q` is an independent family in `E(K)/E(K)_tors` of
size the rank, then `det Gram(Q) = [E(K)/E(K)_tors : ⟨Q⟩]² · Reg`. -/
theorem det_ntGram_eq_index_sq_mul_regulator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → PointModTorsion W} (hQ : LinearIndependent ℤ Q)
    (hcard : Fintype.card ι = Module.finrank ℤ (PointModTorsion W)) :
    (ntGram W Q).det = ((AddSubgroup.closure (Set.range Q)).index : ℝ) ^ 2 * regulator W := by
  let b : Module.Basis ι ℤ (PointModTorsion W) :=
    (Module.finBasis ℤ (PointModTorsion W)).reindex (Fintype.equivFinOfCardEq hcard).symm
  rw [det_ntGram_eq b Q, regulator_eq_det_neronTateGramMatrix b,
    index_closure_range_eq_natAbs_det b hQ, Module.Basis.det_apply, Nat.cast_natAbs, Int.cast_abs,
    sq_abs]

end Index

end TauTrack.RankLattice
