import TauTrack.TernarySplit.Algebra
import TauTrack.TernarySplit.Glue37

/-!
# The level-37 gluing matrices are the quaternion maps `x ∧ y ↦ (x ȳ − y x̄, x̄ y − ȳ x)/n`

For each corpus ideal basis `b` of `B₃₇ = (−2, −37)_ℚ` (`basisR1 = R₁`, `basisI12_37 = I₁₂` of
norm `2`, `basisR2 = R₂`, `basisI23_37 = I₂₃`), with left order `O_l` and right order `O_r`,
the theorems `UL_X`, `UR_X` say that

  `UL b p = n · τ_l(first half of ιX p)`,  `UR b p = n · τ_r(second half of ιX p)`,

where `UL b`, `UR b` are the linear extensions to `Λ²` of `x ∧ y ↦ x ȳ − y x̄` and
`x ∧ y ↦ x̄ y − ȳ x` (`TernarySplit/Algebra.lean`), and `τ_O(y) = ∑ yₖ (bₖ₊₁ − b̄ₖ₊₁)` is the
basis `2·im(bₖ)` of Gross's lattice `S(O) = {2z − tr z : z ∈ O}`. The theorems `qnrd_tau_R1`,
`qnrd_tau_R2`, `qnrd_tau_R3` say that the reduced norm on `S(O)` is the ternary form `SA` or `SC`.
Together with `TernarySplit/Algebra.lean` (`qnrd_UL_add_UR`, `qnrd_UL_sub_UR`), this identifies
the integer gluings `glueA` … `glueD` with Gross's ternary lattices of the left and right orders.
-/

open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit

open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier TauTrack.GrossZagier.Orders37

/-- The basis `2·im(bₖ₊₁) = bₖ₊₁ − b̄ₖ₊₁` of Gross's lattice of the order with basis `b`
(`b₀ = 1`). -/
def grossBasis (b : Fin 4 → B37) : Fin 3 → B37 := fun k ↦ b k.succ - star (b k.succ)

/-- `τ(y) = ∑ yₖ·2·im(bₖ₊₁)`. -/
def tauOf (b : Fin 4 → B37) (y : Fin 3 → ℤ) : B37 := ∑ k, (y k : ℚ) • grossBasis b k

/-- The first half `(v₀, v₁, v₂)`. -/
def fstHalf (v : Fin 6 → ℤ) : Fin 3 → ℤ := ![v 0, v 1, v 2]

/-- The second half `(v₃, v₄, v₅)`. -/
def sndHalf (v : Fin 6 → ℤ) : Fin 3 → ℤ := ![v 3, v 4, v 5]

/-- The rational Plücker vector of an integer one. -/
def ratVec (p : Fin 6 → ℤ) : Fin 6 → ℚ := fun k ↦ (p k : ℚ)

/-! ## The reduced norm on Gross's lattices -/

theorem qnrd_tau_R1 (y : Fin 3 → ℤ) : qnrd (tauOf basisR1 y) = tf SA (y 0) (y 1) (y 2) := by
  simp [qnrd, tauOf, grossBasis, basisR1, Fin.sum_univ_three, LatticeCholesky.tf, SA]
  ring

theorem qnrd_tau_R2 (y : Fin 3 → ℤ) : qnrd (tauOf basisR2 y) = tf SC (y 0) (y 1) (y 2) := by
  simp [qnrd, tauOf, grossBasis, basisR2, Fin.sum_univ_three, LatticeCholesky.tf, SC]
  ring

theorem qnrd_tau_R3 (y : Fin 3 → ℤ) : qnrd (tauOf basisR3 y) = tf SC (y 0) (y 1) (y 2) := by
  simp [qnrd, tauOf, grossBasis, basisR3, basisR2, j37Conj, Fin.sum_univ_three,
    LatticeCholesky.tf, SC]
  ring

/-! ## The gluing matrices -/

theorem UL_A (p : Fin 6 → ℤ) : UL basisR1 (ratVec p) = tauOf basisR1 (fstHalf (iotaA *ᵥ p)) := by
  ext <;> simp [UL, uL, ratVec, tauOf, grossBasis, fstHalf, basisR1, iotaA, pI, pJ,
    Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three] <;> first | ring1 | (ring_nf; simp)

theorem UR_A (p : Fin 6 → ℤ) : UR basisR1 (ratVec p) = tauOf basisR1 (sndHalf (iotaA *ᵥ p)) := by
  ext <;> simp [UR, uR, ratVec, tauOf, grossBasis, sndHalf, basisR1, iotaA, pI, pJ,
    Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three] <;> first | ring1 | (ring_nf; simp)

theorem UL_B (p : Fin 6 → ℤ) :
    UL basisI12_37 (ratVec p) = (2 : ℚ) • tauOf basisR1 (fstHalf (iotaB *ᵥ p)) := by
  ext <;> simp [UL, uL, ratVec, tauOf, grossBasis, fstHalf, basisR1, basisI12_37, iotaB, pI, pJ,
    Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three] <;> ring

theorem UR_B (p : Fin 6 → ℤ) :
    UR basisI12_37 (ratVec p) = (2 : ℚ) • tauOf basisR2 (sndHalf (iotaB *ᵥ p)) := by
  ext <;> simp [UR, uR, ratVec, tauOf, grossBasis, sndHalf, basisR2, basisI12_37, iotaB, pI, pJ,
    Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three] <;> ring

theorem UL_C (p : Fin 6 → ℤ) : UL basisR2 (ratVec p) = tauOf basisR2 (fstHalf (iotaC *ᵥ p)) := by
  ext <;> simp [UL, uL, ratVec, tauOf, grossBasis, fstHalf, basisR2, iotaC, pI, pJ,
    Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three] <;> ring

theorem UR_C (p : Fin 6 → ℤ) : UR basisR2 (ratVec p) = tauOf basisR2 (sndHalf (iotaC *ᵥ p)) := by
  ext <;> simp [UR, uR, ratVec, tauOf, grossBasis, sndHalf, basisR2, iotaC, pI, pJ,
    Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three] <;> ring

theorem UL_D (p : Fin 6 → ℤ) :
    UL basisI23_37 (ratVec p) = tauOf basisR2 (fstHalf (iotaD *ᵥ p)) := by
  ext <;> simp [UL, uL, ratVec, tauOf, grossBasis, fstHalf, basisR2, basisI23_37, iotaD, pI, pJ,
    Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_three] <;> ring

theorem UR_D (p : Fin 6 → ℤ) :
    UR basisI23_37 (ratVec p) = tauOf basisR3 (sndHalf (iotaD *ᵥ p)) := by
  ext <;> simp [UR, uR, ratVec, tauOf, grossBasis, sndHalf, basisR3, basisR2, j37Conj,
    basisI23_37, iotaD, pI, pJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
    Fin.sum_univ_three] <;> ring

end TauTrack.TernarySplit
