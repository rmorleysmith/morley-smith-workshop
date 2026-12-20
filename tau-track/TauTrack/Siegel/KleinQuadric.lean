module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# The Klein Quadric `Λ²(R⁴) ≃ R⁶` and Cauchy–Binet Identity

Pure-Mathlib canonical `Fin 6 → R` coordinates for the exterior square `Λ²(R⁴)` over any
commutative ring `R`, ordered lexicographically by `pluckerPair = ![(0,1), (0,2), (0,3), (1,2),
(1,3), (2,3)]`:

* `antisym`, `coords`: identification between alternating `4 × 4` matrices and `Fin 6 → R`.
* `pf`, `pfPair`: the Pfaffian quadratic form `Pf(a) = a₀a₅ − a₁a₄ + a₂a₃` and its polar form.
* `pI`, `pJ`, `pluckerPair`, `wedge2`, `act`, `actT`: the `GL₄` congruence action `A ↦ g A gᵀ`
  (and transposed `A ↦ gᵀ A g`) with matrix `Λ² g = wedge2 g` and Pfaffian equivariance
  `pf (act g a) = g.det * pf a`.
* `pluckerVec`, `pf_pluckerVec`: the decomposable bivector `u ∧ v ∈ Fin 6 → R` lying on the
  Klein quadric `Pf(u ∧ v) = 0`, equivariant under `GL₄` (`pluckerVec_mulVec`) and `GL₂`.
* `cauchyBinet` and `cauchyBinet_int`: the `2 × 2` Cauchy–Binet determinant identity
  `det ((X i)ᵀ G (X j)) = (X₀ ∧ X₁)ᵀ (Λ² G) (X₀ ∧ X₁)`.
-/

@[expose] public section

open Matrix

namespace TauTrack.Siegel.KleinQuadric

variable {R : Type*} [CommRing R]

/-- The alternating `4 × 4` matrix with Plücker coordinates `(a₁₂, a₁₃, a₁₄, a₂₃, a₂₄, a₃₄)`. -/
def antisym (a : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, a 0, a 1, a 2; -a 0, 0, a 3, a 4; -a 1, -a 3, 0, a 5; -a 2, -a 4, -a 5, 0]

/-- The Plücker coordinates of a `4 × 4` matrix: its entries above the diagonal. -/
def coords (M : Matrix (Fin 4) (Fin 4) R) : Fin 6 → R :=
  ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]

@[simp]
theorem coords_antisym (a : Fin 6 → R) : coords (antisym a) = a := by
  ext k
  fin_cases k <;> rfl

/-- **The Pfaffian**, the quadratic form of the wedge pairing on `Λ²R⁴`. -/
def pf (a : Fin 6 → R) : R := a 0 * a 5 - a 1 * a 4 + a 2 * a 3

/-- Its polar form `Pf(a + b) − Pf(a) − Pf(b)`. -/
def pfPair (a b : Fin 6 → R) : R :=
  a 0 * b 5 + a 5 * b 0 - a 1 * b 4 - a 4 * b 1 + a 2 * b 3 + a 3 * b 2

theorem pf_add (a b : Fin 6 → R) : pf (a + b) = pf a + pf b + pfPair a b := by
  simp only [pf, pfPair, Pi.add_apply]
  ring

theorem pf_smul (c : R) (a : Fin 6 → R) : pf (c • a) = c ^ 2 * pf a := by
  simp only [pf, Pi.smul_apply, smul_eq_mul]
  ring

theorem pfPair_comm (a b : Fin 6 → R) : pfPair a b = pfPair b a := by
  simp only [pfPair]
  ring

/-- `g ∈ GL₄` on `Λ²`: `A ↦ g A gᵀ` in Plücker coordinates. -/
def act (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : Fin 6 → R := coords (g * antisym a * gᵀ)

/-- Transposed `GL₄` congruence action `A ↦ gᵀ A g` in Plücker coordinates. -/
def actT (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : Fin 6 → R := coords (gᵀ * antisym a * g)

theorem actT_eq_act_transpose (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) :
    actT g a = act gᵀ a := by
  simp only [actT, act, Matrix.transpose_transpose]

/-- The first index of each Plücker coordinate `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
def pI : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- The second index of each Plücker coordinate `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
def pJ : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- The six ordered index pairs `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` of `Λ²(R⁴)`. -/
def pluckerPair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

@[simp]
theorem pluckerPair_fst (k : Fin 6) : (pluckerPair k).1 = pI k := by
  fin_cases k <;> rfl

@[simp]
theorem pluckerPair_snd (k : Fin 6) : (pluckerPair k).2 = pJ k := by
  fin_cases k <;> rfl

/-- `Λ²g`: its `(p, q)` entry is the `2 × 2` minor of `g` on the rows of `p` and columns of `q`. -/
def wedge2 (g : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun p q ↦ g (pI p) (pI q) * g (pJ p) (pJ q) - g (pI p) (pJ q) * g (pJ p) (pI q)

theorem wedge2_apply_pluckerPair (g : Matrix (Fin 4) (Fin 4) R) (a b : Fin 6) :
    wedge2 g a b =
      g (pluckerPair a).1 (pluckerPair b).1 * g (pluckerPair a).2 (pluckerPair b).2 -
        g (pluckerPair a).1 (pluckerPair b).2 * g (pluckerPair a).2 (pluckerPair b).1 := by
  simp [wedge2]

set_option maxHeartbeats 4000000 in
/-- In Plücker coordinates `A ↦ g A gᵀ` is `Λ²g`. -/
theorem act_eq (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : act g a = wedge2 g *ᵥ a := by
  ext p
  fin_cases p <;>
    simp [act, coords, antisym, wedge2, pI, pJ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_six] <;> ring

set_option maxHeartbeats 4000000 in
theorem antisym_coords_conj (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) :
    antisym (coords (g * antisym a * gᵀ)) = g * antisym a * gᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antisym, coords, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem antisym_actT (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) :
    antisym (actT g a) = gᵀ * antisym a * g := by
  rw [actT_eq_act_transpose, act, antisym_coords_conj, Matrix.transpose_transpose]

theorem act_mul (g h : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) :
    act (g * h) a = act g (act h a) := by
  rw [act, act, act, antisym_coords_conj, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem act_one (a : Fin 6 → R) : act 1 a = a := by
  ext i
  fin_cases i <;> simp [act, coords, antisym]

theorem act_add (g : Matrix (Fin 4) (Fin 4) R) (a b : Fin 6 → R) :
    act g (a + b) = act g a + act g b := by
  rw [act_eq, act_eq, act_eq, Matrix.mulVec_add]

theorem actT_one (a : Fin 6 → R) : actT 1 a = a := by
  rw [actT_eq_act_transpose, Matrix.transpose_one, act_one]

theorem actT_mul (g h : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) :
    actT (g * h) a = actT h (actT g a) := by
  rw [actT_eq_act_transpose, Matrix.transpose_mul, act_mul, ← actT_eq_act_transpose,
    ← actT_eq_act_transpose]

/-- Explicit expansion of `det` for a `4 × 4` matrix over any commutative ring. -/
theorem det_fin_four_eq (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

set_option maxHeartbeats 4000000 in
/-- **`Pf(g A gᵀ) = det g · Pf(A)`.** -/
theorem pf_act (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : pf (act g a) = g.det * pf a := by
  rw [act_eq, det_fin_four_eq]
  simp only [pf, wedge2, pI, pJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply]
  simp
  ring

/-- **`Pf(gᵀ A g) = det g · Pf(A)`.** -/
theorem pf_actT (g : Matrix (Fin 4) (Fin 4) R) (a : Fin 6 → R) : pf (actT g a) = g.det * pf a := by
  rw [actT_eq_act_transpose, pf_act, Matrix.det_transpose]

/-! ## Decomposable Bivectors (`u ∧ v`) and Cauchy–Binet -/

/-- The Plücker coordinate vector `u ∧ v ∈ Fin 6 → R` of two vectors `u, v : Fin 4 → R`. -/
def pluckerVec (u v : Fin 4 → R) : Fin 6 → R :=
  ![u 0 * v 1 - u 1 * v 0,
    u 0 * v 2 - u 2 * v 0,
    u 0 * v 3 - u 3 * v 0,
    u 1 * v 2 - u 2 * v 1,
    u 1 * v 3 - u 3 * v 1,
    u 2 * v 3 - u 3 * v 2]

theorem pluckerVec_apply (u v : Fin 4 → R) (k : Fin 6) :
    pluckerVec u v k = u (pI k) * v (pJ k) - u (pJ k) * v (pI k) := by
  fin_cases k <;> rfl

/-- Every decomposable bivector `u ∧ v` lies on the Klein quadric `Pf(u ∧ v) = 0`. -/
theorem pf_pluckerVec (u v : Fin 4 → R) : pf (pluckerVec u v) = 0 := by
  simp only [pf, pluckerVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- `GL₄` equivariance of `u ∧ v`: `(g u) ∧ (g v) = act g (u ∧ v)`. -/
theorem pluckerVec_mulVec (g : Matrix (Fin 4) (Fin 4) R) (u v : Fin 4 → R) :
    pluckerVec (g.mulVec u) (g.mulVec v) = act g (pluckerVec u v) := by
  ext k
  fin_cases k <;>
    simp [pluckerVec, act, coords, antisym, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    ring

/-- Transposed `GL₄` equivariance: `(gᵀ u) ∧ (gᵀ v) = actT g (u ∧ v)`. -/
theorem pluckerVec_mulVec_transpose (g : Matrix (Fin 4) (Fin 4) R) (u v : Fin 4 → R) :
    pluckerVec (gᵀ.mulVec u) (gᵀ.mulVec v) = actT g (pluckerVec u v) := by
  rw [actT_eq_act_transpose]
  exact pluckerVec_mulVec gᵀ u v

/-- **Cauchy–Binet Identity** over any commutative ring `R`:
`(uᵀ G u)(vᵀ G v) − (uᵀ G v)(vᵀ G u) = (u ∧ v)ᵀ (Λ² G) (u ∧ v)`. -/
theorem cauchyBinet (G : Matrix (Fin 4) (Fin 4) R) (u v : Fin 4 → R) :
    dotProduct u (G.mulVec u) * dotProduct v (G.mulVec v) -
      dotProduct u (G.mulVec v) * dotProduct v (G.mulVec u) =
      dotProduct (pluckerVec u v) ((wedge2 G).mulVec (pluckerVec u v)) := by
  simp only [dotProduct, Matrix.mulVec, wedge2, pI, pJ, pluckerVec, Matrix.of_apply,
    Fin.sum_univ_six, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Integer Cauchy–Binet Identity** for the `2 × 2` Gram matrix of `X : Fin 2 → Fin 4 → ℤ`. -/
theorem cauchyBinet_int (G : Matrix (Fin 4) (Fin 4) ℤ) (X : Fin 2 → Fin 4 → ℤ) :
    (Matrix.of fun i j : Fin 2 ↦ dotProduct (X i) (G.mulVec (X j))).det =
      dotProduct (pluckerVec (X 0) (X 1)) ((wedge2 G).mulVec (pluckerVec (X 0) (X 1))) := by
  rw [Matrix.det_fin_two]
  exact cauchyBinet G (X 0) (X 1)

end TauTrack.Siegel.KleinQuadric
