import TauTrack.S51.ProductIntersection
import TauTrack.S52.KleinBridge
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The lattice `H² = Λ²ℤ⁴` of an abelian surface: even, unimodular, of signature `(3, 3)`

`H₂(A, ℤ) = Λ²H₁` for a complex torus `A = ℂ²/Λ`, with S42's Plücker coordinates
`12, 13, 14 | 34, 24, 23` (`inl 0, inl 1, inl 2 | inr 0, inr 1, inr 2`) and S51's intersection number
`inter x y = −wedgeZ x y`, the coefficient of `x ∧ y` against the complex orientation
`e₁ ∧ e₃ ∧ e₂ ∧ e₄`:
`x·y = x₁₃y₂₄ + x₂₄y₁₃ − x₁₂y₃₄ − x₃₄y₁₂ − x₁₄y₂₃ − x₂₃y₁₄`.

* `inter_self`, `even_inter_self`: **the lattice is even**: `x² = 2(x₁₃x₂₄ − x₁₂x₃₄ − x₁₄x₂₃)`.
* `inter_eq_dotProduct`, `interDual_interDual`, `inter_perfect`: **the lattice is unimodular**: the
  pairing is the dot product after the involution `interDual`, so every linear form `φ` on `Λ²ℤ⁴` is
  `inter x ·` for exactly one `x`. `interGram_mul_self`: the Gram matrix is its own inverse, and
  `det_interGram`: its determinant is `−1`.
* `inter_hyperbolicBasis`: **`Λ²ℤ⁴ ≅ U³`**: the basis `(e₁₃, e₂₄)`, `(e₁₂, −e₃₄)`, `(e₁₄, −e₂₃)` splits
  the lattice into three hyperbolic planes.
* `interQF`, `sigPos_interQF`, `sigNeg_interQF`: **the signature is `(3, 3)`** (Mathlib's `sigPos`,
  `sigNeg`, by Sylvester's law of inertia, `QuadraticForm.sigPos_of_equiv_weightedSumSquares`).
  `inter_positiveFrame`: the positive part is spanned over `ℚ` by `e₁₃ + e₂₄ = [E × 0] + [0 × E]`,
  `e₁₂ − e₃₄` and `e₁₄ − e₂₃`, the last two being the transcendental lattice of `E_i × E_i`
  (`Corners.lean`).
* **The Klein quadric** (`Siegel/KleinQuadric.lean`, `S52/KleinBridge.lean`):
  `inter_kleinToLatticeEquiv`: `inter` is minus the polar form `pfPair` of the Pfaffian in Klein's
  coordinates, and `inter_self_kleinToLatticeEquiv`: `x² = −2 Pf(x)`. The decomposable classes
  `u ∧ v` are the isotropic vectors on the Klein quadric (`pf_pluckerVec`).
* `inter_pluckerZ`: **the intersection number of two real 2-tori is a determinant**:
  `(u ∧ v)·(u′ ∧ v′) = det(u, v, u′, v′)` in the complex-oriented basis `e₁, e₃, e₂, e₄`.

Classical: the cup product on `H²` of a complex torus of dimension 2 is the wedge product into
`Λ⁴ ≅ ℤ`; `H²` is the even unimodular lattice `U³` (e.g. Barth–Hulek–Peters–Van de Ven, *Compact
complex surfaces*, I.2 and V.3).
-/

namespace TauTrack.Corners.FourCurves

open TauTrack.S42 TauTrack.S43 TauTrack.S51 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Sum
open TauTrack.Siegel.KleinQuadric TauTrack.S52.KleinBridge

/-- `Λ²ℤ⁴` in S42's Plücker coordinates `12, 13, 14 | 34, 24, 23`. -/
abbrev L6 := StandardWeightOne.Lattice (Fin 3)

/-! ### Even -/

/-- `x² = 2(x₁₃x₂₄ − x₁₂x₃₄ − x₁₄x₂₃)`. -/
theorem inter_self (x : L6) :
    inter x x = 2 * (x (inl 1) * x (inr 1) - x (inl 0) * x (inr 0) - x (inl 2) * x (inr 2)) := by
  rw [inter_apply]
  ring

/-- **`Λ²ℤ⁴` is even.** -/
theorem even_inter_self (x : L6) : Even (inter x x) :=
  ⟨x (inl 1) * x (inr 1) - x (inl 0) * x (inr 0) - x (inl 2) * x (inr 2), by rw [inter_self]; ring⟩

/-- `inter` is symmetric and bilinear. -/
theorem inter_add_left (x y z : L6) : inter (x + y) z = inter x z + inter y z := by
  simp only [inter_apply, Pi.add_apply]
  ring

theorem inter_smul_left (c : ℤ) (x z : L6) : inter (c • x) z = c * inter x z := by
  simp only [inter_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem inter_add_right (x y z : L6) : inter x (y + z) = inter x y + inter x z := by
  rw [inter_comm, inter_add_left, inter_comm y, inter_comm z]

theorem inter_smul_right (c : ℤ) (x z : L6) : inter x (c • z) = c * inter x z := by
  rw [inter_comm, inter_smul_left, inter_comm]

theorem inter_neg_left (x z : L6) : inter (-x) z = -inter x z := by
  simp only [inter_apply, Pi.neg_apply]
  ring

theorem inter_sub_left (x y z : L6) : inter (x - y) z = inter x z - inter y z := by
  simp only [inter_apply, Pi.sub_apply]
  ring

theorem inter_sub_right (x y z : L6) : inter x (y - z) = inter x y - inter x z := by
  rw [inter_comm, inter_sub_left, inter_comm y, inter_comm z]

/-! ### Unimodular -/

/-- The signs pairing `12 ↔ 34`, `13 ↔ 24`, `14 ↔ 23`. -/
def interSign : Fin 3 → ℤ := ![-1, 1, -1]

/-- The involution `x ↦ x^∨` with `inter x y = x^∨ · y`: `(x^∨)₁₂ = −x₃₄`, `(x^∨)₁₃ = x₂₄`, … -/
def interDual (x : L6) : L6 :=
  Sum.elim (fun j ↦ interSign j * x (inr j)) (fun j ↦ interSign j * x (inl j))

/-- **The intersection pairing is the dot product with `x^∨`.** -/
theorem inter_eq_dotProduct (x y : L6) : inter x y = ∑ i, interDual x i * y i := by
  simp [inter_apply, interDual, interSign, Fintype.sum_sum_type, Fin.sum_univ_three]
  ring

/-- `x ↦ x^∨` is an involution. -/
theorem interDual_interDual (x : L6) : interDual (interDual x) = x := by
  funext i
  rcases i with j | j <;> fin_cases j <;> simp [interDual, interSign]

/-- **Unimodularity**: every linear form on `Λ²ℤ⁴` is `inter x ·` for exactly one `x`. -/
theorem inter_perfect (φ : L6 →ₗ[ℤ] ℤ) : ∃! x : L6, ∀ y, inter x y = φ y := by
  classical
  refine ⟨interDual (fun i ↦ φ (fun j ↦ if i = j then 1 else 0)), ?_, ?_⟩
  · intro y
    rw [inter_eq_dotProduct, interDual_interDual, LinearMap.pi_apply_eq_sum_univ φ y]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  · intro x hx
    have h : ∀ i, interDual x i = φ (fun j ↦ if i = j then 1 else 0) := fun i ↦ by
      have := hx (fun j ↦ if i = j then 1 else 0)
      rw [inter_eq_dotProduct] at this
      simpa using this
    rw [← interDual_interDual x]
    congr 1
    funext i
    exact h i

/-- The Gram matrix of the standard basis. -/
def interGram : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ :=
  Matrix.of fun i j ↦ inter (Pi.single i 1) (Pi.single j 1)

theorem interGram_apply (i j : Fin 3 ⊕ Fin 3) : interGram i j = interDual (Pi.single i 1) j := by
  rw [interGram, Matrix.of_apply, inter_eq_dotProduct]
  simp [Pi.single_apply]

/-- **The Gram matrix is its own inverse.** -/
theorem interGram_mul_self : interGram * interGram = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, interGram_apply, interDual, interSign, Pi.single_apply]

theorem isUnit_det_interGram : IsUnit interGram.det :=
  Matrix.isUnit_det_of_left_inverse interGram_mul_self

/-- The Gram matrix in Klein's ordering `12, 13, 14, 23, 24, 34`: antidiagonal. -/
theorem interGram_reindex :
    interGram.submatrix kleinToWeightTwoIndex kleinToWeightTwoIndex =
      !![0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0; 0, 0, 0, -1, 0, 0; 0, 0, -1, 0, 0, 0;
        0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interGram_apply, interDual, interSign, kleinToWeightTwoIndex, Pi.single_apply]

/-- **The determinant of the intersection form on `Λ²ℤ⁴` is `−1`.** -/
theorem det_interGram : interGram.det = -1 := by
  have h := Matrix.det_submatrix_equiv_self kleinToWeightTwoIndex interGram
  rw [← h, interGram_reindex]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix_apply]

/-! ### `U³` and the signature -/

/-- The hyperbolic basis: `(e₁₃, e₂₄)`, `(e₁₂, −e₃₄)`, `(e₁₄, −e₂₃)`, indexed by `inl k`, `inr k`. -/
def hyperbolicBasis : Fin 3 ⊕ Fin 3 → L6 :=
  Sum.elim ![Pi.single (inl 1) 1, Pi.single (inl 0) 1, Pi.single (inl 2) 1]
    ![Pi.single (inr 1) 1, -Pi.single (inr 0) 1, -Pi.single (inr 2) 1]

/-- **`Λ²ℤ⁴ = U ⊕ U ⊕ U`**: `inl k · inr k = 1` and every other product vanishes. -/
theorem inter_hyperbolicBasis (i j : Fin 3 ⊕ Fin 3) :
    inter (hyperbolicBasis i) (hyperbolicBasis j) =
      if (∃ k, i = inl k ∧ j = inr k) ∨ (∃ k, i = inr k ∧ j = inl k) then 1 else 0 := by
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [hyperbolicBasis, inter_apply]

/-- The intersection form on `Λ²ℚ⁴`. -/
def interQ (x y : Fin 3 ⊕ Fin 3 → ℚ) : ℚ :=
  ∑ j, (interSign j : ℚ) * (x (inl j) * y (inr j) + x (inr j) * y (inl j))

theorem interQ_intCast (x y : L6) :
    interQ (fun i ↦ (x i : ℚ)) (fun i ↦ (y i : ℚ)) = inter x y := by
  rw [inter_apply]
  simp [interQ, interSign, Fin.sum_univ_three]
  ring

/-- **The intersection form as a quadratic form over `ℚ`.** -/
def interQF : QuadraticForm ℚ (Fin 3 ⊕ Fin 3 → ℚ) :=
  LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂ ℚ interQ
      (fun x y z ↦ by simp only [interQ, Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext; ring)
      (fun c x y ↦ by
        simp only [interQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; ring)
      (fun x y z ↦ by simp only [interQ, Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext; ring)
      (fun c x y ↦ by
        simp only [interQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; ring))

theorem interQF_apply (x : Fin 3 ⊕ Fin 3 → ℚ) : interQF x = interQ x x :=
  LinearMap.BilinMap.toQuadraticMap_apply _ _

/-- The weights `±1`: `(inl j, inr j) ↦ (s_j, −s_j)`, `s = (−1, 1, −1)`. -/
def sigWeights : Fin 3 ⊕ Fin 3 → ℚ :=
  Sum.elim (fun j ↦ (interSign j : ℚ)) (fun j ↦ -(interSign j : ℚ))

/-- `u_j = x_{inl j} + x_{inr j}`, `v_j = x_{inl j} − x_{inr j}`: `2 x_l x_r = (u² − v²)/2`. -/
def diagEquiv : (Fin 3 ⊕ Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 ⊕ Fin 3 → ℚ) where
  toFun x := Sum.elim (fun j ↦ (x (inl j) + x (inr j)) / 2) (fun j ↦ (x (inl j) - x (inr j)) / 2)
  invFun z := Sum.elim (fun j ↦ z (inl j) + z (inr j)) (fun j ↦ z (inl j) - z (inr j))
  map_add' x y := by
    funext i
    rcases i with j | j <;> simp <;> ring
  map_smul' c x := by
    funext i
    rcases i with j | j <;> simp <;> ring
  left_inv x := by
    funext i
    rcases i with j | j <;> simp <;> ring
  right_inv z := by
    funext i
    rcases i with j | j <;> simp

/-- **`(Λ²ℚ⁴, ·)` is a weighted sum of three positive and three negative squares** (weights `±2`
after scaling: `2x_l x_r = 2(u² − v²)` with `u, v = (x_l ± x_r)/2`). -/
def interQFIsometry :
    interQF.IsometryEquiv (QuadraticMap.weightedSumSquares ℚ (fun i ↦ 2 * sigWeights i)) where
  __ := diagEquiv
  map_app' x := by
    rw [QuadraticMap.weightedSumSquares_apply, interQF_apply]
    simp [diagEquiv, interQ, sigWeights, interSign, Fintype.sum_sum_type, Fin.sum_univ_three]
    ring

theorem ncard_pos_weights : {i | 0 < 2 * sigWeights i}.ncard = 3 := by
  have : {i | 0 < 2 * sigWeights i} = {inl 1, inr 0, inr 2} := by
    ext i
    rcases i with j | j <;> fin_cases j <;> norm_num [sigWeights, interSign]
  rw [this, Set.ncard_eq_toFinset_card']
  rfl

theorem ncard_neg_weights : {i | 2 * sigWeights i < 0}.ncard = 3 := by
  have : {i | 2 * sigWeights i < 0} = {inl 0, inl 2, inr 1} := by
    ext i
    rcases i with j | j <;> fin_cases j <;> norm_num [sigWeights, interSign]
  rw [this, Set.ncard_eq_toFinset_card']
  rfl

/-- **The signature of `H²` is `(3, 3)`: positive index 3.** -/
theorem sigPos_interQF : sigPos interQF = 3 := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨interQFIsometry⟩, ncard_pos_weights]

/-- **The signature of `H²` is `(3, 3)`: negative index 3.** -/
theorem sigNeg_interQF : sigNeg interQF = 3 := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨interQFIsometry⟩, ncard_neg_weights]

/-- **`H²` is even, unimodular, of signature `(3, 3)`.** -/
theorem H2_even_unimodular_signature :
    (∀ x : L6, Even (inter x x)) ∧ interGram.det = -1 ∧
      (∀ φ : L6 →ₗ[ℤ] ℤ, ∃! x : L6, ∀ y, inter x y = φ y) ∧
      sigPos interQF = 3 ∧ sigNeg interQF = 3 :=
  ⟨even_inter_self, det_interGram, inter_perfect, sigPos_interQF, sigNeg_interQF⟩

/-- A positive frame: `e₁₃ + e₂₄` (the polarisation `[E × 0] + [0 × E]`), `e₁₂ − e₃₄`, `e₁₄ − e₂₃`,
each of square 2 and mutually orthogonal; with `e₁₃ − e₂₄`, `e₁₂ + e₃₄`, `e₁₄ + e₂₃` (square `−2`)
they form an orthogonal basis of `Λ²ℚ⁴`. -/
def positiveFrame : Fin 3 ⊕ Fin 3 → L6 :=
  Sum.elim ![Pi.single (inl 1) 1 + Pi.single (inr 1) 1, Pi.single (inl 0) 1 - Pi.single (inr 0) 1,
      Pi.single (inl 2) 1 - Pi.single (inr 2) 1]
    ![Pi.single (inl 1) 1 - Pi.single (inr 1) 1, Pi.single (inl 0) 1 + Pi.single (inr 0) 1,
      Pi.single (inl 2) 1 + Pi.single (inr 2) 1]

theorem inter_positiveFrame (i j : Fin 3 ⊕ Fin 3) :
    inter (positiveFrame i) (positiveFrame j) =
      if i = j then (if i.isLeft then 2 else -2) else 0 := by
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [positiveFrame, inter_apply]

/-! ### The Klein quadric and determinants -/

/-- **`inter` is minus the polar form of the Pfaffian** in Klein's coordinates. -/
theorem inter_kleinToLatticeEquiv (a b : Fin 6 → ℤ) :
    inter (kleinToLatticeEquiv a) (kleinToLatticeEquiv b) = -pfPair a b := by
  rw [inter_apply]
  simp [kleinToLatticeEquiv, kleinToWeightTwoIndex, pfPair]
  ring

/-- **`x² = −2 Pf(x)`**: the Klein quadric `Pf = 0` is the isotropic cone of `H²`. -/
theorem inter_self_kleinToLatticeEquiv (a : Fin 6 → ℤ) :
    inter (kleinToLatticeEquiv a) (kleinToLatticeEquiv a) = -2 * pf a := by
  rw [inter_kleinToLatticeEquiv]
  simp only [pfPair, pf]
  ring

/-- The complex-oriented order `e₁, e₃, e₂, e₄` of `H₁ = ℤ^{Fin 2 ⊕ Fin 2}`. -/
def cplxOrder : Fin 4 → Fin 2 ⊕ Fin 2 := ![inl 0, inr 0, inl 1, inr 1]

/-- **The intersection number of two real 2-tori is the determinant of their four spanning
vectors** in the complex-oriented basis `e₁, e₃, e₂, e₄`. -/
theorem inter_pluckerZ (u v u' v' : Fin 2 ⊕ Fin 2 → ℤ) :
    inter (pluckerZ u v) (pluckerZ u' v') =
      (Matrix.of ![u ∘ cplxOrder, v ∘ cplxOrder, u' ∘ cplxOrder, v' ∘ cplxOrder]).det := by
  rw [det_fin_four_eq, inter_apply]
  simp [pluckerZ, cplxOrder]
  ring

/-- The decomposable classes `u ∧ v` are isotropic. -/
theorem inter_pluckerZ_self (u v : Fin 2 ⊕ Fin 2 → ℤ) : inter (pluckerZ u v) (pluckerZ u v) = 0 := by
  rw [inter_self]
  simp [pluckerZ]
  ring

end TauTrack.Corners.FourCurves
