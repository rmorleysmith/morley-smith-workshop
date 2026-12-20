module

public import TauTrack.TernarySplit.Algebra
public import TauTrack.TernarySplit.Glue
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The ternary split for any lattice between maximal orders, at any odd prime

Let `B = ℍ[ℚ, c₁, 0, c₃]` and let `I = ⊕ ℤ bᵢ` be a lattice of reduced norm `n` whose norm form
`tr (x ȳ)/n` is an even quaternary lattice `L` of level `q` (determinant `q²`), the case of a left
ideal of a maximal order of the algebra ramified at `q` and `∞`, or of its inverse times another
one. Let `τ₁`, `τ₂` be bases of Gross's ternary lattices `S(O_l)`, `S(O_r)` of the left and right
orders, with Gram matrices `S₁`, `S₂` of determinant `4q²`, and let `ι` be the integer matrix of

  `x ∧ y ↦ ((x ȳ − y x̄)/n, (x̄ y − ȳ x)/n)`,  `Λ²I → S(O_l) ⊕ S(O_r)`

in these bases. This data is a `QuatGlue q c₁ c₃`; its hypotheses are statements about the bases
alone (the `ι`-columns, the two norm forms, the determinants, and the reduction of `S₁`, `S₂`
mod `q` to `c·μᵢ²`).

* `QuatGlue.toTernaryGlue`: **every `QuatGlue` is a `TernaryGlue q`**. The identities
  `N₁ + N₂ = 2·(Λ² Gram)` and `N₁ − N₂ = κ·pf` come from `TernarySplit/Algebra.lean`; the
  coefficient is `κ = 16 c₁ c₃ det B/n² = ±4q` (`QuatGlue.kappa_sq`). The image of `ι` is cut out
  by one condition mod `2` and one mod `q`: it lies in the kernel of the reduction map, and both
  have index `2q`.
* `det_sq_of_form_sub`: **`64·(det ι)²·det S₁·det S₂ = κ⁶`** for any integer map `ι` with
  `N₁ ∘ ι − N₂ ∘ ι = κ·pf`. It is the determinant of the matrix identity
  `2·ιᵀ (S₁ ⊕ −S₂) ι = κ·P` (`P` the Gram matrix of `2·pf`), so the index of the image of `ι` is
  `|det ι| = 2q` once `det Sᵢ = 4q²` (`QuatGlue.natAbs_det_ι`). Taking the Pfaffian side of the
  split avoids the Sylvester–Franke identity `det (Λ²G) = (det G)³` (Tau Ceti's
  `Matrix.det_compound`), which the symmetric side `N₁ + N₂ = 2·(Λ² G)` would need.
* `index_range_mulVecHom`: the index of the image of an injective integer matrix is `|det|`
  (Mathlib's `Submodule.natAbs_det_equiv`).
* `QuatGlue.orbitalSum_eq`: hence, for every `m > 0`,
  **`S_L(−m) = ∑_{h² ∣ m} h·ε_q(m/h²)·R_{S₁}(m/h²)·R_{S₂}(m/h²)`**.

The sign of `μ` on the second factor is not an input: since `N₁ − N₂ ≡ 0 mod q` on the image,
`μ₁ ≡ ±μ₂` there pointwise, and a group is not the union of two proper subgroups
(`forall_dvd_add_or_forall_dvd_sub`), so one sign holds on the whole image.

Classical links (recalled): `so(4) = so(3) ⊕ so(3)`, the action of `B^× × B^×` on `B` by
`x ↦ a x b⁻¹`, and Gross's lattices `S(O) = {2x − tr x : x ∈ O}` (Gross 1987); the
Böcherer–Schulze-Pillot factorisation of Yoshida-lift coefficients. The link made here is that the
index-`2q` gluing holds for every lattice of this shape, with the index read off the Pfaffian.
-/

@[expose] public section

open Quaternion Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit

open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.PrimeLevelDuality

namespace General

/-! ## Integer linear algebra -/

/-- `y·(M x) = x·(M y)` for a symmetric matrix. -/
theorem dotProduct_mulVec_comm_of_isSymm {n : Type*} [Fintype n] {M : Matrix n n ℤ}
    (hM : M.IsSymm) (x y : n → ℤ) : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hM.eq]

/-- **Polarisation**: two symmetric integer matrices with the same quadratic form are equal. -/
theorem eq_of_quadForm_eq {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℤ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : ∀ w, w ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (B *ᵥ w)) : A = B := by
  have hpol : ∀ x y : n → ℤ, x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y) := by
    intro x y
    have h1 := h (x + y)
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h1
    have h2 := h x
    have h3 := h y
    rw [dotProduct_mulVec_comm_of_isSymm hA x y, dotProduct_mulVec_comm_of_isSymm hB x y] at h1
    linarith
  ext i j
  have := hpol (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one, single_dotProduct] using this

/-- `w·((ιᵀ M ι) w) = (ι w)·(M (ι w))`. -/
theorem dotProduct_conj_int {n : Type*} [Fintype n] (ι M : Matrix n n ℤ) (w : n → ℤ) :
    w ⬝ᵥ ((ιᵀ * M * ι) *ᵥ w) = (ι *ᵥ w) ⬝ᵥ (M *ᵥ (ι *ᵥ w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- The Gram matrix of `2·pf`. -/
def pfGram : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, -1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0]

theorem pfGram_quad (w : Fin 6 → ℤ) : w ⬝ᵥ (pfGram *ᵥ w) = 2 * pfInt w := by
  simp [pfGram, pfInt, pf, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
  ring

theorem pfGram_isSymm : pfGram.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem det_pfGram : pfGram.det = -1 := by
  simp [pfGram, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide

/-- The block-diagonal matrix `S₁ ⊕ −S₂` on `ℤ⁶`. -/
def blockD (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  !![S₁ 0 0, S₁ 0 1, S₁ 0 2, 0, 0, 0;
     S₁ 1 0, S₁ 1 1, S₁ 1 2, 0, 0, 0;
     S₁ 2 0, S₁ 2 1, S₁ 2 2, 0, 0, 0;
     0, 0, 0, -S₂ 0 0, -S₂ 0 1, -S₂ 0 2;
     0, 0, 0, -S₂ 1 0, -S₂ 1 1, -S₂ 1 2;
     0, 0, 0, -S₂ 2 0, -S₂ 2 1, -S₂ 2 2]

theorem blockD_eq (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ) :
    blockD S₁ S₂ =
      (Matrix.fromBlocks S₁ 0 0 (-S₂)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem det_blockD (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ) :
    (blockD S₁ S₂).det = -(S₁.det * S₂.det) := by
  rw [blockD_eq, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg]
  simp

theorem blockD_quad (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 6 → ℤ) :
    v ⬝ᵥ (blockD S₁ S₂ *ᵥ v) = N₁ S₁ v - N₂ S₂ v := by
  simp [blockD, N₁, N₂, LatticeCholesky.tf, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
  ring

theorem blockD_isSymm {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ} (h₁ : S₁.IsSymm) (h₂ : S₂.IsSymm) :
    (blockD S₁ S₂).IsSymm := by
  rw [blockD_eq]
  refine Matrix.IsSymm.submatrix ?_ _
  exact Matrix.IsSymm.fromBlocks h₁ (by simp) (Matrix.IsSymm.neg h₂)

/-- **`64·(det ι)²·det S₁·det S₂ = κ⁶`** whenever `N₁ ∘ ι − N₂ ∘ ι = κ·pf`: the determinant of
`2·ιᵀ (S₁ ⊕ −S₂) ι = κ·P`. -/
theorem det_sq_of_form_sub {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ} (h₁ : S₁.IsSymm) (h₂ : S₂.IsSymm)
    {ι : Matrix (Fin 6) (Fin 6) ℤ} {κ : ℤ}
    (h : ∀ w, N₁ S₁ (ι *ᵥ w) - N₂ S₂ (ι *ᵥ w) = κ * pfInt w) :
    64 * ι.det ^ 2 * S₁.det * S₂.det = κ ^ 6 := by
  have hsym : (ιᵀ * blockD S₁ S₂ * ι).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (blockD_isSymm h₁ h₂).eq, Matrix.mul_assoc]
  have hM : (2 : ℤ) • (ιᵀ * blockD S₁ S₂ * ι) = κ • pfGram := by
    refine eq_of_quadForm_eq (hsym.smul 2) (pfGram_isSymm.smul κ) fun w ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_conj_int, blockD_quad, h,
      Matrix.smul_mulVec, dotProduct_smul, pfGram_quad, smul_eq_mul, smul_eq_mul]
    ring
  have hd := congrArg Matrix.det hM
  rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_blockD, det_pfGram, Fintype.card_fin] at hd
  linear_combination -hd

/-- The image of `ι` as an additive map is the kernel of `w ↦ ι w`'s cokernel: its index is
`|det ι|`, for an injective integer matrix. -/
theorem index_range_mulVecHom {ι : Matrix (Fin 6) (Fin 6) ℤ} (hinj : Function.Injective (ι *ᵥ ·)) :
    (mulVecHom ι).range.index = ι.det.natAbs := by
  set H := (mulVecHom ι).range
  have hmem : ∀ w, ι *ᵥ w ∈ H.toIntSubmodule := fun w ↦ ⟨w, rfl⟩
  let e : (Fin 6 → ℤ) ≃+ H.toIntSubmodule :=
    AddEquiv.ofBijective
      (AddMonoidHom.mk' (fun w ↦ (⟨ι *ᵥ w, hmem w⟩ : H.toIntSubmodule))
        fun w w' ↦ by ext; simp [Matrix.mulVec_add])
      ⟨fun w w' h ↦ hinj (congrArg Subtype.val h), fun ⟨v, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩
  have hdet := Submodule.natAbs_det_equiv H.toIntSubmodule e
  have hlin : H.toIntSubmodule.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin 6 → ℤ) →+ _) =
      Matrix.toLin' ι := by
    ext w i
    rfl
  rw [hlin, LinearMap.det_toLin'] at hdet
  rw [hdet]
  rfl

/-- Injectivity of an integer matrix of nonzero determinant. -/
theorem injective_of_det_ne_zero {ι : Matrix (Fin 6) (Fin 6) ℤ} (h : ι.det ≠ 0) :
    Function.Injective (ι *ᵥ ·) :=
  injective_of_mulVec_left_inv (K := ι.adjugate) (n := ι.det)
    (fun w ↦ by rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]) h

/-! ## The reduction map -/

/-- **A group is not the union of two proper subgroups**: if `q ∣ (f + g)(f − g)` everywhere,
for additive `f`, `g`, then one sign holds everywhere. -/
theorem forall_dvd_add_or_forall_dvd_sub {M : Type*} [AddCommGroup M] {q : ℤ} (hq : Prime q)
    (f g : M → ℤ) (hf : ∀ a b, f (a + b) = f a + f b) (hg : ∀ a b, g (a + b) = g a + g b)
    (h : ∀ w, q ∣ (f w + g w) * (f w - g w)) :
    (∀ w, q ∣ f w + g w) ∨ (∀ w, q ∣ f w - g w) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
  have ha' := (hq.dvd_or_dvd (h a)).resolve_left ha
  have hb' := (hq.dvd_or_dvd (h b)).resolve_right hb
  rcases hq.dvd_or_dvd (h (a + b)) with hab | hab
  · apply ha
    have := hab.sub hb'
    rw [hf, hg] at this
    convert this using 1
    ring
  · apply hb
    have := hab.sub ha'
    rw [hf, hg] at this
    convert this using 1
    ring

/-- Every element of `ZMod 2` other than `0` is `1`. -/
theorem zmod_two_eq_one {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  revert x
  decide

/-- **The reduction map is onto** given `lam i` odd and `q ∤ mu j`; its kernel then has index
`2q`. -/
theorem index_ker_redMap {lam mu : Fin 6 → ℤ} {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {i j : Fin 6}
    (hi : ¬ 2 ∣ lam i) (hj : ¬ (q : ℤ) ∣ mu j) : (redMap lam mu q).ker.index = 2 * q := by
  have : Fact q.Prime := ⟨hq⟩
  have hpq : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq2' : ¬ (q : ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    have h2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
    have : (q : ℤ) ≠ 2 := by exact_mod_cast hq2
    omega
  have hq2'' : ¬ 2 ∣ (q : ℤ) := by
    intro hd
    have := (Int.prime_two.dvd_prime_iff_associated hpq).mp hd
    rcases Int.associated_iff.mp this with h | h
    · exact hq2 (by exact_mod_cast h.symm)
    · have : (0 : ℤ) ≤ q := by positivity
      omega
  set e : Fin 6 → ℤ := (q : ℤ) • Pi.single i 1
  set f : Fin 6 → ℤ := (2 : ℤ) • Pi.single j 1
  set u : ZMod q := ((2 * mu j : ℤ) : ZMod q)
  have hu : u ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    rcases hpq.dvd_or_dvd h0 with h | h
    · exact hq2' h
    · exact hj h
  have he : redMap lam mu q e = (1, 0) := by
    simp only [redMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, e, dotProduct_smul,
      dotProduct_single, mul_one, smul_eq_mul]
    refine Prod.ext (zmod_two_eq_one ?_) ?_
    · rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hd
      rcases Int.prime_two.dvd_or_dvd hd with h | h
      · exact hq2'' (by exact_mod_cast h)
      · exact hi h
    · simp
  have hf : redMap lam mu q f = (0, u) := by
    simp only [redMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, f, dotProduct_smul,
      dotProduct_single, mul_one, smul_eq_mul, u]
    refine Prod.ext ?_ rfl
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_right 2 _
  clear_value e f u
  have hsurj : Function.Surjective (redMap lam mu q) := by
    rintro ⟨x, y⟩
    refine ⟨(x.val : ℤ) • e + ((y * u⁻¹).val : ℤ) • f, ?_⟩
    rw [map_add, map_zsmul, map_zsmul, he, hf]
    ext
    · simp
    · simp [mul_assoc, inv_mul_cancel₀ hu]
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
    Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

/-- The parity functional `(S₁₀₀, S₁₁₁, S₁₂₂, S₂₀₀, S₂₁₁, S₂₂₂)`. -/
def diagLam (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ) : Fin 6 → ℤ :=
  ![S₁ 0 0, S₁ 1 1, S₁ 2 2, S₂ 0 0, S₂ 1 1, S₂ 2 2]

theorem par_diagLam {S₁ S₂ : Matrix (Fin 3) (Fin 3) ℤ} (h₁ : S₁.IsSymm) (h₂ : S₂.IsSymm)
    (v : Fin 6 → ℤ) : 2 ∣ N₁ S₁ v + N₂ S₂ v - diagLam S₁ S₂ ⬝ᵥ v := by
  have e1 := two_dvd_tf_sub_diag S₁ (h₁.apply 1 0) (h₁.apply 2 0) (h₁.apply 2 1) (v 0) (v 1) (v 2)
  have e2 := two_dvd_tf_sub_diag S₂ (h₂.apply 1 0) (h₂.apply 2 0) (h₂.apply 2 1) (v 3) (v 4) (v 5)
  have e : N₁ S₁ v + N₂ S₂ v - diagLam S₁ S₂ ⬝ᵥ v =
      (tf S₁ (v 0) (v 1) (v 2) - (S₁ 0 0 * v 0 + S₁ 1 1 * v 1 + S₁ 2 2 * v 2)) +
      (tf S₂ (v 3) (v 4) (v 5) - (S₂ 0 0 * v 3 + S₂ 1 1 * v 4 + S₂ 2 2 * v 5)) := by
    simp [N₁, N₂, diagLam, dotProduct, Fin.sum_univ_six]
    ring
  rw [e]
  exact e1.add e2

/-- `μ` with the sign of its second half reversed. -/
def muFlip (μ : Fin 6 → ℤ) : Fin 6 → ℤ := ![μ 0, μ 1, μ 2, -μ 3, -μ 4, -μ 5]

theorem muL_muFlip (μ v : Fin 6 → ℤ) : muL (muFlip μ) v = muL μ v := by
  simp [muL, muFlip]

theorem muR_muFlip (μ v : Fin 6 → ℤ) : muR (muFlip μ) v = -muR μ v := by
  simp [muR, muFlip]
  ring

/-! ## Quaternion gluings -/

/-- The rational vector of an integer one. -/
def toQ {n : ℕ} (w : Fin n → ℤ) : Fin n → ℚ := fun k ↦ (w k : ℚ)

/-- `Λ²(c·M) = c²·Λ²M`. -/
theorem wedge2_smul {R : Type*} [CommRing R] (c : R) (M : Matrix (Fin 4) (Fin 4) R) :
    wedge2 (c • M) = c ^ 2 • wedge2 M := by
  ext i j
  simp [wedge2]
  ring

theorem wedge2_map (M : Matrix (Fin 4) (Fin 4) ℤ) :
    (wedge2 M).map (Int.cast : ℤ → ℚ) = wedge2 (M.map (Int.cast : ℤ → ℚ)) := by
  ext i j
  simp [wedge2]

theorem cast_dotProduct_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ) :
    ((w ⬝ᵥ (M *ᵥ w) : ℤ) : ℚ) = toQ w ⬝ᵥ (M.map (Int.cast : ℤ → ℚ) *ᵥ toQ w) := by
  simp [dotProduct, Matrix.mulVec, toQ]

theorem cast_pfInt (w : Fin 6 → ℤ) : ((pfInt w : ℤ) : ℚ) = pf (toQ w) := by
  simp [pfInt, pf, toQ]

/-! ## Positivity and the reduction mod `q` of a ternary form -/

/-- The ternary form `tf S` as a dot product. -/
theorem tf_eq_dotProduct (S : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℤ) :
    tf S (y 0) (y 1) (y 2) = y ⬝ᵥ (S *ᵥ y) := by
  simp [LatticeCholesky.tf, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- **A positive definite ternary form is bounded below**: `|y|² ≤ tr(adj S)·yᵀ S y`, by
Cauchy–Schwarz against the columns of `adj S`. -/
theorem sum_sq_le_trace_adjugate_mul {S : Matrix (Fin 3) (Fin 3) ℤ} (hS : S.IsSymm)
    (hdet : 0 < S.det) (hpos : ∀ y : Fin 3 → ℤ, y ≠ 0 → 0 < y ⬝ᵥ (S *ᵥ y)) (y : Fin 3 → ℤ) :
    ∑ i, y i ^ 2 ≤ S.adjugate.trace * (y ⬝ᵥ (S *ᵥ y)) := by
  have hnn : ∀ w : Fin 3 → ℤ, 0 ≤ w ⬝ᵥ (S *ᵥ w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · exact (hpos w hw).le
  have key : ∀ i, y i ^ 2 ≤ S.adjugate i i * (y ⬝ᵥ (S *ᵥ y)) := by
    intro i
    set v := S.adjugate *ᵥ Pi.single i 1 with hv
    have hSv : S *ᵥ v = S.det • Pi.single i 1 := by
      rw [hv, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hB : y ⬝ᵥ (S *ᵥ v) = S.det * y i := by
      rw [hSv, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    have hB' : v ⬝ᵥ (S *ᵥ y) = S.det * y i := by
      rw [dotProduct_mulVec_comm_of_isSymm hS, hB]
    have hQv : v ⬝ᵥ (S *ᵥ v) = S.det * S.adjugate i i := by
      rw [hSv, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one, hv,
        Matrix.mulVec_single_one]
      rfl
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, Matrix.mulVec_zero] at hSv
      have := congrFun hSv i
      simp at this
      exact hdet.ne' this.symm
    have hQvpos := hpos v hv0
    have hadj : 0 < S.adjugate i i := by
      rw [hQv] at hQvpos
      exact pos_of_mul_pos_right hQvpos hdet.le
    have hw := hnn ((v ⬝ᵥ (S *ᵥ v)) • y - (S.det * y i) • v)
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hB, hB', hQv] at hw
    have h1 : 0 ≤ S.det * S.adjugate i i *
        (S.det * S.adjugate i i * (y ⬝ᵥ (S *ᵥ y)) - S.det ^ 2 * y i ^ 2) := by
      linear_combination hw
    have h2 : S.det ^ 2 * y i ^ 2 ≤ S.det * S.adjugate i i * (y ⬝ᵥ (S *ᵥ y)) := by
      have := (mul_nonneg_iff_of_pos_left (mul_pos hdet hadj)).mp h1
      linarith
    have h3 : S.det * y i ^ 2 ≤ S.adjugate i i * (y ⬝ᵥ (S *ᵥ y)) := by
      have h4 : S.det * (S.det * y i ^ 2) ≤ S.det * (S.adjugate i i * (y ⬝ᵥ (S *ᵥ y))) := by
        linarith
      exact le_of_mul_le_mul_left h4 hdet
    nlinarith [sq_nonneg (y i)]
  calc ∑ i, y i ^ 2 ≤ ∑ i, S.adjugate i i * (y ⬝ᵥ (S *ᵥ y)) := Finset.sum_le_sum fun i _ ↦ key i
    _ = S.adjugate.trace * (y ⬝ᵥ (S *ᵥ y)) := by rw [← Finset.sum_mul]; rfl

/-- The bound of `TernaryGlue`, with `d = tr(adj S)`. -/
theorem bound_of_posDef {S : Matrix (Fin 3) (Fin 3) ℤ} (hS : S.IsSymm) (hdet : 0 < S.det)
    (hpos : ∀ y : Fin 3 → ℤ, y ≠ 0 → 0 < y ⬝ᵥ (S *ᵥ y)) (a b e : ℤ) :
    a ^ 2 + b ^ 2 + e ^ 2 ≤ ((S.adjugate.trace.toNat : ℕ) : ℤ) * tf S a b e := by
  have htr : 0 ≤ S.adjugate.trace := by
    have h := sum_sq_le_trace_adjugate_mul hS hdet hpos (Pi.single 0 1)
    have hp := hpos (Pi.single 0 1) (by simp)
    simp [Fin.sum_univ_three] at h
    simp [single_dotProduct] at hp
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg hp]
  rw [Int.toNat_of_nonneg htr]
  have h := sum_sq_le_trace_adjugate_mul hS hdet hpos ![a, b, e]
  rw [← tf_eq_dotProduct] at h
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- In a definite algebra (`c₁, c₃ < 0`) the reduced norm is positive away from `0`. -/
theorem qnrd_pos {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {x : ℍ[ℚ, c₁, 0, c₃]} (hx : x ≠ 0) :
    0 < qnrd x := by
  have h13 : 0 < c₁ * c₃ := mul_pos_of_neg_of_neg hc₁ hc₃
  have e0 := sq_nonneg x.re
  have e1 := mul_nonneg (neg_nonneg.mpr hc₁.le) (sq_nonneg x.imI)
  have e2 := mul_nonneg (neg_nonneg.mpr hc₃.le) (sq_nonneg x.imJ)
  have e3 := mul_nonneg h13.le (sq_nonneg x.imK)
  unfold qnrd
  by_contra hle
  push Not at hle
  have z0 : x.re ^ 2 = 0 := by nlinarith
  have z1 : -c₁ * x.imI ^ 2 = 0 := by nlinarith
  have z2 : -c₃ * x.imJ ^ 2 = 0 := by nlinarith
  have z3 : c₁ * c₃ * x.imK ^ 2 = 0 := by nlinarith
  apply hx
  ext
  · simpa using z0
  · simpa [hc₁.ne] using z1
  · simpa [hc₃.ne] using z2
  · simpa [h13.ne'] using z3

/-- **Positive definiteness of a Gross lattice** from its quaternion realisation. -/
theorem posDef_of_norm {c₁ c₃ : ℚ} (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {S : Matrix (Fin 3) (Fin 3) ℤ}
    (hS : S.IsSymm) (hdet : S.det ≠ 0) {τ : Fin 3 → ℍ[ℚ, c₁, 0, c₃]}
    (hnorm : ∀ y₀ y₁ y₂ : ℤ,
      (tf S y₀ y₁ y₂ : ℚ) = qnrd ((y₀ : ℚ) • τ 0 + (y₁ : ℚ) • τ 1 + (y₂ : ℚ) • τ 2))
    (y : Fin 3 → ℤ) (hy : y ≠ 0) : 0 < y ⬝ᵥ (S *ᵥ y) := by
  set x : (Fin 3 → ℤ) → ℍ[ℚ, c₁, 0, c₃] :=
    fun z ↦ ((z 0 : ℤ) : ℚ) • τ 0 + ((z 1 : ℤ) : ℚ) • τ 1 + ((z 2 : ℤ) : ℚ) • τ 2 with hx
  have hQ : ∀ z, ((z ⬝ᵥ (S *ᵥ z) : ℤ) : ℚ) = qnrd (x z) := by
    intro z
    rw [← tf_eq_dotProduct, hnorm]
  have hxadd : ∀ z z', x (z + z') = x z + x z' := by
    intro z z'
    simp only [hx, Pi.add_apply, Int.cast_add, add_smul]
    abel
  by_cases h0 : x y = 0
  · exfalso
    -- then `y` is in the radical: `S y = 0`
    have hSy : S *ᵥ y = 0 := by
      funext j
      have h1 := hQ (y + Pi.single j 1)
      have h2 := hQ y
      have h3 := hQ (Pi.single j 1)
      rw [hxadd, h0, zero_add] at h1
      rw [h0] at h2
      have hq0 : qnrd (0 : ℍ[ℚ, c₁, 0, c₃]) = 0 := by simp [qnrd]
      rw [hq0] at h2
      have e : (y + Pi.single j 1) ⬝ᵥ (S *ᵥ (y + Pi.single j 1)) =
          y ⬝ᵥ (S *ᵥ y) + Pi.single j 1 ⬝ᵥ (S *ᵥ Pi.single j 1) + 2 * (S *ᵥ y) j := by
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        rw [dotProduct_mulVec_comm_of_isSymm hS (Pi.single j 1) y, single_dotProduct,
          single_dotProduct]
        ring
      have : (((S *ᵥ y) j : ℤ) : ℚ) = 0 := by
        have := congrArg (fun t : ℤ ↦ (t : ℚ)) e
        push_cast at this
        linarith
      simpa using this
    apply hy
    have := congrArg (S.adjugate *ᵥ ·) hSy
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact smul_right_injective _ hdet (this.trans (smul_zero _).symm)
  · have := qnrd_pos hc₁ hc₃ h0
    rw [← hQ] at this
    exact_mod_cast this

/-- **A form `≡ c·μ² mod q` with `det = 4q²` has `μ ≢ 0 mod q`**: otherwise `q ∣ S` and
`q³ ∣ det S`. -/
theorem exists_not_dvd_mu {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {S : Matrix (Fin 3) (Fin 3) ℤ}
    (hS : S.IsSymm) (hdet : S.det = 4 * (q : ℤ) ^ 2) {c : ℤ} {μ : Fin 6 → ℤ}
    (hsq : ∀ v, (q : ℤ) ∣ N₁ S v - c * muL μ v ^ 2) : ∃ i, ¬ (q : ℤ) ∣ μ i := by
  by_contra h
  push Not at h
  have hpq : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hN : ∀ v, (q : ℤ) ∣ N₁ S v := by
    intro v
    have hmu : (q : ℤ) ∣ muL μ v := by
      unfold muL
      exact (((h 0).mul_right _).add ((h 1).mul_right _)).add ((h 2).mul_right _)
    have := (hsq v).add ((dvd_pow hmu two_ne_zero).mul_left c)
    simpa using this
  have hq2' : ¬ (q : ℤ) ∣ 2 := by
    intro hd
    have := Int.le_of_dvd (by norm_num) hd
    have h2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
    have : (q : ℤ) ≠ 2 := by exact_mod_cast hq2
    omega
  have hQ : ∀ w : Fin 3 → ℤ, (q : ℤ) ∣ w ⬝ᵥ (S *ᵥ w) := by
    intro w
    have e : N₁ S ![w 0, w 1, w 2, 0, 0, 0] = w ⬝ᵥ (S *ᵥ w) := by
      rw [← tf_eq_dotProduct]
      rfl
    rw [← e]
    exact hN _
  have hsingle : ∀ i j, Pi.single i 1 ⬝ᵥ (S *ᵥ Pi.single j 1) = S i j := by
    intro i j
    simp [single_dotProduct]
  have hoff : ∀ i j, (q : ℤ) ∣ S i j := by
    intro i j
    have hij : (q : ℤ) ∣ 2 * S i j := by
      have h1 := hQ (Pi.single i 1 + Pi.single j 1)
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsingle] at h1
      have := (h1.sub (hQ (Pi.single i 1))).sub (hQ (Pi.single j 1))
      simp only [hsingle] at this
      convert this using 1
      rw [hS.apply i j]
      ring
    exact (hpq.dvd_or_dvd hij).resolve_left hq2'
  set S' : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦ S i j / q
  have hSS : S = (q : ℤ) • S' := by
    ext i j
    simp [S', Int.mul_ediv_cancel' (hoff i j)]
  have hd := congrArg Matrix.det hSS
  rw [Matrix.det_smul, Fintype.card_fin, hdet] at hd
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h4 : (q : ℤ) ∣ 4 := by
    have : (q : ℤ) ^ 2 * 4 = (q : ℤ) ^ 2 * ((q : ℤ) * S'.det) := by linear_combination hd
    exact ⟨S'.det, mul_left_cancel₀ (pow_ne_zero 2 hq0) this⟩
  have : (q : ℤ) ∣ 2 * 2 := by norm_num; exact h4
  rcases hpq.dvd_or_dvd this with h' | h' <;> exact hq2' h'

/-- **A quaternion gluing** at the odd prime `q`: a lattice `I = ⊕ ℤ bᵢ` of `ℍ[ℚ, c₁, 0, c₃]`
with norm form `tr (x ȳ)/n` an even quaternary lattice `L` of level `q`, bases `τ₁`, `τ₂` of
Gross's lattices of its left and right orders (Gram matrices `S₁`, `S₂` of determinant `4q²`),
and the integer matrix `ι` of `x ∧ y ↦ ((x ȳ − y x̄)/n, (x̄ y − ȳ x)/n)` in these bases. -/
structure QuatGlue (q : ℕ) (c₁ c₃ : ℚ) where
  /-- A `ℤ`-basis of the lattice `I`. -/
  b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]
  /-- The reduced norm of `I`. -/
  n : ℚ
  /-- A basis of Gross's lattice of the left order. -/
  τ₁ : Fin 3 → ℍ[ℚ, c₁, 0, c₃]
  /-- A basis of Gross's lattice of the right order. -/
  τ₂ : Fin 3 → ℍ[ℚ, c₁, 0, c₃]
  /-- The norm form `tr (x ȳ)/n` of `I`. -/
  L : EvenQuatGram q
  /-- The Gram matrix of `nrd` on `τ₁`. -/
  S₁ : Matrix (Fin 3) (Fin 3) ℤ
  /-- The Gram matrix of `nrd` on `τ₂`. -/
  S₂ : Matrix (Fin 3) (Fin 3) ℤ
  /-- The gluing matrix. -/
  ι : Matrix (Fin 6) (Fin 6) ℤ
  /-- The constant of the reduction mod `q`. -/
  c : ℤ
  /-- The linear forms of the reduction mod `q`, `μ₁` on the first half and `μ₂` on the second. -/
  mu : Fin 6 → ℤ
  hq : q.Prime
  hq2 : q ≠ 2
  hc₁ : c₁ < 0
  hc₃ : c₃ < 0
  hn : n ≠ 0
  gram : ∀ i j, (L.G i j : ℚ) = 2 * qpolar (b i) (b j) / n
  symm₁ : S₁.IsSymm
  symm₂ : S₂.IsSymm
  norm₁ : ∀ y₀ y₁ y₂ : ℤ,
    (tf S₁ y₀ y₁ y₂ : ℚ) = qnrd ((y₀ : ℚ) • τ₁ 0 + (y₁ : ℚ) • τ₁ 1 + (y₂ : ℚ) • τ₁ 2)
  norm₂ : ∀ y₀ y₁ y₂ : ℤ,
    (tf S₂ y₀ y₁ y₂ : ℚ) = qnrd ((y₀ : ℚ) • τ₂ 0 + (y₁ : ℚ) • τ₂ 1 + (y₂ : ℚ) • τ₂ 2)
  det₁ : S₁.det = 4 * (q : ℤ) ^ 2
  det₂ : S₂.det = 4 * (q : ℤ) ^ 2
  left : ∀ k, uL (b (pI k)) (b (pJ k)) =
    n • ((ι 0 k : ℚ) • τ₁ 0 + (ι 1 k : ℚ) • τ₁ 1 + (ι 2 k : ℚ) • τ₁ 2)
  right : ∀ k, uR (b (pI k)) (b (pJ k)) =
    n • ((ι 3 k : ℚ) • τ₂ 0 + (ι 4 k : ℚ) • τ₂ 1 + (ι 5 k : ℚ) • τ₂ 2)
  hc : ¬ (q : ℤ) ∣ c
  sq₁ : ∀ v, (q : ℤ) ∣ N₁ S₁ v - c * muL mu v ^ 2
  sq₂ : ∀ v, (q : ℤ) ∣ N₂ S₂ v - c * muR mu v ^ 2
  odd : ∃ i, ¬ 2 ∣ diagLam S₁ S₂ i

namespace QuatGlue

variable {q : ℕ} {c₁ c₃ : ℚ} (Q : QuatGlue q c₁ c₃)

/-- `UL b w = n·τ₁(first half of ι w)`. -/
theorem UL_eq (w : Fin 6 → ℤ) :
    UL Q.b (toQ w) = Q.n • ((((Q.ι *ᵥ w) 0 : ℤ) : ℚ) • Q.τ₁ 0 +
      (((Q.ι *ᵥ w) 1 : ℤ) : ℚ) • Q.τ₁ 1 + (((Q.ι *ᵥ w) 2 : ℤ) : ℚ) • Q.τ₁ 2) := by
  simp only [UL, Q.left, toQ, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  push_cast
  module

/-- `UR b w = n·τ₂(second half of ι w)`. -/
theorem UR_eq (w : Fin 6 → ℤ) :
    UR Q.b (toQ w) = Q.n • ((((Q.ι *ᵥ w) 3 : ℤ) : ℚ) • Q.τ₂ 0 +
      (((Q.ι *ᵥ w) 4 : ℤ) : ℚ) • Q.τ₂ 1 + (((Q.ι *ᵥ w) 5 : ℤ) : ℚ) • Q.τ₂ 2) := by
  simp only [UR, Q.right, toQ, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  push_cast
  module

theorem N₁_cast (w : Fin 6 → ℤ) :
    (N₁ Q.S₁ (Q.ι *ᵥ w) : ℚ) = qnrd (UL Q.b (toQ w)) / Q.n ^ 2 := by
  rw [Q.UL_eq, qnrd_smul, N₁, Q.norm₁, mul_div_cancel_left₀ _ (pow_ne_zero 2 Q.hn)]

theorem N₂_cast (w : Fin 6 → ℤ) :
    (N₂ Q.S₂ (Q.ι *ᵥ w) : ℚ) = qnrd (UR Q.b (toQ w)) / Q.n ^ 2 := by
  rw [Q.UR_eq, qnrd_smul, N₂, Q.norm₂, mul_div_cancel_left₀ _ (pow_ne_zero 2 Q.hn)]

theorem G_cast : Q.L.G.map (Int.cast : ℤ → ℚ) = (2 / Q.n) • gramOf Q.b := by
  ext i j
  simp only [Matrix.map_apply, Q.gram, Matrix.smul_apply, gramOf, Matrix.of_apply, smul_eq_mul]
  ring

/-- **`N₁ + N₂ = 2·(Λ² Gram)`** on the image of `ι`. -/
theorem form_add (w : Fin 6 → ℤ) :
    N₁ Q.S₁ (Q.ι *ᵥ w) + N₂ Q.S₂ (Q.ι *ᵥ w) = 2 * (w ⬝ᵥ (wedge2Gram Q.L.G *ᵥ w)) := by
  have h := qnrd_UL_add_UR Q.b (toQ w)
  have key : ((N₁ Q.S₁ (Q.ι *ᵥ w) + N₂ Q.S₂ (Q.ι *ᵥ w) : ℤ) : ℚ) =
      ((2 * (w ⬝ᵥ (wedge2Gram Q.L.G *ᵥ w)) : ℤ) : ℚ) := by
    push_cast
    rw [Q.N₁_cast, Q.N₂_cast, cast_dotProduct_mulVec, wedge2_map, Q.G_cast, wedge2_smul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← add_div, h]
    field_simp [Q.hn]
    ring
  exact_mod_cast key

/-- The rational coefficient `16 c₁ c₃ det B/n²` of `pf` in `N₁ − N₂`. -/
noncomputable def kappaQ : ℚ := 16 * c₁ * c₃ * (coordMat Q.b).det / Q.n ^ 2

/-- **`κ² = 16 q²`**, from `det L = q²`. -/
theorem kappaQ_sq : Q.kappaQ ^ 2 = 16 * (q : ℚ) ^ 2 := by
  have hdet : (Q.L.G.map (Int.cast : ℤ → ℚ)).det = (q : ℚ) ^ 2 := by
    have h := (Int.castRingHom ℚ).map_det Q.L.G
    rw [RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
    rw [← h, Q.L.det]
    simp
  have hstd : (gramStd c₁ c₃).det = c₁ ^ 2 * c₃ ^ 2 := by
    simp [gramStd, Matrix.det_diagonal, Fin.prod_univ_four]
    ring
  rw [Q.G_cast, Matrix.det_smul, gramOf_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    hstd, Fintype.card_fin] at hdet
  have hn := Q.hn
  rw [kappaQ]
  field_simp
  field_simp at hdet
  linear_combination hdet

/-- The integer coefficient `κ = ±4q` of `pf` in `N₁ − N₂`. -/
noncomputable def kappa : ℤ := by
  classical
  exact if Q.kappaQ = 4 * q then 4 * q else -4 * q

theorem kappa_cast : (Q.kappa : ℚ) = Q.kappaQ := by
  unfold kappa
  split_ifs with h2
  · push_cast
    exact h2.symm
  · have h' : Q.kappaQ ^ 2 = (4 * (q : ℚ)) ^ 2 := by rw [Q.kappaQ_sq]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h1 | h1
    · exact absurd h1 h2
    · push_cast
      rw [h1]
      ring

theorem kappa_sq : Q.kappa ^ 2 = 16 * (q : ℤ) ^ 2 := by
  have := Q.kappaQ_sq
  rw [← Q.kappa_cast] at this
  exact_mod_cast this

theorem q_dvd_kappa : (q : ℤ) ∣ Q.kappa := by
  unfold kappa
  split_ifs
  · exact Dvd.intro_left _ rfl
  · exact ⟨-4, by ring⟩

theorem kappa_ne_zero : Q.kappa ≠ 0 := by
  intro h
  have := Q.kappa_sq
  rw [h] at this
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast Q.hq.ne_zero
  have : (q : ℤ) ^ 2 = 0 := by linarith
  exact hq (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)

/-- **`N₁ − N₂ = κ·pf`** on the image of `ι`. -/
theorem form_sub (w : Fin 6 → ℤ) :
    N₁ Q.S₁ (Q.ι *ᵥ w) - N₂ Q.S₂ (Q.ι *ᵥ w) = Q.kappa * pfInt w := by
  have h := qnrd_UL_sub_UR Q.b (toQ w)
  have key : ((N₁ Q.S₁ (Q.ι *ᵥ w) - N₂ Q.S₂ (Q.ι *ᵥ w) : ℤ) : ℚ) =
      ((Q.kappa * pfInt w : ℤ) : ℚ) := by
    push_cast
    rw [Q.N₁_cast, Q.N₂_cast, ← sub_div, h, Q.kappa_cast, cast_pfInt, kappaQ]
    ring
  exact_mod_cast key

/-- **`|det ι| = 2q`**. -/
theorem natAbs_det_ι : Q.ι.det.natAbs = 2 * q := by
  have h := det_sq_of_form_sub Q.symm₁ Q.symm₂ Q.form_sub
  rw [Q.det₁, Q.det₂, show Q.kappa ^ 6 = (Q.kappa ^ 2) ^ 3 by ring, Q.kappa_sq] at h
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast Q.hq.ne_zero
  have hq4 : (1024 : ℤ) * (q : ℤ) ^ 4 ≠ 0 := by positivity
  have h2 : Q.ι.det ^ 2 = (2 * (q : ℤ)) ^ 2 := by
    apply mul_left_cancel₀ hq4
    linear_combination h
  have := Int.natAbs_eq_iff_sq_eq.mpr h2
  rw [this]
  simp [Int.natAbs_mul]

theorem det_ι_ne_zero : Q.ι.det ≠ 0 := by
  intro h
  have := Q.natAbs_det_ι
  rw [h] at this
  have := Q.hq.pos
  omega

theorem inj : Function.Injective (Q.ι *ᵥ ·) := injective_of_det_ne_zero Q.det_ι_ne_zero

/-- On the image, `q ∣ (μ₁ + μ₂)(μ₁ − μ₂)`. -/
theorem dvd_mu_mul (w : Fin 6 → ℤ) :
    (q : ℤ) ∣ (muL Q.mu (Q.ι *ᵥ w) + muR Q.mu (Q.ι *ᵥ w)) *
      (muL Q.mu (Q.ι *ᵥ w) - muR Q.mu (Q.ι *ᵥ w)) := by
  have hpq : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp Q.hq
  have h1 := Q.sq₁ (Q.ι *ᵥ w)
  have h2 := Q.sq₂ (Q.ι *ᵥ w)
  have h3 : (q : ℤ) ∣ N₁ Q.S₁ (Q.ι *ᵥ w) - N₂ Q.S₂ (Q.ι *ᵥ w) := by
    rw [Q.form_sub]
    exact Dvd.dvd.mul_right Q.q_dvd_kappa _
  have h4 : (q : ℤ) ∣ Q.c * ((muL Q.mu (Q.ι *ᵥ w) + muR Q.mu (Q.ι *ᵥ w)) *
      (muL Q.mu (Q.ι *ᵥ w) - muR Q.mu (Q.ι *ᵥ w))) := by
    have := (h3.sub h1).add h2
    convert this using 1
    ring
  exact (hpq.dvd_or_dvd h4).resolve_left Q.hc

/-- The sign-corrected linear forms: `μ`, or `μ` with its second half negated. -/
noncomputable def muS : Fin 6 → ℤ := by
  classical
  exact if ∀ w, (q : ℤ) ∣ muL Q.mu (Q.ι *ᵥ w) + muR Q.mu (Q.ι *ᵥ w) then Q.mu else muFlip Q.mu

theorem muL_muS (v : Fin 6 → ℤ) : muL Q.muS v = muL Q.mu v := by
  unfold muS
  split_ifs
  · rfl
  · exact muL_muFlip _ _

theorem muR_muS_sq (v : Fin 6 → ℤ) : muR Q.muS v ^ 2 = muR Q.mu v ^ 2 := by
  unfold muS
  split_ifs
  · rfl
  · rw [muR_muFlip, neg_sq]

theorem dvd_muS (w : Fin 6 → ℤ) : (q : ℤ) ∣ Q.muS ⬝ᵥ (Q.ι *ᵥ w) := by
  have hpq : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp Q.hq
  have hlin : ∀ (μ : Fin 6 → ℤ) (a b : Fin 6 → ℤ), muL μ (Q.ι *ᵥ (a + b)) =
      muL μ (Q.ι *ᵥ a) + muL μ (Q.ι *ᵥ b) := by
    intro μ a b
    simp only [muL, Matrix.mulVec_add, Pi.add_apply]
    ring
  have hlinR : ∀ (μ : Fin 6 → ℤ) (a b : Fin 6 → ℤ), muR μ (Q.ι *ᵥ (a + b)) =
      muR μ (Q.ι *ᵥ a) + muR μ (Q.ι *ᵥ b) := by
    intro μ a b
    simp only [muR, Matrix.mulVec_add, Pi.add_apply]
    ring
  rw [dotProduct_eq_muL_add_muR]
  unfold muS
  split_ifs with h
  · exact h w
  · rcases forall_dvd_add_or_forall_dvd_sub hpq _ _ (hlin Q.mu) (hlinR Q.mu) Q.dvd_mu_mul with
      h' | h'
    · exact absurd h' h
    · rw [muL_muFlip, muR_muFlip, ← sub_eq_add_neg]
      exact h' w

theorem par (v : Fin 6 → ℤ) : 2 ∣ N₁ Q.S₁ v + N₂ Q.S₂ v - diagLam Q.S₁ Q.S₂ ⬝ᵥ v :=
  par_diagLam Q.symm₁ Q.symm₂ v

/-- **The image of `ι` is `{v : 2 ∣ λ·v, q ∣ μ·v}`**: it lies in the kernel of the reduction
map, and both have index `2q`. -/
theorem range_iff (v : Fin 6 → ℤ) :
    (∃ p, Q.ι *ᵥ p = v) ↔ (2 ∣ diagLam Q.S₁ Q.S₂ ⬝ᵥ v ∧ (q : ℤ) ∣ Q.muS ⬝ᵥ v) := by
  set H := (mulVecHom Q.ι).range
  set K := (redMap (diagLam Q.S₁ Q.S₂) Q.muS q).ker
  have memK : ∀ v, v ∈ K ↔ (2 ∣ diagLam Q.S₁ Q.S₂ ⬝ᵥ v ∧ (q : ℤ) ∣ Q.muS ⬝ᵥ v) := by
    intro v
    simp only [K, AddMonoidHom.mem_ker, redMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
  have memH : ∀ v, v ∈ H ↔ ∃ p, Q.ι *ᵥ p = v := by
    intro v
    simp only [H, AddMonoidHom.mem_range, mulVecHom, LinearMap.toAddMonoidHom_coe,
      Matrix.mulVecLin_apply]
  have hle : H ≤ K := by
    rintro v hv
    obtain ⟨p, rfl⟩ := (memH v).mp hv
    refine (memK _).mpr ⟨?_, Q.dvd_muS p⟩
    have h1 := Q.par (Q.ι *ᵥ p)
    rw [Q.form_add] at h1
    have := (dvd_mul_right 2 (p ⬝ᵥ (wedge2Gram Q.L.G *ᵥ p))).sub h1
    simpa using this
  obtain ⟨i, hi⟩ := Q.odd
  have hj : ∃ j, ¬ (q : ℤ) ∣ Q.muS j := by
    obtain ⟨j, hj⟩ := exists_not_dvd_mu Q.hq Q.hq2 Q.symm₁ Q.det₁ Q.sq₁
    refine ⟨j, fun h ↦ hj ?_⟩
    unfold muS at h
    split_ifs at h
    · exact h
    · fin_cases j <;> simpa [muFlip] using h
  obtain ⟨j, hj⟩ := hj
  have hK := index_ker_redMap Q.hq Q.hq2 hi hj
  have hH : H.index = 2 * q := by
    rw [index_range_mulVecHom Q.inj, Q.natAbs_det_ι]
  have hrel := AddSubgroup.relIndex_mul_index hle
  rw [hK, hH] at hrel
  have hq0 : 0 < 2 * q := by have := Q.hq.pos; omega
  have h1 : H.relIndex K = 1 := by
    have : H.relIndex K * (2 * q) = 1 * (2 * q) := by rw [hrel, one_mul]
    exact Nat.eq_of_mul_eq_mul_right hq0 this
  have hKH := AddSubgroup.relIndex_eq_one.mp h1
  rw [← memH, ← memK]
  exact ⟨fun h ↦ hle h, fun h ↦ hKH h⟩

/-- **Every quaternion gluing is a ternary gluing.** -/
noncomputable def toTernaryGlue : TernaryGlue q where
  L := Q.L
  S₁ := Q.S₁
  S₂ := Q.S₂
  ι := Q.ι
  q := q
  κ := Q.kappa
  c := Q.c
  lam := diagLam Q.S₁ Q.S₂
  mu := Q.muS
  hq := Q.hq
  hq2 := Q.hq2
  hκ := Q.kappa_ne_zero
  hc := Q.hc
  form_add := Q.form_add
  form_sub := Q.form_sub
  inj := Q.inj
  range_iff := Q.range_iff
  par := Q.par
  sq₁ := fun v ↦ by rw [Q.muL_muS]; exact Q.sq₁ v
  sq₂ := fun v ↦ by rw [Q.muR_muS_sq]; exact Q.sq₂ v
  d₁ := Q.S₁.adjugate.trace.toNat
  d₂ := Q.S₂.adjugate.trace.toNat
  bound₁ := bound_of_posDef Q.symm₁ (by rw [Q.det₁]; have := Q.hq.pos; positivity)
    (posDef_of_norm Q.hc₁ Q.hc₃ Q.symm₁ (by rw [Q.det₁]; have := Q.hq.pos; positivity) Q.norm₁)
  bound₂ := bound_of_posDef Q.symm₂ (by rw [Q.det₂]; have := Q.hq.pos; positivity)
    (posDef_of_norm Q.hc₁ Q.hc₃ Q.symm₂ (by rw [Q.det₂]; have := Q.hq.pos; positivity) Q.norm₂)

/-- **The image of `ι` has index `2q`.** -/
theorem index_range : (mulVecHom Q.ι).range.index = 2 * q := by
  rw [index_range_mulVecHom Q.inj, Q.natAbs_det_ι]

/-- **The ternary factorisation of the genus-2 orbital sum of `I`**, for every `m > 0`:
`S_L(−m) = ∑_{h² ∣ m} h·ε_q(m/h²)·R_{S₁}(m/h²)·R_{S₂}(m/h²)`. -/
theorem orbitalSum_eq [NeZero q] {m : ℕ} (hm : 0 < m) :
    orbitalSum Q.L.G (-(m : ℤ)) =
      ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
        (h : ℚ) * (eps q (m / h ^ 2) * R Q.S₁ (m / h ^ 2) * R Q.S₂ (m / h ^ 2)) :=
  Q.toTernaryGlue.orbitalSum_eq hm

end QuatGlue

end General

end TauTrack.TernarySplit
