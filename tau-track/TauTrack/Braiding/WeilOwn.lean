module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The finite Weil representation by kernel matrices (S76/S77)

(S76/S77, 7 Dec 2026, our own construction replacing the PaperLib copy)

For a finite quadratic module `(A, q)` with polar pairing `b`, the functions `A → ℂ` carry three
operators:

* `chargeConj`, `(C f)(x) = f(-x)`: pulling back along negation (`LinearMap.funLeft`);
* `weilT`, `(T f)(x) = e(q(x)) f(x)`: on each coordinate, multiplication by the twist;
* `weilFourier`, `(𝓕 f)(x) = ∑_y e(-b(x, y)) f(y)`: the operator of the kernel matrix
  `fourierMatrix`; and `weilS = |A|^{-1/2} • 𝓕`.

Every relation is proved on kernel matrices (`twistMatrix`, `fourierMatrix`, `negMatrix`) and
carried to operators by the algebra isomorphism `Matrix.toLinAlgEquiv'`, the dictionary that
`Weil.lean` uses for the modular data `modularS`, `modularT`.

* `twistMatrix_mul_fourierMatrix_mul_twistMatrix`: **completing the square**, `T 𝓕 T` has the
  convolution kernel `e(q(x − y))`, since `q(x) − b(x, y) + q(y) = q(x − y)`.
* `weilT_comp_weilFourier_braid`: hence `T 𝓕 T 𝓕 T = G · 𝓕` with `G = ∑_a e(q(a))`, for every
  finite quadratic module: the kernel of `(T 𝓕 T) 𝓕 T` at `(x, z)` is
  `e(−b(x, z)) ∑_y e(q(x + z − y))`.
* `weilFourier_comp_weilFourier`: **character orthogonality**, `𝓕² = |A| · C` for `A`
  nondegenerate: the kernel of `𝓕²` at `(x, z)` is the character sum of `b(−(x + z), ·)`.
* `weilS_comp_weilS`: `S² = C`.
* `weilS_mul_weilT_pow_three`: `(ST)³ = S (TSTST) = (G/√|A|) S² = e(σ/8) · C`, with
  `G = √|A| e(σ/8)` (TauCeti's `IsNondegenerate.gaussSum_eq`).
* `isotropicRes`: for an isotropic `H ≤ A`, the condensation map `ℂ[A] → ℂ[H^⊥/H]`, the sum over
  the fibres of `H^⊥ → H^⊥/H`; `isotropicRes_orthogonalQuotientMk_eq_sum` evaluates it on a
  representative as `∑_{h ∈ H} f(x + h)`.

The names and the shape of the API follow PaperLib's `WeilOperator.lean` (google-deepmind
formal-papers, Apache 2.0), so that statements written against it carry over; the definitions and
proofs here are ours.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964).
* N. Scheithauer, *The Weil representation of `SL₂(ℤ)` and some applications*, IMRN (2009).
-/

@[expose] public section

namespace TauTrack.Braiding.WeilOwn

open TauCeti FiniteQuadraticModule

section Operators

variable (A : FiniteQuadraticModule)

/-- **Charge conjugation** `(C f)(x) = f(-x)`: the pullback along `x ↦ -x`. -/
def chargeConj : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
  LinearMap.funLeft ℂ ℂ (Neg.neg : A → A)

@[simp]
theorem chargeConj_apply (f : A → ℂ) (x : A) : chargeConj A f x = f (-x) := rfl

/-- Charge conjugation is an involution, since negation is. -/
@[simp]
theorem chargeConj_comp_chargeConj : chargeConj A ∘ₗ chargeConj A = LinearMap.id := by
  rw [chargeConj, ← LinearMap.funLeft_comp, neg_involutive.comp_self]
  rfl

@[simp]
theorem chargeConj_chargeConj (f : A → ℂ) : chargeConj A (chargeConj A f) = f :=
  funext fun x ↦ by rw [chargeConj_apply, chargeConj_apply, neg_neg]

/-- **The twist operator** `(T f)(x) = e(q(x)) f(x)`: the `x`-th coordinate is multiplied by the
twist `e(q(x))`. -/
noncomputable def weilT : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
  LinearMap.pi fun x ↦ expCircle (A.quadratic x) • LinearMap.proj x

@[simp]
theorem weilT_apply (f : A → ℂ) (x : A) : weilT A f x = expCircle (A.quadratic x) * f x := rfl

/-- **The Fourier kernel** `e(-b(x, y))`, as a matrix indexed by `A`. -/
noncomputable def fourierMatrix : Matrix A A ℂ :=
  Matrix.of fun x y ↦ expCircle (-A.toFiniteBilinearModule.pairing x y)

/-- **The Fourier operator** `(𝓕 f)(x) = ∑_y e(-b(x, y)) f(y)`, the operator of the kernel
`fourierMatrix`. -/
noncomputable def weilFourier : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
  letI := Fintype.ofFinite A
  (fourierMatrix A).mulVecLin

theorem weilFourier_apply_eq_sum [inst : Fintype A] (f : A → ℂ) (x : A) :
    weilFourier A f x = ∑ y : A, expCircle (-A.toFiniteBilinearModule.pairing x y) * f y := by
  rw [Subsingleton.elim inst (Fintype.ofFinite A)]
  rfl

theorem weilFourier_apply (f : A → ℂ) (x : A) :
    weilFourier A f x = ∑ᶠ y : A, expCircle (-A.toFiniteBilinearModule.pairing x y) * f y := by
  let _ := Fintype.ofFinite A
  rw [weilFourier_apply_eq_sum, finsum_eq_sum_of_fintype]

/-- **The normalised Fourier operator** `S = |A|^{-1/2} • 𝓕`. -/
noncomputable def weilS : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
  (√(Nat.card A) : ℂ)⁻¹ • weilFourier A

theorem weilS_def : weilS A = (√(Nat.card A) : ℂ)⁻¹ • weilFourier A := rfl

theorem weilS_apply (f : A → ℂ) (x : A) :
    weilS A f x = (√(Nat.card A) : ℂ)⁻¹ *
      ∑ᶠ y : A, expCircle (-A.toFiniteBilinearModule.pairing x y) * f y := by
  rw [weilS_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, weilFourier_apply]

end Operators

section Matrices

variable (A : FiniteQuadraticModule) [DecidableEq A]

/-- **The twist matrix** `diag(e(q(x)))`. -/
noncomputable def twistMatrix : Matrix A A ℂ :=
  Matrix.diagonal fun x ↦ expCircle (A.quadratic x)

/-- **The matrix of `x ↦ -x`**: entry `1` at `(x, -x)`. -/
def negMatrix : Matrix A A ℂ :=
  Matrix.of fun x y ↦ if y = -x then 1 else 0

variable [Fintype A]

theorem toLinAlgEquiv'_twistMatrix : Matrix.toLinAlgEquiv' (twistMatrix A) = weilT A :=
  LinearMap.ext fun f ↦ funext fun x ↦ by
    rw [Matrix.toLinAlgEquiv'_apply, twistMatrix, Matrix.mulVec_diagonal, weilT_apply]

theorem toLinAlgEquiv'_fourierMatrix : Matrix.toLinAlgEquiv' (fourierMatrix A) = weilFourier A :=
  LinearMap.ext fun f ↦ funext fun x ↦ by
    rw [Matrix.toLinAlgEquiv'_apply, weilFourier_apply_eq_sum]
    rfl

theorem toLinAlgEquiv'_negMatrix : Matrix.toLinAlgEquiv' (negMatrix A) = chargeConj A :=
  LinearMap.ext fun f ↦ funext fun x ↦ by
    rw [Matrix.toLinAlgEquiv'_apply, chargeConj_apply]
    simp [Matrix.mulVec, dotProduct, negMatrix]

omit [DecidableEq A] [Fintype A] in
/-- `q(x + y) = q(x) + q(y) + b(x, y)`: the pairing is the polar form. -/
theorem quadratic_add_eq (x y : A) :
    A.quadratic (x + y) =
      A.quadratic x + A.quadratic y + A.toFiniteBilinearModule.pairing x y := by
  rw [← A.polar_eq_pairing, QuadraticMap.polar]
  abel

omit [DecidableEq A] [Fintype A] in
/-- `q(x − y) = q(x) − b(x, y) + q(y)`. -/
theorem quadratic_sub_eq (x y : A) :
    A.quadratic (x - y) =
      A.quadratic x + -A.toFiniteBilinearModule.pairing x y + A.quadratic y := by
  rw [sub_eq_add_neg, quadratic_add_eq, QuadraticMap.map_neg,
    FiniteBilinearModule.pairing_neg_right]
  abel

omit [DecidableEq A] [Fintype A] in
/-- `b(x − y, z) = b(x, z) − b(y, z)`. -/
theorem pairing_sub_left_eq (x y z : A) :
    A.toFiniteBilinearModule.pairing (x - y) z =
      A.toFiniteBilinearModule.pairing x z - A.toFiniteBilinearModule.pairing y z := by
  rw [sub_eq_add_neg, FiniteBilinearModule.pairing_add_left,
    FiniteBilinearModule.pairing_neg_left, ← sub_eq_add_neg]

/-- **Completing the square**: `T 𝓕 T` is convolution with the twist, kernel `e(q(x − y))`. -/
theorem twistMatrix_mul_fourierMatrix_mul_twistMatrix :
    twistMatrix A * fourierMatrix A * twistMatrix A =
      Matrix.of fun x y ↦ expCircle (A.quadratic (x - y)) := by
  ext x y
  simp only [twistMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, fourierMatrix,
    Matrix.of_apply]
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, quadratic_sub_eq]

/-- **The braid relation on kernels**: `T 𝓕 T 𝓕 T = G · 𝓕`, `G = ∑_a e(q(a))`. The kernel of
`(T 𝓕 T) 𝓕 T` at `(x, z)` is `∑_y e(q(x − y) − b(y, z) + q(z)) = e(−b(x, z)) ∑_y e(q(x + z − y))`.
-/
theorem braid_matrix :
    twistMatrix A * fourierMatrix A * twistMatrix A * fourierMatrix A * twistMatrix A =
      A.gaussSum • fourierMatrix A := by
  rw [twistMatrix_mul_fourierMatrix_mul_twistMatrix]
  ext x z
  have hterm (y : A) :
      expCircle (A.quadratic (x - y)) * expCircle (-A.toFiniteBilinearModule.pairing y z) *
          expCircle (A.quadratic z) =
        expCircle (A.quadratic (x + z - y)) *
          expCircle (-A.toFiniteBilinearModule.pairing x z) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      show x + z - y = (x - y) + z by abel, quadratic_add_eq, pairing_sub_left_eq]
    abel_nf
  have hsum : ∑ y : A, expCircle (A.quadratic (x + z - y)) = A.gaussSum := by
    rw [A.gaussSum_eq_sum]
    exact Fintype.sum_equiv (Equiv.subLeft (x + z)) _ _ fun y ↦ rfl
  rw [twistMatrix, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Matrix.smul_apply,
    smul_eq_mul, ← hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ hterm y

/-- **Character orthogonality**: `𝓕² = |A| · C` on kernels, for `A` nondegenerate. The kernel of
`𝓕²` at `(x, z)` is `∑_y e(b(−(x + z), y))`, which is `|A|` if `x + z = 0` and `0` otherwise. -/
theorem fourierMatrix_mul_self (hA : A.IsNondegenerate) :
    fourierMatrix A * fourierMatrix A = (Nat.card A : ℂ) • negMatrix A := by
  ext x z
  have hterm (y : A) :
      expCircle (-A.toFiniteBilinearModule.pairing x y) *
          expCircle (-A.toFiniteBilinearModule.pairing y z) =
        expCircle (A.toFiniteBilinearModule.pairing (-(x + z)) y) := by
    rw [← AddChar.map_add_eq_mul, FiniteBilinearModule.pairing_neg_left,
      FiniteBilinearModule.pairing_add_left, A.toFiniteBilinearModule.pairing_comm z y]
    abel_nf
  simp only [Matrix.mul_apply, fourierMatrix, Matrix.of_apply, hterm, Matrix.smul_apply,
    negMatrix, smul_eq_mul]
  classical
  rw [CharacterModule.sum_expCircle, Nat.card_eq_fintype_card]
  by_cases hzx : z = -x
  · have h0 : A.toFiniteBilinearModule.pairing (-(x + z)) = 0 := by
      rw [hzx, add_neg_cancel, neg_zero, map_zero]
    rw [ite_eq_left h0, ite_eq_left hzx, mul_one]
  · have h0 : A.toFiniteBilinearModule.pairing (-(x + z)) ≠ 0 := fun h ↦ hzx <| by
      have := FiniteBilinearModule.IsNondegenerate.injective _ hA (h.trans (map_zero _).symm)
      rw [neg_eq_zero, add_eq_zero_iff_eq_neg'] at this
      exact this
    rw [ite_eq_right h0, ite_eq_right hzx, mul_zero]

end Matrices

section Relations

variable {A : FiniteQuadraticModule}

private theorem sqrt_natCard_ne_zero : (√(Nat.card A) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
  exact_mod_cast Nat.card_pos

private theorem sqrt_natCard_mul_self : (√(Nat.card A) : ℂ) * √(Nat.card A) = Nat.card A := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

variable (A) in
/-- **The braid relation** `T 𝓕 T 𝓕 T = G · 𝓕`, for every finite quadratic module. -/
theorem weilT_comp_weilFourier_braid :
    weilT A ∘ₗ weilFourier A ∘ₗ weilT A ∘ₗ weilFourier A ∘ₗ weilT A =
      A.gaussSum • weilFourier A := by
  classical
  cases nonempty_fintype A
  have h := congrArg Matrix.toLinAlgEquiv' (braid_matrix A)
  simp only [map_mul, map_smul, toLinAlgEquiv'_twistMatrix, toLinAlgEquiv'_fourierMatrix] at h
  simpa only [Module.End.mul_eq_comp, LinearMap.comp_assoc] using h

/-- **Fourier inversion** `𝓕 ∘ 𝓕 = |A| · C` for `A` nondegenerate. -/
theorem weilFourier_comp_weilFourier (hA : A.IsNondegenerate) :
    weilFourier A ∘ₗ weilFourier A = (Nat.card A : ℂ) • chargeConj A := by
  classical
  cases nonempty_fintype A
  rw [← toLinAlgEquiv'_fourierMatrix, ← toLinAlgEquiv'_negMatrix, ← Module.End.mul_eq_comp,
    ← map_mul, fourierMatrix_mul_self A hA, map_smul]

/-- **`S² = C`** for `A` nondegenerate. -/
theorem weilS_comp_weilS (hA : A.IsNondegenerate) : weilS A ∘ₗ weilS A = chargeConj A := by
  rw [weilS_def, LinearMap.smul_comp, LinearMap.comp_smul, weilFourier_comp_weilFourier hA,
    smul_smul, smul_smul, ← mul_inv, sqrt_natCard_mul_self,
    inv_mul_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_smul]

/-- **The modular relation** `(ST)³ = e(σ/8) · C` for `A` nondegenerate, `σ` the Gauss-sum
invariant: `(ST)³ = S (TSTST)`, `TSTST = |A|^{-1} T𝓕T𝓕T = (G/√|A|) S`, and `S² = C`. -/
theorem weilS_mul_weilT_pow_three (hA : A.IsNondegenerate) :
    (weilS A * weilT A) ^ 3 = expCircle (ZMod.toRatAddCircle 8 A.gaussSign) • chargeConj A := by
  set c : ℂ := (√(Nat.card A) : ℂ)⁻¹ with hc
  have hTFTFT : weilT A * weilFourier A * weilT A * weilFourier A * weilT A =
      A.gaussSum • weilFourier A := weilT_comp_weilFourier_braid A
  have hbraid : weilT A * weilS A * weilT A * weilS A * weilT A = (c * A.gaussSum) • weilS A := by
    simp only [weilS_def, mul_smul_comm, smul_mul_assoc, smul_smul, hTFTFT, ← hc]
    congr 1
    ring
  have hSS : weilS A * weilS A = chargeConj A := weilS_comp_weilS hA
  calc (weilS A * weilT A) ^ 3 = weilS A * (weilT A * weilS A * weilT A * weilS A * weilT A) := by
        simp only [pow_three, mul_assoc]
    _ = (c * A.gaussSum) • chargeConj A := by rw [hbraid, mul_smul_comm, hSS]
    _ = expCircle (ZMod.toRatAddCircle 8 A.gaussSign) • chargeConj A := by
        rw [hA.gaussSum_eq, hc, ← mul_assoc, inv_mul_cancel₀ sqrt_natCard_ne_zero, one_mul]

end Relations

section Condensation

variable (A : FiniteQuadraticModule) {H : AddSubgroup A}

open Classical in
/-- **Condensation** along a quadratic-isotropic `H ≤ A`: the map `ℂ[A] → ℂ[H^⊥/H]` sending `f`
to its sums over the fibres of the quotient map `H^⊥ → H^⊥/H`. -/
noncomputable def isotropicRes (hH : A.IsIsotropic H) :
    (A → ℂ) →ₗ[ℂ] (A.orthogonalQuotient H hH → ℂ) :=
  letI := Fintype.ofFinite (A.toFiniteBilinearModule.orthogonalComplement H)
  LinearMap.pi fun γ ↦
    ∑ y with A.orthogonalQuotientMk H hH y = γ, LinearMap.proj (R := ℂ) (φ := fun _ : A ↦ ℂ) y

/-- **The fibre of `H^⊥ → H^⊥/H` through `x` is `x + H`**, so condensation evaluates on a
representative as `∑_{h ∈ H} f(x + h)`. -/
theorem isotropicRes_orthogonalQuotientMk_eq_sum [Fintype H] (hH : A.IsIsotropic H)
    (f : A → ℂ) (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    isotropicRes A hH f (A.orthogonalQuotientMk H hH x) = ∑ h : H, f ((x : A) + h) := by
  classical
  let _ := Fintype.ofFinite (A.toFiniteBilinearModule.orthogonalComplement H)
  simp only [isotropicRes, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
  have hle := hH.le_orthogonalComplement
  symm
  refine Finset.sum_bij (fun h _ ↦ ⟨(x : A) + h, add_mem x.2 (hle h.2)⟩) (fun h _ ↦ ?_)
    (fun h₁ _ h₂ _ e ↦ ?_) (fun y hy ↦ ?_) (fun h _ ↦ rfl)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [A.orthogonalQuotientMk_eq_iff]
    simp
  · exact Subtype.ext (add_left_cancel (congrArg Subtype.val e))
  · have hy' := (A.orthogonalQuotientMk_eq_iff H hH y x).mp (Finset.mem_filter.mp hy).2
    exact ⟨⟨_, hy'⟩, Finset.mem_univ _, Subtype.ext (add_sub_cancel _ _)⟩

end Condensation

end TauTrack.Braiding.WeilOwn
