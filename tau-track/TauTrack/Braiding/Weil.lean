module

public import TauTrack.Braiding.WeilOwn
public import TauTrack.Braiding.Twist
public import TauTrack.Braiding.Milgram
public import TauTrack.Braiding.RankOne

/-!
# The modular data of a braiding is the Weil representation (S76)

A quadratic form `q` on a finite abelian group `A` (the twist of a braiding) has **modular data**
(`modularS`, `modularT`):

* `T = diag(q(a))`, the twists;
* `S_{ab} = |A|^{-1/2} · polar(a, b)⁻¹`, the inverse monodromy normalised by the total dimension
  `√|A|` (Kitaev's normalisation of the S-matrix of a pointed braided category).

When `q = e(Q)` for a finite quadratic module `(A, Q)`, these matrices are the operators
`weilT`, `weilS` of the finite Weil representation (`toLinAlgEquiv'_modularT`,
`toLinAlgEquiv'_modularS`; our own construction in `WeilOwn.lean`, with the API shape of PaperLib's
`WeilOperator.lean`). Its relations then give, for `A` nondegenerate,

* `S² = C`, charge conjugation (`modularS_mul_self`);
* `(ST)³ = (G / √|A|) · C` with `G = ∑_a q(a)` the Gauss sum of the twists
  (`modularS_mul_modularT_pow_three`).

The anomaly of the modular relation is the phase of the Gauss sum: by Milgram's formula it is
`e(c/8)` with `c` the central charge (`Milgram.lean`). Three cases:

* **braidings over the trivial associator** with twist `e(q_L)` on the discriminant group of an
  even lattice `L`: `(ST)³ = e((t₊ − t₋)/8) · C` (`braiding_modularS_mul_modularT_pow_three`);
* **the semion**, over its nontrivial associator: its twist is `e(x²/4)` on `ℤ/2`, its modular
  data is the Weil representation of `A₁`, and `(ST)³ = e(1/8) · C` (`semion_modular`);
* **the braiding of `⟨2N⟩`** over the carry cocycle (`rankOneBraiding`): its twist is
  `e(x²/4N)` on `ℤ/2N`, its modular data is the Weil representation of `⟨2N⟩`, and
  `(ST)³ = e(1/8) · C` (`rankOneBraiding_modular`).

The twists of the last two come from `AbelianCocycle.quadForm` (`Twist.lean`).

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964).
* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006), App. E.
* B. Bakalov and A. Kirillov Jr., *Lectures on tensor categories and modular functors*, AMS (2001),
  §3.1.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti FiniteQuadraticModule WeilOwn

section ModularData

variable {A : FiniteQuadraticModule} [Fintype A] [DecidableEq A]

/-- **The T-matrix** of a quadratic form: the twists `q(a)` on the diagonal. -/
noncomputable def modularT (q : QuadForm (Multiplicative A) ℂ) : Matrix A A ℂ :=
  Matrix.diagonal fun a ↦ (q (Multiplicative.ofAdd a) : ℂ)

/-- **The S-matrix** of a quadratic form: `S_{ab} = |A|^{-1/2} · polar(a, b)⁻¹`. -/
noncomputable def modularS (q : QuadForm (Multiplicative A) ℂ) : Matrix A A ℂ :=
  fun a b ↦ (√(Nat.card A) : ℂ)⁻¹ *
    ((q.polar (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))⁻¹ : ℂˣ)

variable (A) in
/-- **Charge conjugation** `a ↦ -a`, as a permutation matrix. -/
def chargeConjMatrix : Matrix A A ℂ := fun a b ↦ if b = -a then 1 else 0

variable (A) in
theorem toLinAlgEquiv'_chargeConjMatrix :
    Matrix.toLinAlgEquiv' (chargeConjMatrix A) = chargeConj A := by
  ext f x
  simp [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, chargeConjMatrix]

omit [Fintype A] [DecidableEq A] in
/-- The polar of a quadratic form with values `e(Q)` is `e` of the pairing. -/
theorem polar_val {q : QuadForm (Multiplicative A) ℂ}
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a)) (a b : A) :
    (q.polar (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) : ℂ) =
      expCircle (A.toFiniteBilinearModule.pairing a b) := by
  rw [q.polar_apply, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, ← ofAdd_add, hq, hq, hq, ← polar_eq_pairing, QuadraticMap.polar,
    AddChar.map_sub_eq_div, AddChar.map_sub_eq_div, div_eq_mul_inv, div_eq_mul_inv]

/-- **The T-matrix of `e(Q)` is the Weil `T`.** -/
theorem toLinAlgEquiv'_modularT {q : QuadForm (Multiplicative A) ℂ}
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a)) :
    Matrix.toLinAlgEquiv' (modularT q) = weilT A := by
  ext f x
  simp [Matrix.toLinAlgEquiv'_apply, modularT, Matrix.mulVec_diagonal, weilT_apply, hq]

/-- **The S-matrix of `e(Q)` is the Weil `S`.** -/
theorem toLinAlgEquiv'_modularS {q : QuadForm (Multiplicative A) ℂ}
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a)) :
    Matrix.toLinAlgEquiv' (modularS q) = weilS A := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  rw [Matrix.toLinAlgEquiv'_apply, weilS_def, LinearMap.smul_apply, Pi.smul_apply,
    weilFourier_apply_eq_sum, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [modularS, Units.val_inv_eq_inv_val, polar_val hq, AddChar.map_neg_eq_inv, mul_assoc]

/-- **`S² = C`** for the modular data of `e(Q)`, `Q` nondegenerate. -/
theorem modularS_mul_self (hA : A.IsNondegenerate) {q : QuadForm (Multiplicative A) ℂ}
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a)) :
    modularS q * modularS q = chargeConjMatrix A := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul, toLinAlgEquiv'_modularS hq, toLinAlgEquiv'_chargeConjMatrix, Module.End.mul_eq_comp,
    weilS_comp_weilS hA]

variable (A) in
theorem chargeConjMatrix_mul_self : chargeConjMatrix A * chargeConjMatrix A = 1 := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul, map_one, toLinAlgEquiv'_chargeConjMatrix, Module.End.mul_eq_comp,
    chargeConj_comp_chargeConj, Module.End.one_eq_id]

/-- **`S⁻¹ = C S`** for the modular data of `e(Q)`, `Q` nondegenerate. -/
theorem chargeConjMatrix_mul_modularS_mul_self (hA : A.IsNondegenerate)
    {q : QuadForm (Multiplicative A) ℂ}
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a)) :
    chargeConjMatrix A * modularS q * modularS q = 1 := by
  rw [mul_assoc, modularS_mul_self hA hq, chargeConjMatrix_mul_self]

/-- The inverse S-matrix `C S` has kernel `|A|^{-1/2} e(+b(a, b))`. -/
theorem chargeConjMatrix_mul_modularS_mulVec {q : QuadForm (Multiplicative A) ℂ}
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a))
    (x : A → ℂ) (a : A) :
    (chargeConjMatrix A * modularS q).mulVec x a = (√(Nat.card A) : ℂ)⁻¹ *
      ∑ b : A, expCircle (A.toFiniteBilinearModule.pairing a b) * x b := by
  rw [← Matrix.toLinAlgEquiv'_apply, map_mul, toLinAlgEquiv'_chargeConjMatrix,
    toLinAlgEquiv'_modularS hq, mul_apply_eq_comp, chargeConj_apply, weilS_def,
    LinearMap.smul_apply, Pi.smul_apply, weilFourier_apply_eq_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [FiniteBilinearModule.pairing_neg_left, neg_neg]

omit [DecidableEq A] in
/-- The Gauss sum of the twists `e(Q)` is the Gauss sum of `(A, Q)`. -/
theorem sum_twist_eq_gaussSum {q : QuadForm (Multiplicative A) ℂ}
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a)) :
    ∑ a : A, (q (Multiplicative.ofAdd a) : ℂ) = A.gaussSum := by
  rw [A.gaussSum_eq_sum]
  exact Finset.sum_congr rfl fun a _ ↦ hq a

/-- **The modular relation `(ST)³ = e(σ/8) · C`** for the modular data of `e(Q)`, with `σ` the
Gauss-sum invariant of `(A, Q)`. -/
theorem modularS_mul_modularT_pow_three_eq_gaussSign (hA : A.IsNondegenerate)
    {q : QuadForm (Multiplicative A) ℂ}
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a)) :
    (modularS q * modularT q) ^ 3 =
      expCircle (ZMod.toRatAddCircle 8 A.gaussSign) • chargeConjMatrix A := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_pow, map_mul, map_smul, toLinAlgEquiv'_modularS hq, toLinAlgEquiv'_modularT hq,
    toLinAlgEquiv'_chargeConjMatrix, weilS_mul_weilT_pow_three hA]

/-- **The anomaly of the modular relation is the phase of the Gauss sum of the twists:**
`(ST)³ = (G / √|A|) · C` with `G = ∑_a q(a)`. -/
theorem modularS_mul_modularT_pow_three (hA : A.IsNondegenerate)
    {q : QuadForm (Multiplicative A) ℂ}
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a)) :
    (modularS q * modularT q) ^ 3 =
      ((∑ a : A, (q (Multiplicative.ofAdd a) : ℂ)) / √(Nat.card A)) • chargeConjMatrix A := by
  rw [modularS_mul_modularT_pow_three_eq_gaussSign hA hq, sum_twist_eq_gaussSum hq,
    hA.gaussSum_eq]
  congr 1
  have h : (√(Nat.card A) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.card_pos
  field_simp

end ModularData

section Braidings

variable (M : FiniteQuadraticModule) [Fintype M] [DecidableEq M]

theorem quadForm_val_of_eq (Q : RSymbols (FSymbols.ofMul ℂ (Multiplicative M)))
    (h : quadForm Q = QuadForm.ofQuadraticMap M.quadratic expChar) (a : M) :
    (quadForm Q (Multiplicative.ofAdd a) : ℂ) = expCircle (M.quadratic a) := by
  rw [h]
  rfl

/-- **The modular anomaly of a braiding is its Gauss sum.** For a braiding of `M`-graded modules
over the trivial associator with twist `e(Q)`, `M` nondegenerate, the modular data satisfies
`S² = C` and `(ST)³ = (∑_a R^{aa} / √|M|) · C`. -/
theorem braiding_modular (hM : M.IsNondegenerate)
    (Q : RSymbols (FSymbols.ofMul ℂ (Multiplicative M)))
    (h : quadForm Q = QuadForm.ofQuadraticMap M.quadratic expChar) :
    modularS (quadForm Q) * modularS (quadForm Q) = chargeConjMatrix M ∧
      (modularS (quadForm Q) * modularT (quadForm Q)) ^ 3 =
        (gaussSum Q / √(Nat.card M)) • chargeConjMatrix M := by
  have hq := quadForm_val_of_eq M Q h
  refine ⟨modularS_mul_self hM hq, ?_⟩
  rw [modularS_mul_modularT_pow_three hM hq, sum_twist_eq_gaussSum hq, gaussSum_eq_gaussSum M Q h]

open IntegralLattice in
/-- **The modular anomaly of a braiding is the central charge.** For the discriminant form of an
even nondegenerate lattice `L`, the modular data of a braiding with twist `e(q_L)` satisfies
`(ST)³ = e((t₊ − t₋)/8) · C` (Milgram). -/
theorem braiding_modularS_mul_modularT_pow_three {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    [Fintype (L.discriminantQuadraticModule hL)] [DecidableEq (L.discriminantQuadraticModule hL)]
    (Q : RSymbols (FSymbols.ofMul ℂ (Multiplicative (L.discriminantQuadraticModule hL))))
    (h : quadForm Q =
      QuadForm.ofQuadraticMap (L.discriminantQuadraticModule hL).quadratic expChar) :
    (modularS (quadForm Q) * modularT (quadForm Q)) ^ 3 =
      expCircle (ZMod.toRatAddCircle 8 ((L.sigPos : ZMod 8) - L.sigNeg)) •
        chargeConjMatrix (L.discriminantQuadraticModule hL) := by
  rw [modularS_mul_modularT_pow_three_eq_gaussSign
    (isNondegenerate_discriminantQuadraticModule L hL) (quadForm_val_of_eq _ Q h),
    gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg]

end Braidings

section Semion

/-- The semion's twist is `e(x²/4)` on `ℤ/2`, the `A₁` form (TauCeti's `zmodStandard 2`). -/
theorem semion_twist (a : ZMod 2) :
    ((twoBraiding unitI unitI_pow_four).quadForm (Multiplicative.ofAdd a) : ℂ) =
      expCircle ((zmodStandard 2 even_two).quadratic a) := by
  rw [AbelianCocycle.quadForm_apply, zmodStandard_quadratic, zmodStandardMap_val]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
  · simp [twoBraiding, ex, show ZMod.val (0 : ZMod 2) = 0 from rfl]
  · have h4 : ((((1 : ZMod 2).val : ℚ) ^ 2 / (2 * ((2 : ℕ) : ℚ)) : ℚ)) = 1 / 4 := by
      rw [show (1 : ZMod 2).val = 1 from rfl]
      norm_num
    rw [h4, expCircle_one_div_four]
    simp [twoBraiding, ex, unitI, show ZMod.val (1 : ZMod 2) = 1 from rfl]

/-- **The semion's modular data is the Weil representation of `A₁`**: `T = diag(1, i)`,
`S = 2^{-1/2} [[1, 1], [1, -1]]`, with `S² = C` and `(ST)³ = e(1/8) · C`. Its anomaly is the
central charge `1`, over the semion's nontrivial associator. -/
theorem semion_modular :
    modularS (A := zmodStandard 2 even_two) (twoBraiding unitI unitI_pow_four).quadForm *
        modularS (A := zmodStandard 2 even_two) (twoBraiding unitI unitI_pow_four).quadForm =
      chargeConjMatrix (zmodStandard 2 even_two) ∧
    (modularS (A := zmodStandard 2 even_two) (twoBraiding unitI unitI_pow_four).quadForm *
        modularT (A := zmodStandard 2 even_two) (twoBraiding unitI unitI_pow_four).quadForm) ^ 3 =
      expCircle (ZMod.toRatAddCircle 8 1) • chargeConjMatrix (zmodStandard 2 even_two) := by
  have hA := isNondegenerate_zmodStandard 2 even_two
  refine ⟨modularS_mul_self hA semion_twist, ?_⟩
  rw [modularS_mul_modularT_pow_three_eq_gaussSign hA semion_twist, gaussSign_zmodStandard_two]

end Semion

section RankOne

variable (N : ℕ) [NeZero N]

/-- The twist of the `⟨2N⟩` braiding is `e(x²/4N)` on `ℤ/2N` (TauCeti's `zmodStandard (2N)`). -/
theorem rankOneBraiding_twist (a : ZMod (2 * N)) :
    ((rankOneBraiding N).quadForm (Multiplicative.ofAdd a) : ℂ) =
      expCircle ((zmodStandard (2 * N) (even_two_mul N)).quadratic a) := by
  rw [AbelianCocycle.quadForm_apply, rankOneBraiding_self, zmodStandard_quadratic,
    zmodStandardMap_val, expCircle_coe, toAdd_ofAdd]
  congr 1
  push_cast
  ring

/-- **The modular data of the `⟨2N⟩` braiding is the Weil representation of `⟨2N⟩`**, with
`S² = C` and `(ST)³ = e(1/8) · C`: central charge `1` for every `N`. -/
theorem rankOneBraiding_modular :
    modularS (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm *
        modularS (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm =
      chargeConjMatrix (zmodStandard (2 * N) (even_two_mul N)) ∧
    (modularS (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm *
        modularT (A := zmodStandard (2 * N) (even_two_mul N)) (rankOneBraiding N).quadForm) ^ 3 =
      expCircle (ZMod.toRatAddCircle 8 1) •
        chargeConjMatrix (zmodStandard (2 * N) (even_two_mul N)) := by
  have hA := isNondegenerate_zmodStandard (2 * N) (even_two_mul N)
  refine ⟨modularS_mul_self hA (rankOneBraiding_twist N), ?_⟩
  rw [modularS_mul_modularT_pow_three hA (rankOneBraiding_twist N)]
  congr 1
  have hsum : ∑ a : ZMod (2 * N), ((rankOneBraiding N).quadForm (Multiplicative.ofAdd a) : ℂ) =
      (rankOneModule N).gaussSum := by
    rw [rankOneModule_gaussSum_eq_sum]
    exact Finset.sum_congr rfl fun a _ ↦ rankOneBraiding_self N (Multiplicative.ofAdd a)
  have hc : Nat.card (zmodStandard (2 * N) (even_two_mul N)) = 2 * N := Nat.card_zmod _
  have h0 : (√(2 * N : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    have := NeZero.pos N
    positivity
  rw [hsum, rankOneModule_gaussSum_eq_signature, hc]
  push_cast
  field_simp

end RankOne

end TauTrack.Braiding
