/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# The parity of the rank of a symmetric matrix over `𝔽₂`

Linear algebra for the parity law of Monsky's matrix (`MonskyParity.lean`).

* `even_rank_of_dotProduct_mulVec_self`: a square matrix `T` over a field with `xᵀ T x = 0` for
  every `x` (an alternating matrix) has even rank. This is the matrix form of Tau Ceti's
  `LinearMap.BilinForm.IsAlt.finrank_ker_mod_two` (symplectic bases, recalled).
* `even_rank_of_symm_of_diag_eq_zero`: over `𝔽₂`, a symmetric matrix with zero diagonal has even
  rank.
* `rank_add_vecMulVec_mulVec`: `rank (S + (S z) fᵀ) = rank S` when `f · z = 0`.
* `rank_add_vecMulVec_of_not_mem_range`: `rank (S + e fᵀ) = rank S + 1` when `S z = 0`,
  `f · z = 1` and `e` is not in the column space of `S`.
* `rank_cast_eq_diag_dotProduct`: **the parity of a symmetric matrix over `𝔽₂`** (recalled; the
  diagonal is the characteristic vector of the form, as in Wu's formula). If `Sᵀ = S` and
  `S y = diag S`, then `rank S ≡ diag S · y (mod 2)`.

For the last, `x ↦ xᵀ S x = diag S · x` is linear over `𝔽₂`, so `T = S + (diag S)(diag S)ᵀ` is
alternating. If `diag S · y = 0`, then `T = S + (S y)(diag S)ᵀ` has the rank of `S`; otherwise
`T y = 0`, and `S = T + (diag S)(diag S)ᵀ` has rank one more than `T`.
-/

namespace TauTrack.CongruentDescent

open Matrix Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Rank, kernel and rank-one updates over a field -/

section Field

variable {K : Type*} [Field K]

omit [DecidableEq ι] in
/-- Rank and nullity of a square matrix add up to its size. -/
theorem rank_add_finrank_ker (T : Matrix ι ι K) :
    T.rank + finrank K (LinearMap.ker T.mulVecLin) = Fintype.card ι := by
  rw [← finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

omit [DecidableEq ι] in
theorem vecMulVec_mulVec_eq_smul (e f x : ι → K) : vecMulVec e f *ᵥ x = (f ⬝ᵥ x) • e := by
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **An alternating matrix has even rank**: if `xᵀ T x = 0` for every `x`, then `rank T` is
even. -/
theorem even_rank_of_dotProduct_mulVec_self (T : Matrix ι ι K) (hT : ∀ x, x ⬝ᵥ T *ᵥ x = 0) :
    Even T.rank := by
  set B := Matrix.toBilin' T
  have hB : B.IsAlt := fun x => by rw [toBilin'_apply']; exact hT x
  have hmod := hB.finrank_ker_mod_two
  have hker : LinearMap.ker B = LinearMap.ker Tᵀ.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
    constructor
    · intro h
      funext i
      have := LinearMap.congr_fun h (Pi.single i 1)
      rwa [toBilin'_apply', dotProduct_mulVec, dotProduct_single_one, LinearMap.zero_apply] at this
    · intro h
      refine LinearMap.ext fun y => ?_
      rw [toBilin'_apply', dotProduct_mulVec, h, zero_dotProduct, LinearMap.zero_apply]
  have hrk := rank_add_finrank_ker Tᵀ
  rw [rank_transpose, ← hker, Module.finrank_fintype_fun_eq_card] at *
  rw [Nat.even_iff]
  omega

omit [DecidableEq ι] in
/-- **A rank-one update inside the column space**: `rank (S + (S z) fᵀ) = rank S` when
`f · z = 0`. -/
theorem rank_add_vecMulVec_mulVec (S : Matrix ι ι K) (z f : ι → K) (hfz : f ⬝ᵥ z = 0) :
    (S + vecMulVec (S *ᵥ z) f).rank = S.rank := by
  have h1 : ∀ x, (S + vecMulVec (S *ᵥ z) f) *ᵥ x = S *ᵥ (x + (f ⬝ᵥ x) • z) := fun x => by
    rw [add_mulVec, vecMulVec_mulVec_eq_smul, mulVec_add, mulVec_smul]
  have h2 : ∀ x, S *ᵥ x = (S + vecMulVec (S *ᵥ z) f) *ᵥ (x - (f ⬝ᵥ x) • z) := fun x => by
    rw [h1, dotProduct_sub, dotProduct_smul, hfz, smul_eq_mul, mul_zero, sub_zero,
      sub_add_cancel]
  have hr : LinearMap.range (S + vecMulVec (S *ᵥ z) f).mulVecLin =
      LinearMap.range S.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, by rw [mulVecLin_apply, mulVecLin_apply, h1]⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, by rw [mulVecLin_apply, mulVecLin_apply, ← h2]⟩
  rw [← finrank_range_mulVecLin, hr, finrank_range_mulVecLin]

omit [DecidableEq ι] in
/-- **A rank-one update outside the column space**: `rank (S + e fᵀ) = rank S + 1` when
`S z = 0`, `f · z = 1` and `e` is not in the column space of `S`. -/
theorem rank_add_vecMulVec_of_not_mem_range (S : Matrix ι ι K) (e f z : ι → K)
    (hz : S *ᵥ z = 0) (hfz : f ⬝ᵥ z = 1) (he : e ∉ LinearMap.range S.mulVecLin) :
    (S + vecMulVec e f).rank = S.rank + 1 := by
  have he0 : e ≠ 0 := fun h => he (h ▸ Submodule.zero_mem _)
  have h1 : ∀ x, (S + vecMulVec e f) *ᵥ x = S *ᵥ x + (f ⬝ᵥ x) • e := fun x => by
    rw [add_mulVec, vecMulVec_mulVec_eq_smul]
  have h2 : ∀ x, S *ᵥ x = (S + vecMulVec e f) *ᵥ (x - (f ⬝ᵥ x) • z) := fun x => by
    rw [h1, mulVec_sub, mulVec_smul, hz, smul_zero, sub_zero, dotProduct_sub, dotProduct_smul,
      hfz, smul_eq_mul, mul_one, sub_self, zero_smul, add_zero]
  have hez : (S + vecMulVec e f) *ᵥ z = e := by rw [h1, hz, hfz, one_smul, zero_add]
  have hr : LinearMap.range (S + vecMulVec e f).mulVecLin =
      LinearMap.range S.mulVecLin ⊔ K ∙ e := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [mulVecLin_apply, h1]
      exact Submodule.add_mem_sup ⟨x, rfl⟩
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, by rw [mulVecLin_apply, mulVecLin_apply, ← h2]⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨z, by rw [mulVecLin_apply, hez]⟩
  have hdisj : Disjoint (LinearMap.range S.mulVecLin) (K ∙ e) :=
    (Submodule.disjoint_span_singleton' he0).mpr he
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range S.mulVecLin) (K ∙ e)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton he0] at hsup
  rw [← finrank_range_mulVecLin, hr, hsup, finrank_range_mulVecLin]

end Field

/-! ### Symmetric matrices over `𝔽₂` -/

section ZModTwo

/-- In characteristic `2`, a symmetric double sum is the sum of its diagonal. -/
theorem sum_sum_eq_sum_diag_of_symm {α : Type*} (s : Finset α) (g : α → α → ZMod 2)
    (hg : ∀ i j, g i j = g j i) : ∑ i ∈ s, ∑ j ∈ s, g i j = ∑ i ∈ s, g i i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Finset.sum_add_distrib, ih]
    have hs : ∑ j ∈ s, g a j + ∑ i ∈ s, g i a = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by rw [hg j a, CharTwo.add_self_eq_zero]
    linear_combination hs

omit [DecidableEq ι] in
/-- Over `𝔽₂`, `xᵀ S x = diag S · x` for symmetric `S`. -/
theorem dotProduct_mulVec_self_of_symm (S : Matrix ι ι (ZMod 2)) (hS : Sᵀ = S) (x : ι → ZMod 2) :
    x ⬝ᵥ S *ᵥ x = S.diag ⬝ᵥ x := by
  have hsum : x ⬝ᵥ S *ᵥ x = ∑ i, ∑ j, x i * S i j * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum, sum_sum_eq_sum_diag_of_symm _ _ fun i j => by
    rw [← transpose_apply S j i, hS]; ring]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply]
  generalize x i = a
  generalize S i i = b
  revert a b; decide

/-- **Over `𝔽₂`, a symmetric matrix with zero diagonal has even rank.** -/
theorem even_rank_of_symm_of_diag_eq_zero (T : Matrix ι ι (ZMod 2)) (hT : Tᵀ = T)
    (hd : ∀ i, T i i = 0) : Even T.rank := by
  refine even_rank_of_dotProduct_mulVec_self T fun x => ?_
  rw [dotProduct_mulVec_self_of_symm T hT]
  exact Finset.sum_eq_zero fun i _ => by rw [diag_apply, hd, zero_mul]

/-- **The parity of a symmetric matrix over `𝔽₂`.** If `Sᵀ = S` and `S y = diag S`, then
`rank S ≡ diag S · y (mod 2)`. -/
theorem rank_cast_eq_diag_dotProduct (S : Matrix ι ι (ZMod 2)) (hS : Sᵀ = S) (y : ι → ZMod 2)
    (hy : S *ᵥ y = S.diag) : (S.rank : ZMod 2) = S.diag ⬝ᵥ y := by
  set d := S.diag with hd
  set T := S + vecMulVec d d with hTdef
  have hTsymm : Tᵀ = T := by rw [hTdef, transpose_add, hS, transpose_vecMulVec]
  have hTdiag : ∀ i, T i i = 0 := fun i => by
    rw [hTdef, Matrix.add_apply, vecMulVec_apply, hd, diag_apply]
    generalize S i i = a
    revert a; decide
  have hTeven := even_rank_of_symm_of_diag_eq_zero T hTsymm hTdiag
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (d ⬝ᵥ y) with h0 | h1
  · -- `T = S + (S y) dᵀ` has the rank of `S`.
    have hT' : T = S + vecMulVec (S *ᵥ y) d := by rw [hy]
    have hrk : T.rank = S.rank := by
      rw [hT']
      exact rank_add_vecMulVec_mulVec S y d h0
    rw [h0, ZMod.natCast_eq_zero_iff_even, ← hrk]
    exact hTeven
  · -- `T y = 0` and `S = T + d dᵀ`.
    have hTy : T *ᵥ y = 0 := by
      rw [hTdef, add_mulVec, vecMulVec_mulVec_eq_smul, hy, h1, one_smul]
      funext i
      rw [Pi.add_apply, Pi.zero_apply, CharTwo.add_self_eq_zero]
    have hST : S = T + vecMulVec d d := by
      rw [hTdef, add_assoc]
      have : vecMulVec d d + vecMulVec d d = 0 := by
        ext i j; rw [Matrix.add_apply, Matrix.zero_apply, CharTwo.add_self_eq_zero]
      rw [this, add_zero]
    have hdT : d ∉ LinearMap.range T.mulVecLin := by
      rintro ⟨x, hx⟩
      rw [mulVecLin_apply] at hx
      have : d ⬝ᵥ y = 0 := by
        rw [← hx, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hTsymm, hTy,
          zero_dotProduct]
      rw [this] at h1
      exact zero_ne_one h1
    have hrk : S.rank = T.rank + 1 := by
      conv_lhs => rw [hST]
      exact rank_add_vecMulVec_of_not_mem_range T d d y hTy h1 hdT
    rw [h1, hrk, ZMod.natCast_eq_one_iff_odd]
    exact hTeven.add_one

end ZModTwo

end TauTrack.CongruentDescent
