module

public import TauCeti.LinearAlgebra.End.CyclicVector
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Cyclic vectors and commuting matrices

Linear algebra for Brandt systems, at no particular level.

* `commute_of_commute_of_cyclic`: **if the vectors `A^{e(k)} v` span `K^ι`, any two matrices
  commuting with `A` commute with each other.** Both are linear combinations of the powers of `A`
  (TauCeti's `Module.End.exists_eq_sum_smul_of_commute`, transported along
  `Matrix.toLinAlgEquiv'`).
* `span_eq_top_of_det_ne_zero`: the vectors `A^{e(k)} v`, `k : ι`, span `K^ι` if the Krylov matrix
  `K_{ik} = (A^{e(k)} v)_i` has nonzero determinant.
* `det_ne_zero_of_mul_eq_one_zmod`: an integer matrix with a left inverse modulo some `p > 1` has
  nonzero determinant: the certificate used for the Krylov matrices.
* `krylov_eq_of_succ`: an integer matrix whose column `0` is `v` and whose column `k + 1` is `A`
  times column `k` is the Krylov matrix `(A^k v)_i`.

These are classical: an endomorphism with a cyclic vector has a commutative commutant, the algebra
of polynomials in it (Frobenius; see N. Jacobson, *Basic Algebra I*, §3.10).
-/

@[expose] public section

open Matrix

namespace TauTrack.TernarySplit.BrandtCyclic

variable {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **A cyclic vector makes the commutant commutative.** If the vectors `A^{e(k)} v` (`k : κ`, a
finite family) span `K^ι`, then any two matrices commuting with `A` commute with each other. -/
theorem commute_of_commute_of_cyclic {A X Y : Matrix ι ι K} {v : ι → K} (e : κ → ℕ)
    (hv : Submodule.span K (Set.range fun k : κ ↦ (A ^ e k) *ᵥ v) = ⊤)
    (hX : Commute A X) (hY : Commute A Y) : Commute X Y := by
  set φ := (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K))
  let f : κ → Module.End K (ι → K) := fun k ↦ φ (A ^ e k)
  have hf : ∀ i j, Commute (f i) (f j) := fun i j ↦ ((Commute.refl A).pow_pow _ _).map φ
  have hfv : (fun k ↦ f k v) = fun k ↦ (A ^ e k) *ᵥ v :=
    funext fun k ↦ Matrix.toLinAlgEquiv'_apply _ _
  have hspan : Submodule.span K (Set.range fun k ↦ f k v) = ⊤ := by
    rw [hfv]
    exact hv
  obtain ⟨c, hc⟩ := Module.End.exists_eq_sum_smul_of_commute hspan hf
    (β := φ X) fun k ↦ (hX.pow_left (e k)).map φ
  obtain ⟨d, hd⟩ := Module.End.exists_eq_sum_smul_of_commute hspan hf
    (β := φ Y) fun k ↦ (hY.pow_left (e k)).map φ
  have h : Commute (φ X) (φ Y) := by
    rw [hc, hd]
    exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
      ((hf i j).smul_left _).smul_right _
  simpa using h.map φ.symm

/-- **A Krylov basis from a determinant.** If `det (A^{e(k)} v)_{i,k} ≠ 0`, the vectors
`A^{e(k)} v` span `K^ι`. -/
theorem span_eq_top_of_det_ne_zero {A : Matrix ι ι K} {v : ι → K} (e : ι → ℕ)
    (h : (Matrix.of fun i k ↦ ((A ^ e k) *ᵥ v) i).det ≠ 0) :
    Submodule.span K (Set.range fun k : ι ↦ (A ^ e k) *ᵥ v) = ⊤ := by
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero h
  have hcol : (Matrix.of fun i k ↦ ((A ^ e k) *ᵥ v) i).col = fun k ↦ (A ^ e k) *ᵥ v := by
    funext k i
    rfl
  rw [hcol] at hli
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

/-- **A determinant certificate modulo `p`.** If `C K ≡ 1 (mod p)` for integer matrices and
`p > 1`, then `det K ≠ 0`. -/
theorem det_ne_zero_of_mul_eq_one_zmod (p : ℕ) [Fact (1 < p)] {C Kz : Matrix ι ι ℤ}
    (h : C.map (Int.cast : ℤ → ZMod p) * Kz.map (Int.cast : ℤ → ZMod p) = 1) : Kz.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hK : (Kz.map (Int.cast : ℤ → ZMod p)).det = 0 := by
    have := (Int.castRingHom (ZMod p)).map_det Kz
    rw [h0, map_zero] at this
    exact this.symm
  rw [hK, mul_zero] at hd
  exact zero_ne_one hd

/-- The entrywise form of the certificate: `C K ≡ 1 (mod p)`. -/
theorem mul_eq_one_zmod_of_forall (p : ℕ) {C Kz : Matrix ι ι ℤ}
    (h : ∀ i j, (p : ℤ) ∣ ∑ l, C i l * Kz l j - if i = j then 1 else 0) :
    C.map (Int.cast : ℤ → ZMod p) * Kz.map (Int.cast : ℤ → ZMod p) = 1 := by
  ext i j
  have hij := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h i j)
  push_cast at hij
  rw [sub_eq_zero] at hij
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
  rw [hij]

/-- **The Krylov matrix from its recursion.** If column `0` of `Kz` is `v` and column `k + 1` is
`A` times column `k`, then column `k` is `A^k v`. -/
theorem krylov_eq_of_succ {n : ℕ} {Az : Matrix ι ι ℤ} {v : ι → ℤ} {Kz : Matrix ι (Fin (n + 1)) ℤ}
    (h0 : ∀ i, Kz i 0 = v i)
    (hs : ∀ k : Fin n, ∀ i, Kz i k.succ = ∑ l, Az i l * Kz l k.castSucc) :
    ∀ k : Fin (n + 1), ∀ i, Kz i k = ((Az ^ (k : ℕ)) *ᵥ v) i := by
  intro k
  induction k using Fin.induction with
  | zero => intro i; simp [h0]
  | succ k ih =>
    intro i
    rw [hs k i, Fin.val_succ, pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ih l]
    rfl

end TauTrack.TernarySplit.BrandtCyclic
