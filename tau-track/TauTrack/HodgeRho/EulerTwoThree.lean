import TauTrack.HodgeRho.FrobeniusSplit
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The Euler factors of `H⁴(E_i² × E_ρ²)` at `2` and `3`

FrobeniusSplit showed that an arithmetic Frobenius lift `φ` at `p = 2, 3` preserves
`(⋀⁴ V_ℓ)^{I_p}` and splits it into a `14`-dimensional `p²`-eigenspace and a `6`-dimensional
`−p²`-eigenspace. Here that split is read as the local factor:
`det(1 − X φ | (⋀⁴ V_ℓ)^{I_p}) = (1 − p²X)¹⁴ (1 + p²X)⁶`, i.e. `(1 − 4X)¹⁴ (1 + 4X)⁶` at `2`
and `(1 − 9X)¹⁴ (1 + 9X)⁶` at `3`.

## Our route

`charpoly_of_split`: an endomorphism of a finite-dimensional space whose `a`- and
`−a`-eigenspaces (`a ≠ −a`) fill it has the eigenbasis built from bases of the two eigenspaces
(`Submodule.prodEquivOfIsCompl`); its matrix there is diagonal, so its characteristic polynomial
is `(X − a)^m (X + a)^n`, and for **every** basis `b` the reversed characteristic polynomial
`det(1 − X · [φ]_b)` (Mathlib's `Matrix.charpolyRev`) is `(1 − aX)^m (1 + aX)^n`
(`Matrix.reverse_charpoly`, `LinearMap.charpoly_toMatrix`). `charpoly_restrict` passes to the
restriction to an invariant subspace (`Module.End.genEigenspace_restrict`).

## Results

* `charpoly_of_split`, `charpoly_restrict`: the abstract statements.
* `euler_two`, `euler_three`: **for an arithmetic Frobenius lift `φ` at `p = 2` (resp. `3`) and
  `ℓ ≠ p`, the restriction `φ_I` of `⋀⁴ρ_ℓ(φ)` to `(⋀⁴ V_ℓ)^{I_p}` has characteristic polynomial
  `(X − p²)¹⁴ (X + p²)⁶`, and `det(1 − X [φ_I]_b) = (1 − p²X)¹⁴ (1 + p²X)⁶` in every basis `b`.**
  Named input: (iv) of LocalInertia (`hdiag`: an element of `I_p` fixing the CM field of the
  additive curve and acting by a scalar `≠ ±1` on its eigenlines), as in FrobeniusSplit; witness
  InertiaInvariants' `model_shape`.

These are the factors at `2` and `3` of 1.169's product
(InertiaInvariants' `euler_factor_two_three`, `scripts/numerics/hrho_badprimes.py`).

Classical sources: Serre–Tate, *Good reduction of abelian varieties* (1968) (the local factor
`det(1 − X φ | V^{I_p})`); Deuring, Shimura–Taniyama (the CM description of `ρ_ℓ`).
-/

open Module Polynomial

namespace TauTrack.HodgeRho.EulerTwoThree

open FrobeniusSplit

/-! ### An endomorphism split by two opposite eigenspaces -/

section Abstract

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
  {A : Module.End k M} {a : k}

/-- The diagonal of the split: `a` on the first block, `−a` on the second. -/
def dg (a : k) (m n : ℕ) : Fin m ⊕ Fin n → k := Sum.elim (fun _ ↦ a) (fun _ ↦ -a)

theorem charpoly_diag (a : k) (m n : ℕ) :
    (Matrix.diagonal (dg a m n)).charpoly = (X - C a) ^ m * (X + C a) ^ n := by
  rw [Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp [dg, Finset.prod_const, sub_eq_add_neg]

theorem charpolyRev_diag (a : k) (m n : ℕ) :
    (Matrix.diagonal (dg a m n)).charpolyRev = (1 - C a * X) ^ m * (1 + C a * X) ^ n := by
  rw [Matrix.charpolyRev, Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_smul,
    ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp only [Pi.smul_apply, smul_eq_mul, dg, Sum.elim_inl,
    Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_neg]
  ring

/-- **An endomorphism whose `a`- and `−a`-eigenspaces fill the space** has characteristic
polynomial `(X − a)^m (X + a)^n`, and `det(1 − X [A]_b) = (1 − aX)^m (1 + aX)^n` in every basis
`b`, with `m`, `n` the dimensions of the eigenspaces. -/
theorem charpoly_of_split (ha : a ≠ -a)
    (hsup : Module.End.eigenspace A a ⊔ Module.End.eigenspace A (-a) = ⊤) :
    A.charpoly = (X - C a) ^ finrank k (Module.End.eigenspace A a) *
        (X + C a) ^ finrank k (Module.End.eigenspace A (-a)) ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k M),
        (LinearMap.toMatrix b b A).charpolyRev =
          (1 - C a * X) ^ finrank k (Module.End.eigenspace A a) *
            (1 + C a * X) ^ finrank k (Module.End.eigenspace A (-a)) := by
  have hc : IsCompl (Module.End.eigenspace A a) (Module.End.eigenspace A (-a)) :=
    ⟨A.disjoint_genEigenspace ha 1 1, codisjoint_iff.mpr hsup⟩
  set m := finrank k (Module.End.eigenspace A a)
  set n := finrank k (Module.End.eigenspace A (-a))
  let bM : Basis (Fin m ⊕ Fin n) k M :=
    ((Module.finBasis k _).prod (Module.finBasis k _)).map (Submodule.prodEquivOfIsCompl _ _ hc)
  have hA (j : Fin m ⊕ Fin n) : A (bM j) = dg a m n j • bM j := by
    rcases j with i | i
    · have h := Module.End.mem_eigenspace_iff.mp (Module.finBasis k _ i).2
      simpa [bM, dg, Basis.prod_apply] using h
    · have h := Module.End.mem_eigenspace_iff.mp (Module.finBasis k _ i).2
      simpa [bM, dg, Basis.prod_apply] using h
  have hmat : LinearMap.toMatrix bM bM A = Matrix.diagonal (dg a m n) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hA, map_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hch : A.charpoly = (X - C a) ^ m * (X + C a) ^ n := by
    rw [← LinearMap.charpoly_toMatrix A bM, hmat, charpoly_diag]
  refine ⟨hch, fun b ↦ ?_⟩
  rw [← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix A bM,
    hmat, Matrix.reverse_charpoly, charpolyRev_diag]

/-- **The split passes to an invariant subspace**: if `W ∩ E_a(F)` and `W ∩ E_{−a}(F)` fill `W`
with dimensions `m`, `n`, the restriction of `F` to `W` has characteristic polynomial
`(X − a)^m (X + a)^n` and `det(1 − X [F|_W]_b) = (1 − aX)^m (1 + aX)^n` in every basis. -/
theorem charpoly_restrict {E : Type*} [AddCommGroup E] [Module k E] (F : Module.End k E)
    (W : Submodule k E) [FiniteDimensional k W] (hW : ∀ x ∈ W, F x ∈ W) (ha : a ≠ -a) {m n : ℕ}
    (hm : finrank k ↥(W ⊓ Module.End.eigenspace F a) = m)
    (hn : finrank k ↥(W ⊓ Module.End.eigenspace F (-a)) = n)
    (hsup : W ⊓ Module.End.eigenspace F a ⊔ W ⊓ Module.End.eigenspace F (-a) = W) :
    (F.restrict hW).charpoly = (X - C a) ^ m * (X + C a) ^ n ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k W),
        (LinearMap.toMatrix b b (F.restrict hW)).charpolyRev =
          (1 - C a * X) ^ m * (1 + C a * X) ^ n := by
  have e (μ : k) : W ⊓ Module.End.eigenspace F μ =
      (Module.End.eigenspace (F.restrict hW) μ).map W.subtype :=
    Submodule.inf_genEigenspace F W hW
  have fr (μ : k) : finrank k (Module.End.eigenspace (F.restrict hW) μ) =
      finrank k ↥(W ⊓ Module.End.eigenspace F μ) := by
    rw [e μ]
    exact (Submodule.equivMapOfInjective _ W.injective_subtype _).finrank_eq
  have hs : Module.End.eigenspace (F.restrict hW) a ⊔
      Module.End.eigenspace (F.restrict hW) (-a) = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_sup, ← e, ← e, hsup, Submodule.map_top, Submodule.range_subtype]
  obtain ⟨h1, h2⟩ := charpoly_of_split ha hs
  rw [fr, fr, hm, hn] at h1 h2
  exact ⟨h1, fun b ↦ h2 b⟩

end Abstract

/-! ### The factors at `2` and `3` -/

section Genuine

open TauCeti FourfoldGalois CMEigenbasis InertiaInvariants LocalFrobenius LocalInertia

local notation "Qbar" => AlgebraicClosure ℚ

/-- The invariants in `⋀⁴` of a finite-dimensional space are finite-dimensional. -/
instance fixed4_finite {k V Γ : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (G : Γ → V →ₗ[k] V) (I : Set Γ) : FiniteDimensional k (fixed4 G I) :=
  Submodule.finiteDimensional_of_le (S₂ := ⋀[k]^4 V) fun _ hx ↦ hx.1

variable {ℓ : ℕ} [Fact ℓ.Prime] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12} {k : Type*} [Field k]
  [Algebra ℤ_[ℓ] k] [CharZero k] {li lr : k} {ei : Basis (Fin 2) k (Vi ℓ k)}
  {er : Basis (Fin 2) k (Vr ℓ k)}

/-- **The Euler factor at `2`**: for an arithmetic Frobenius lift `φ` at `2` and `ℓ ≠ 2`, the
restriction of `⋀⁴ρ_ℓ(φ)` to `(⋀⁴ V_ℓ)^{I_2}` has characteristic polynomial
`(X − 4)¹⁴ (X + 4)⁶`, and `det(1 − X φ | (⋀⁴ V_ℓ)^{I_2}) = (1 − 4X)¹⁴ (1 + 4X)⁶` in every basis.
Given (iv) (`hdiag`). -/
theorem euler_two (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (hℓ : ℓ ≠ 2)
    (hdiag : ∃ σ ∈ inertiaAt 2, σ (ξ ^ 3) = ξ ^ 3 ∧ rhoI ℓ k σ ≠ 1 ∧ rhoI ℓ k σ ≠ -1)
    {φ : AlgebraicClosure ℚ_[2] ≃ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]}
    (hφ : IsArithFrobeniusLift ℚ_[2] φ) :
    ∃ hW : ∀ x ∈ fixed4 (galV ℓ k) (inertiaAt 2),
        (ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap x ∈ fixed4 (galV ℓ k) (inertiaAt 2),
      ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW).charpoly =
          (X - C 4) ^ 14 * (X + C 4) ^ 6 ∧
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
          (b : Basis ι k (fixed4 (galV ℓ k) (inertiaAt 2))),
          (LinearMap.toMatrix b b
              ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW)).charpolyRev =
            (1 - C 4 * X) ^ 14 * (1 + C 4 * X) ^ 6 := by
  obtain ⟨hW, h14, h6, hsup⟩ := frobenius_split_two hli hei hlr her hℓ hdiag hφ
  exact ⟨hW, charpoly_restrict _ _ hW (by norm_num) h14 h6 hsup⟩

/-- **The Euler factor at `3`**: `det(1 − X φ | (⋀⁴ V_ℓ)^{I_3}) = (1 − 9X)¹⁴ (1 + 9X)⁶` in every
basis, and the characteristic polynomial is `(X − 9)¹⁴ (X + 9)⁶`. Given (iv) (`hdiag`). -/
theorem euler_three (hli : li ^ 2 = -1) (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei)
    (hlr : lr ^ 2 + lr + 1 = 0) (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (hℓ : ℓ ≠ 3)
    (hdiag : ∃ σ ∈ inertiaAt 3, σ (ξ ^ 4) = ξ ^ 4 ∧ rhoR ℓ k σ ≠ 1 ∧ rhoR ℓ k σ ≠ -1)
    {φ : AlgebraicClosure ℚ_[3] ≃ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3]}
    (hφ : IsArithFrobeniusLift ℚ_[3] φ) :
    ∃ hW : ∀ x ∈ fixed4 (galV ℓ k) (inertiaAt 3),
        (ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap x ∈ fixed4 (galV ℓ k) (inertiaAt 3),
      ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW).charpoly =
          (X - C 9) ^ 14 * (X + C 9) ^ 6 ∧
        ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
          (b : Basis ι k (fixed4 (galV ℓ k) (inertiaAt 3))),
          (LinearMap.toMatrix b b
              ((ExteriorAlgebra.map (galV ℓ k (glob φ))).toLinearMap.restrict hW)).charpolyRev =
            (1 - C 9 * X) ^ 14 * (1 + C 9 * X) ^ 6 := by
  obtain ⟨hW, h14, h6, hsup⟩ := frobenius_split_three hli hei hlr her hℓ hdiag hφ
  exact ⟨hW, charpoly_restrict _ _ hW (by norm_num) h14 h6 hsup⟩

end Genuine

end TauTrack.HodgeRho.EulerTwoThree
