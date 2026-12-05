import TauTrack.S73.CobarExt
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PowerSum

/-!
# `Ext¹` of the symmetric functions: the power sums, and the Adams operations

S73 (`docs/S73-PLAN.md` §8.8), round 4. `Λ = SymmetricFunction ℚ` is TauCeti's Hopf algebra of
symmetric functions; by `TauTrack/S73/EulerHopf.lean` its characters are the Euler factors.

* **`skewPrimitive_one_eq_span`**: the primitive elements of `Λ_ℚ` are exactly the span of the
  power sums `p_n`, `n ≥ 1`. Proof: `μ ∘ Δ` is an algebra map that doubles every power sum, so
  under the power-sum presentation `Λ_ℚ = ℚ[p₁, p₂, …]` it is `P ↦ P(2p)`; on the part of
  degree `d` in the `p`'s it is multiplication by `2^d`, and a primitive `x` has `μ Δ x = 2x`,
  so only `d = 1` survives.
* **`ext1BasisPsum`**: `Ext¹_Λ(ℚ, ℚ)` has basis `p₁, p₂, …` (through `ext1OneEquiv` of
  `TauTrack/S73/CobarExt.lean`). These are the logarithmic-derivative coordinates: on the Euler
  factor of an `f` with Satake parameters `α, β`, `p_n ↦ αⁿ + βⁿ`, the coefficients of
  `X d/dX log(1/(1 − αX)(1 − βX))`, i.e. the prime-power values of `Λ_f = μ ⋆ D_log`
  (DICTIONARY §14).
* **`adams n`**: the Adams operation `ψⁿ`, the algebra map `p_k ↦ p_{nk}`, is a bialgebra map
  (`adamsBialgHom`), `ψ¹ = id` and `ψᵐ ∘ ψⁿ = ψ^{mn}`. On `Ext¹(ℚ, ℚ)` it acts by
  `[p_k] ↦ [p_{nk}]` (`ext1_adams_mk`). On characters (Euler factors) it raises the Satake
  parameters to the `n`-th power, `αⁱ ↦ α^{ni}`: Frobenius on the big Witt vectors.

Credits: the Hopf algebra of symmetric functions and its primitives (Geissinger 1977;
Zelevinsky, *Representations of finite classical groups*, LNM 869, 1981; Macdonald, *Symmetric
functions and Hall polynomials*, I.5, from memory); Adams operations (Adams 1962, on `K`-theory;
on `Λ` and Witt vectors, Hazewinkel's survey, from memory). TauCeti supplies `Λ`, its Hopf
structure and the power-sum presentation; Mathlib the homogeneous components.
-/

namespace TauTrack.S73.LambdaExt

open TauCeti TauCeti.SymmetricFunction MvPolynomial TensorProduct Coalgebra
open TauTrack.S73.CobarExt

noncomputable section

/-- The power sum `p_{r+1}` in `Λ_ℚ`. -/
abbrev ps (r : ℕ) : SymmetricFunction ℚ := DirectSum.of _ (r + 1) (stablePsum ℚ r.succ_ne_zero)

theorem psumAlgEquiv_X (r : ℕ) : psumAlgEquiv ℚ (X r) = ps r := by
  rw [psumAlgEquiv_apply, psumAlgHom_X]

/-- The power sums are primitive. -/
theorem ps_mem (r : ℕ) : ps r ∈ skewPrimitive ℚ (1 : SymmetricFunction ℚ) 1 :=
  ⟨counit_of_ne_zero ℚ r.succ_ne_zero _,
    (comul_of_stablePsum ℚ r.succ_ne_zero).trans (add_comm _ _)⟩

/-! ## The doubling map `μ ∘ Δ` -/

/-- `μ ∘ Δ : Λ → Λ`. -/
def dbl : SymmetricFunction ℚ →ₐ[ℚ] SymmetricFunction ℚ :=
  (Algebra.TensorProduct.lmul' ℚ).comp (Bialgebra.comulAlgHom ℚ _)

/-- `μ ∘ Δ` doubles every power sum, so in the power-sum presentation it is `P ↦ P(2p)`. -/
theorem dbl_psumAlgEquiv (P : MvPolynomial ℕ ℚ) :
    dbl (psumAlgEquiv ℚ P) = psumAlgEquiv ℚ (aeval ((2 : ℚ) • X) P) := by
  have h : dbl.comp (psumAlgEquiv ℚ).toAlgHom =
      (psumAlgEquiv ℚ).toAlgHom.comp (aeval ((2 : ℚ) • X)) := by
    refine MvPolynomial.algHom_ext fun r => ?_
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, psumAlgEquiv_X, aeval_X, Pi.smul_apply,
      map_smul, dbl, Bialgebra.comulAlgHom_apply, comul_of_stablePsum, map_add,
      Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul]
    rw [two_smul]
  exact congrArg (fun φ => φ P) h

/-- A primitive element is doubled by `μ ∘ Δ`. -/
theorem dbl_of_mem {x : SymmetricFunction ℚ} (hx : x ∈ skewPrimitive ℚ 1 1) :
    dbl x = (2 : ℚ) • x := by
  simp only [dbl, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    (mem_skewPrimitive.1 hx).comul_eq_tmul_add_tmul, map_add,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, two_smul]

/-! ## Homogeneous components under scaling -/

theorem homogeneousComponent_aeval_smul_X (c : ℚ) (P : MvPolynomial ℕ ℚ) (n : ℕ) :
    homogeneousComponent n (aeval (c • X) P) = c ^ n • homogeneousComponent n P := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  have key : ∀ i, aeval (c • X) (homogeneousComponent i P) = c ^ i • homogeneousComponent i P :=
    fun i => by rw [(homogeneousComponent_isHomogeneous i P).aeval_smul, aeval_X_left_apply]
  simp only [map_sum, key, map_smul, homogeneousComponent_of_mem (homogeneousComponent_mem _ _),
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), smul_zero]

theorem two_pow_ne_two {n : ℕ} (hn : n ≠ 1) : (2 : ℚ) ^ n ≠ 2 := by
  intro h
  exact hn (pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)
    (h.trans (pow_one 2).symm))

/-- If `P(2X) = 2P` then `P` is linear. -/
theorem mem_span_X_of_aeval_two {P : MvPolynomial ℕ ℚ} (h : aeval ((2 : ℚ) • X) P = (2 : ℚ) • P) :
    P ∈ Submodule.span ℚ (Set.range X) := by
  have hc : ∀ n, n ≠ 1 → homogeneousComponent n P = 0 := by
    intro n hn
    have h' := congrArg (homogeneousComponent n) h
    rw [homogeneousComponent_aeval_smul_X, map_smul] at h'
    have h'' : ((2 : ℚ) ^ n - 2) • homogeneousComponent n P = 0 := by
      rw [sub_smul, h', sub_self]
    exact (smul_eq_zero.1 h'').resolve_left (sub_ne_zero.2 (two_pow_ne_two hn))
  have hP : P = homogeneousComponent 1 P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [Finset.sum_eq_single 1 (fun i _ hi => hc i hi)]
    intro h1
    rw [Finset.mem_range, not_lt] at h1
    exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [hP, ← homogeneousSubmodule_one_eq_span_X]
  exact homogeneousComponent_mem _ _

/-! ## The primitives of `Λ_ℚ` -/

/-- **The primitive elements of `Λ_ℚ` are the span of the power sums.** -/
theorem skewPrimitive_one_eq_span :
    skewPrimitive ℚ (1 : SymmetricFunction ℚ) 1 = Submodule.span ℚ (Set.range ps) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨P, rfl⟩ := (psumAlgEquiv ℚ).surjective x
    have h2 : aeval ((2 : ℚ) • X) P = (2 : ℚ) • P := by
      apply (psumAlgEquiv ℚ).injective
      rw [← dbl_psumAlgEquiv, dbl_of_mem hx, map_smul]
    have hmem := Submodule.mem_map_of_mem (f := (psumAlgEquiv ℚ).toLinearMap)
      (mem_span_X_of_aeval_two h2)
    rwa [Submodule.map_span, ← Set.range_comp,
      show (psumAlgEquiv ℚ).toLinearMap ∘ X = ps from funext psumAlgEquiv_X] at hmem
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact ps_mem r

/-- The power sums are linearly independent over `ℚ`. -/
theorem linearIndependent_ps : LinearIndependent ℚ ps := by
  have h := (MvPolynomial.linearIndependent_X ℕ ℚ).map'
    (psumAlgEquiv ℚ).toLinearEquiv.toLinearMap (psumAlgEquiv ℚ).toLinearEquiv.ker
  convert h using 1
  exact funext fun r => (psumAlgEquiv_X r).symm

/-- **`Ext¹_Λ(ℚ, ℚ)` has basis the power sums `p₁, p₂, …`.** -/
def ext1BasisPsum : Module.Basis ℕ ℚ (Ext1 ℚ (1 : SymmetricFunction ℚ) 1) :=
  (Module.Basis.span linearIndependent_ps).map
    ((LinearEquiv.ofEq _ _ skewPrimitive_one_eq_span).symm.trans ext1OneEquiv.symm)

theorem ext1BasisPsum_apply (r : ℕ) :
    ext1BasisPsum r = Ext1.mk ⟨ps r, ps_mem r⟩ := by
  simp only [ext1BasisPsum, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

/-! ## Adams operations -/

/-- The Adams operation `ψⁿ`: the algebra map `p_k ↦ p_{nk}` (for `n ≥ 1`). -/
def adams (n : ℕ) : SymmetricFunction ℚ →ₐ[ℚ] SymmetricFunction ℚ :=
  (psumAlgEquiv ℚ).toAlgHom.comp
    ((rename fun r => n * (r + 1) - 1).comp (psumAlgEquiv ℚ).symm.toAlgHom)

/-- `ψⁿ(p_{r+1}) = p_{n(r+1)}`. -/
@[simp]
theorem adams_ps (n r : ℕ) : adams n (ps r) = ps (n * (r + 1) - 1) := by
  have h : (psumAlgEquiv ℚ).symm (ps r) = X r := by
    rw [← psumAlgEquiv_X, AlgEquiv.symm_apply_apply]
  simp only [adams, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h, rename_X, psumAlgEquiv_X]

theorem adams_one : adams 1 = AlgHom.id ℚ _ :=
  algHom_ext_of_stablePsum fun r => by simp

theorem adams_comp {m n : ℕ} (hn : n ≠ 0) : (adams m).comp (adams n) = adams (m * n) :=
  algHom_ext_of_stablePsum fun r => by
    have h : n * (r + 1) - 1 + 1 = n * (r + 1) := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero hn r.succ_ne_zero))
    change adams m (adams n (ps r)) = adams (m * n) (ps r)
    simp only [adams_ps, h, mul_assoc]

/-- **`ψⁿ` is a bialgebra map**: it sends primitives `p_k` to primitives `p_{nk}`. -/
def adamsBialgHom (n : ℕ) : SymmetricFunction ℚ →ₐc[ℚ] SymmetricFunction ℚ :=
  BialgHom.ofAlgHom (adams n)
    (algHom_ext_of_stablePsum fun r => by
      change Coalgebra.counit (R := ℚ) (adams n (ps r)) = Coalgebra.counit (R := ℚ) (ps r)
      rw [adams_ps, counit_of_ne_zero ℚ (Nat.succ_ne_zero _),
        counit_of_ne_zero ℚ (Nat.succ_ne_zero _)])
    (algHom_ext_of_stablePsum fun r => by
      change Algebra.TensorProduct.map (adams n) (adams n) (comul (ps r)) = comul (adams n (ps r))
      rw [adams_ps, comul_of_stablePsum ℚ (Nat.succ_ne_zero _),
        comul_of_stablePsum ℚ (Nat.succ_ne_zero _), map_add,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, adams_ps, map_one])

@[simp]
theorem adamsBialgHom_apply (n : ℕ) (x : SymmetricFunction ℚ) : adamsBialgHom n x = adams n x :=
  rfl

/-- **`ψⁿ` on `Ext¹(ℚ, ℚ)`**: `[p_{r+1}] ↦ [p_{n(r+1)}]`. -/
theorem ext1_adams_mk (n r : ℕ) :
    Ext1.mapOne (adamsBialgHom n) (Ext1.mk ⟨ps r, ps_mem r⟩) =
      Ext1.mk ⟨ps (n * (r + 1) - 1), ps_mem _⟩ :=
  congrArg Ext1.mk (Subtype.ext (adams_ps n r))

/-- In the power-sum basis, `ψⁿ` on `Ext¹(ℚ, ℚ)` is `b_r ↦ b_{n(r+1)-1}`. -/
theorem ext1_adams_basis (n r : ℕ) :
    Ext1.mapOne (adamsBialgHom n) (ext1BasisPsum r) = ext1BasisPsum (n * (r + 1) - 1) := by
  rw [ext1BasisPsum_apply, ext1BasisPsum_apply, ext1_adams_mk]

end

end TauTrack.S73.LambdaExt
