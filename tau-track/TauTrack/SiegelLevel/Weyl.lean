import TauTrack.SiegelLevel.Tuples

/-!
# Weyl operators on `ℂ[A_Lⁿ]` and the three generator operators

For an even lattice `L` with discriminant module `A = L^∨/L`, and tuples `p, t ∈ (L^∨)ⁿ`, the
**Weyl operator** on `ℂ[Aⁿ]` is

  `(W(p, t) f)(a) = exp(−πi ∑_i ⟪p_i, t_i⟫) · e(b(p, a)) · f(a − [t])`.

It depends on the representatives `p, t` in the dual lattice and not only on their classes; the
real inner product of representatives is the half of the commutator pairing that the finite
quadratic module does not see. With this normalisation the three operators of the vector-valued
theta series transform the Weyl operators without any scalar:

* `weilTSiegel_comp_weyl`: `T_S ∘ W(p, t) = W(p + S t, t) ∘ T_S`;
* `weilUSiegel_comp_weyl`: `U_U ∘ W(p, t) = W(U p, Vᵀ t) ∘ U_U` for `U V = V U = 1`;
* `weilFSiegel_comp_weyl`: `F ∘ W(p, t) = W(−t, p) ∘ F`.

In each case the pair `(p, t)` is moved by the corresponding generator `(1 S; 0 1)`,
`(U 0; 0 Vᵀ)`, `(0 −1; 1 0)` of `Sp(2n, ℤ)` acting on `(L^∨)ⁿ ⊕ (L^∨)ⁿ`.

Also here: a linear functional on `ℂ[Aⁿ]` fixed by every multiplication operator `W(p, 0)` is a
multiple of evaluation at `0` (`eq_smul_eval_zero_of_weyl_invariant`). This is the only part of
the Stone–von Neumann uniqueness statement that the level-`N` transformation law needs.
-/

open Matrix Complex Module
open scoped Real RealInnerProductSpace

namespace TauTrack.SiegelLevel

open TauCeti FiniteQuadraticModule ZLattice
open TauTrack.Braiding TauTrack.Braiding.SiegelMetaplecticTower

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- The **Weyl operator** `W(p, t)` on `ℂ[Aⁿ]`, for tuples `p, t` of dual vectors:
`(W(p, t) f)(a) = exp(−πi ∑_i ⟪p_i, t_i⟫) · e(b(p, a)) · f(a − [t])`. -/
noncomputable def weyl (hL : IsEven L) (p t : n → dual L) :
    ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ) where
  toFun f a := cexp (-(π * I * (ip p t : ℝ))) * pairC (latticeModule hL) (clsT hL p) a *
    f (a - clsT hL t)
  map_add' f g := by
    funext a
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem weyl_apply (hL : IsEven L) (p t : n → dual L) (f : (n → latticeModule hL) → ℂ)
    (a : n → latticeModule hL) :
    weyl hL p t f a = cexp (-(π * I * (ip p t : ℝ))) * pairC (latticeModule hL) (clsT hL p) a *
      f (a - clsT hL t) := rfl

/-- `W(p, 0)` is multiplication by the character `e(b(p, ·))`. -/
theorem weyl_zero_right_apply (hL : IsEven L) (p : n → dual L)
    (f : (n → latticeModule hL) → ℂ) (a : n → latticeModule hL) :
    weyl hL p 0 f a = pairC (latticeModule hL) (clsT hL p) a * f a := by
  simp [weyl_apply]

/-- The Weyl operator depends on `t` only through its class once the phase is accounted for. -/
theorem weyl_eq_of_clsT_eq_zero (hL : IsEven L) (p t : n → dual L) (ht : clsT hL t = 0)
    (hph : cexp (-(π * I * (ip p t : ℝ))) = 1) : weyl hL p t = weyl hL p 0 := by
  ext f a
  rw [weyl_apply, weyl_zero_right_apply, ht, hph, one_mul, sub_zero]

/-! ## The translation operator -/

/-- **`T_S ∘ W(p, t) = W(p + S t, t) ∘ T_S`** for symmetric integral `S`. -/
theorem weilTSiegel_comp_weyl (hL : IsEven L) {S : Matrix n n ℤ} (hS : S.IsSymm)
    (p t : n → dual L) :
    weilTSiegel (latticeModule hL) S ∘ₗ weyl hL p t =
      weyl hL (p + mv S t) t ∘ₗ weilTSiegel (latticeModule hL) S := by
  ext f a
  obtain ⟨w, rfl⟩ := clsT_surjective hL a
  simp only [LinearMap.comp_apply, weilTSiegel_apply, weyl_apply]
  rw [← clsT_sub, expCircle_weilTPhase_clsT hL hS, expCircle_weilTPhase_clsT hL hS, pairC_clsT,
    pairC_clsT]
  have key : ip w (mv S w) - ip p t + 2 * ip p w =
      -ip (p + mv S t) t + 2 * ip (p + mv S t) w + ip (w - t) (mv S (w - t)) := by
    have h1 : ip (mv S t) w = ip w (mv S t) := ip_comm _ _
    have h2 : ip t (mv S w) = ip w (mv S t) := by
      rw [ip_comm, ip_mv, hS.eq]
    have h3 : ip (mv S t) t = ip t (mv S t) := ip_comm _ _
    simp only [ip_add_left, ip_sub_left, ip_sub_right, mv_sub, h1, h2, h3]
    ring
  have hexp : cexp (π * I * (ip w (mv S w) : ℝ)) *
      (cexp (-(π * I * (ip p t : ℝ))) * cexp (2 * π * I * (ip p w : ℝ))) =
      cexp (-(π * I * (ip (p + mv S t) t : ℝ))) * cexp (2 * π * I * (ip (p + mv S t) w : ℝ)) *
        cexp (π * I * (ip (w - t) (mv S (w - t)) : ℝ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hk := congrArg (fun r : ℝ ↦ (r : ℂ)) key
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at hk
    linear_combination (π * I) * hk
  linear_combination f (clsT hL (w - t)) * hexp

/-! ## The basis-change operator -/

/-- **`U_U ∘ W(p, t) = W(U p, Vᵀ t) ∘ U_U`** for `U V = V U = 1`. -/
theorem weilUSiegel_comp_weyl (hL : IsEven L) {U V : Matrix n n ℤ} (hVU : V * U = 1)
    (p t : n → dual L) :
    weilUSiegel (latticeModule hL) U ∘ₗ weyl hL p t =
      weyl hL (mv U p) (mv Vᵀ t) ∘ₗ weilUSiegel (latticeModule hL) U := by
  ext f a
  simp only [LinearMap.comp_apply, weilUSiegel_apply, weyl_apply, tupleAct_eq_mv]
  have h1 : ip (mv U p) (mv Vᵀ t) = ip p t := by
    rw [ip_mv, ← mv_mul, ← Matrix.transpose_mul, hVU, Matrix.transpose_one, mv_one]
  have h2 : pairC (latticeModule hL) (clsT hL (mv U p)) a =
      pairC (latticeModule hL) (clsT hL p) (mv Uᵀ a) := by
    rw [clsT_mv, pairC_mv]
  have h3 : mv Uᵀ (a - clsT hL (mv Vᵀ t)) = mv Uᵀ a - clsT hL t := by
    rw [mv_sub, clsT_mv, ← mv_mul, ← Matrix.transpose_mul, hVU, Matrix.transpose_one, mv_one]
  rw [h1, h2, h3]

/-! ## The finite Fourier transform -/

/-- **`F ∘ W(p, t) = W(−t, p) ∘ F`**. -/
theorem weilFSiegel_comp_weyl (hL : IsEven L) (p t : n → dual L) :
    weilFSiegel (latticeModule hL) ∘ₗ weyl hL p t =
      weyl hL (-t) p ∘ₗ weilFSiegel (latticeModule hL) := by
  classical
  let _ : Fintype (latticeModule hL) := Fintype.ofFinite _
  ext f a
  simp only [LinearMap.comp_apply, weyl_apply, weilFSiegel_apply, Complex.real_smul,
    prod_expCircle_neg_pairing]
  rw [← Equiv.sum_comp (Equiv.addRight (clsT hL t))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : pairC (latticeModule hL) a (b + clsT hL t) =
      pairC (latticeModule hL) a b * pairC (latticeModule hL) a (clsT hL t) :=
    pairC_add_right _ _ _ _
  have h2 : pairC (latticeModule hL) (clsT hL p) (b + clsT hL t) =
      pairC (latticeModule hL) (clsT hL p) b * cexp (2 * π * I * (ip p t : ℝ)) := by
    rw [pairC_add_right, pairC_clsT]
  have h3 : pairC (latticeModule hL) (a - clsT hL p) b =
      pairC (latticeModule hL) a b * (pairC (latticeModule hL) (clsT hL p) b)⁻¹ :=
    pairC_sub_left _ _ _ _
  have h4 : pairC (latticeModule hL) (clsT hL (-t)) a =
      (pairC (latticeModule hL) a (clsT hL t))⁻¹ := by
    rw [clsT_neg, pairC_neg_left, pairC_comm]
  have h5 : cexp (-(π * I * (ip (-t) p : ℝ))) =
      cexp (-(π * I * (ip p t : ℝ))) * cexp (2 * π * I * (ip p t : ℝ)) := by
    rw [← Complex.exp_add, ip_neg_left, ip_comm t p]
    congr 1
    push_cast
    ring
  rw [h1, h2, h3, h4, h5, mul_inv, mul_inv, inv_inv]
  ring

/-! ## Functionals fixed by the multiplication operators -/

/-- A linear functional on `ℂ[Aⁿ]` fixed by every multiplication operator `W(p, 0)` is a
multiple of evaluation at `0`. -/
theorem eq_smul_eval_zero_of_weyl_invariant (hL : IsEven L)
    (ℓ : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ (p : n → dual L) (f : (n → latticeModule hL) → ℂ), ℓ (weyl hL p 0 f) = ℓ f) :
    ∃ c : ℂ, ∀ f : (n → latticeModule hL) → ℂ, ℓ f = c * f 0 := by
  classical
  let _ : Fintype (latticeModule hL) := Fintype.ofFinite _
  have hzero : ∀ a : n → latticeModule hL, a ≠ 0 → ℓ (Pi.single a 1) = 0 := by
    intro a ha
    obtain ⟨b, hb⟩ := exists_pairC_ne_one (isNondegenerate_latticeModule hL) ha
    obtain ⟨p, rfl⟩ := clsT_surjective hL b
    have hW : weyl hL p 0 (Pi.single a (1 : ℂ)) =
        pairC (latticeModule hL) (clsT hL p) a • Pi.single a (1 : ℂ) := by
      funext c
      rw [weyl_zero_right_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hc : c = a
      · rw [hc]
      · rw [Pi.single_eq_of_ne hc, mul_zero, mul_zero]
    have h := hℓ p (Pi.single a 1)
    rw [hW, map_smul, smul_eq_mul] at h
    have h' : (pairC (latticeModule hL) (clsT hL p) a - 1) * ℓ (Pi.single a 1) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hb)
  refine ⟨ℓ (Pi.single 0 1), fun f ↦ ?_⟩
  have hf : f = ∑ a : n → latticeModule hL, f a • Pi.single a (1 : ℂ) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum, Finset.sum_eq_single 0]
  · rw [map_smul, smul_eq_mul, mul_comm]
  · intro a _ ha
    rw [map_smul, hzero a ha, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end TauTrack.SiegelLevel
