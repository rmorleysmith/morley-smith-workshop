module

public import TauTrack.S73.LevelTwoNewform
public import TauTrack.Braiding.LevelTwoJoint
public import TauTrack.Braiding.ShimuraRayJoint
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# S75 R2 stage 2: the twists `f₂ ⊗ ψ` and their root number `ψ(−2)`

`f₂ = η⁸(z)η⁸(2z)Θ_{D₄}` is the level-`2` newform of weight `10`, with `f₂(−1/(2z)) = −32z¹⁰f₂(z)`
(S73). Tau Ceti's `CuspForm.twist` makes `f₂ ⊗ ψ = Σ ψ(n) a(n) qⁿ` a cusp form on `Γ₁(2r²)` for a
character `ψ` modulo `r`. This file computes its Fricke transform for primitive quadratic `ψ`
modulo an odd `r`, following Atkin–Li.

* **The matrix identity** (`f2_translate_fricke`). If `r ∣ 2uv + 1`, the matrix
  `γ = ((2uv+1)/r, u; 2v, r)` lies in `Γ₀(2)` and
  `(1, u/r; 0, 1) W_{2r²} = r · γ · W₂ · (1, v/r; 0, 1)`, so
  `f₂(u/r − 1/(2r²z)) = −32 r¹⁰ z¹⁰ f₂(z + v/r)`.
* **The Birch sum** `H_ψ(τ) = Σ_{a mod r} ψ(a) f₂(τ + a/r)` (`birch_fricke`). The involution
  `u ↦ −(2u)⁻¹` of `(ℤ/r)ˣ` matches the translates, and `ψ(−(2u)⁻¹) = ψ(−2)ψ(u)` for quadratic
  `ψ`, so `H_ψ(−1/(2r²z)) = −32 r¹⁰ z¹⁰ ψ(−2) H_ψ(z)`.
* **The twist** (`twistF2_apply`). Mathlib's `𝓕ψ = g(ψ) ψ⁻¹(−·)` for primitive `ψ` makes
  `f₂ ⊗ ψ = r⁻¹ g(ψ) ψ(−1) H_ψ`, hence `W_{2r²}(f₂ ⊗ ψ) = −ψ(−2)(f₂ ⊗ ψ)`
  (`normalizedFricke_twistF2`). Tau Ceti's sign lemma then gives
  `Λ(f₂ ⊗ ψ, 10 − s) = ψ(−2) Λ(f₂ ⊗ ψ, s)` (`twistF2_functional_equation`), the classical
  `w(f ⊗ χ) = w(f) χ(−N)` with `w(f₂) = +1`, `N = 2`. When `ψ(−2) = −1`, `L(f₂ ⊗ ψ, 5) = 0`.
* **Discriminant characters** (`twist_chiD_functional_equation`). For an odd fundamental
  discriminant `D`, Tau Ceti's Kronecker character `χ_D` is primitive and quadratic of level `|D|`,
  and the root number is `χ_D(−2) = sign(D) χ₈(D)`. For `D = −t` it is `+1` when `t ≡ 3 (mod 8)`
  and `−1` when `t ≡ 7 (mod 8)` (`chiD_neg_two_of_neg`). On odd `m`, `χ_{−t}` is S76's ray
  character (`chiD_natCast_eq_rayChi`).
* **The class `t ≡ 7 (mod 8)`** (`class_seven_twist_and_ray`). For squarefree `t ≡ 7 (mod 8)`,
  `L(f₂ ⊗ χ_{−t}, 5) = 0` and S76's ray is empty, `b(tm²) = 0` for all `m ≥ 1`.

Classical: Atkin and Li (1978) for the pseudo-eigenvalue of a twist; Shimura (1973) and
Waldspurger (1981) for the link between the weight-`11/2` coefficients and the central values.
Waldspurger's theorem is not used or proved here.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex ModularForm TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauTrack.S75.TwistFricke

open TauTrack.S73.LevelTwo

theorem coe_frickeGL_smul (L : ℕ) [NeZero L] (z : ℍ) :
    ((frickeGL ℝ L • z : ℍ) : ℂ) = -1 / ((L : ℂ) * z) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [val_det_frickeGL]; exact_mod_cast NeZero.pos L)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, coe_frickeGL]

/-- **The Atkin–Li matrix identity for `f₂`**: if `r ∣ 2uv + 1`, then
`f₂(u/r − 1/(2r²z)) = −32 r¹⁰ z¹⁰ f₂(z + v/r)`. -/
theorem f2_translate_fricke {r L : ℕ} [NeZero r] [NeZero L] (hL : L = 2 * r ^ 2) {u v : ℤ}
    (huv : (r : ℤ) ∣ 2 * u * v + 1) (z : ℍ) :
    f2 (((u : ℝ) / r) +ᵥ (frickeGL ℝ L • z)) =
      -(32 * (r : ℂ) ^ 10 * (z : ℂ) ^ 10) * f2 (((v : ℝ) / r) +ᵥ z) := by
  obtain ⟨a, ha⟩ := huv
  set y : ℍ := ((v : ℝ) / r) +ᵥ z with hy
  let γ : SL(2, ℤ) := ⟨!![a, u; 2 * v, r], by
    simp only [Matrix.det_fin_two_of]
    linarith⟩
  have hγ : γ ∈ Gamma0 2 := by
    rw [Gamma0_mem]
    simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_ofNat]
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hmem : mapGL ℝ γ ∈ Γ₂ := Subgroup.mem_map_of_mem _ hγ
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hy0 : (y : ℂ) ≠ 0 := ne_zero y
  have hyc : (y : ℂ) = v / r + z := by rw [hy, coe_vadd]; push_cast; ring
  have hvz : (v : ℂ) + r * z ≠ 0 := by
    rw [show (v : ℂ) + r * z = r * y by rw [hyc]; field_simp]
    exact mul_ne_zero hr hy0
  have e : ∀ i j, ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((!![a, u; 2 * v, (r : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := fun i j ↦ by
    rw [mapGL_coe_matrix]
    rfl
  have hden : denom (mapGL ℝ γ) ((frickeGL ℝ 2 • y : ℍ) : ℂ) = r * z / y := by
    rw [UpperHalfPlane.denom, e, e, coe_frickeGL_smul 2 y]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hyc]
    push_cast
    field_simp
    ring
  have hpt : ((u : ℝ) / r) +ᵥ (frickeGL ℝ L • z) = mapGL ℝ γ • (frickeGL ℝ 2 • y) := by
    apply UpperHalfPlane.ext
    rw [coe_vadd, coe_frickeGL_smul, UpperHalfPlane.coe_smul_of_det_pos (by simp),
      coe_frickeGL_smul, UpperHalfPlane.num, UpperHalfPlane.denom, e, e, e, e]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hyc, hL]
    push_cast
    field_simp
    have haC : (2 * u * v + 1 : ℂ) = r * a := by exact_mod_cast ha
    linear_combination (-(r : ℂ) * z) * haC
  rw [hpt, SlashInvariantForm.slash_action_eqn'' f2 hmem, f2_fricke, hden]
  field_simp

/-! ## Sums over units and the involution `u ↦ −(2u)⁻¹` -/

section Units

variable {r : ℕ}

/-- A sum against a multiplicative character only sees the units. -/
theorem sum_mulChar_eq_sum_units [NeZero r] (χ : MulChar (ZMod r) ℂ) (G : ZMod r → ℂ) :
    ∑ a, χ a * G a = ∑ u : (ZMod r)ˣ, χ u * G u := by
  classical
  have hsub : Finset.univ.map ⟨((↑) : (ZMod r)ˣ → ZMod r), Units.val_injective⟩ ⊆
      Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (f := fun a ↦ χ a * G a) ?_, Finset.sum_map]
  · rfl
  · intro a _ ha
    have hna : ¬ IsUnit a := fun h ↦ ha (Finset.mem_map.mpr ⟨h.unit, Finset.mem_univ _, rfl⟩)
    rw [MulChar.map_nonunit χ hna, zero_mul]

/-- The involution `u ↦ −(2u)⁻¹` of `(ZMod r)ˣ`, for a unit `two` standing for `2`. -/
def iota (two u : (ZMod r)ˣ) : (ZMod r)ˣ := -(two * u)⁻¹

theorem iota_iota (two u : (ZMod r)ˣ) : iota two (iota two u) = u := by
  rw [iota, iota, mul_neg, inv_neg, neg_neg, mul_inv_rev, inv_inv, mul_comm two u,
    mul_inv_cancel_right]

/-- `iota` as a permutation. -/
def iotaEquiv (two : (ZMod r)ˣ) : Equiv.Perm (ZMod r)ˣ :=
  Function.Involutive.toPerm (iota two) (iota_iota two)

theorem two_mul_iota_add_one (two u : (ZMod r)ˣ) :
    (two : ZMod r) * u * (iota two u : ZMod r) + 1 = 0 := by
  have h : ((two * u * iota two u : (ZMod r)ˣ) : ZMod r) = -1 := by
    rw [iota, mul_neg, mul_inv_cancel, Units.val_neg, Units.val_one]
  push_cast at h
  rw [h, neg_add_cancel]

theorem apply_mul_self_of_isQuadratic {χ : MulChar (ZMod r) ℂ} (hχ : χ.IsQuadratic)
    (u : (ZMod r)ˣ) : χ u * χ u = 1 := by
  have h1 : χ u * χ ↑u⁻¹ = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rcases hχ u with h | h | h
  · rw [h, zero_mul] at h1
    exact absurd h1 zero_ne_one
  · rw [h, one_mul]
  · rw [h]
    norm_num

/-- For a quadratic `χ`: `χ(−(2u)⁻¹) = χ(−2) χ(u)`. -/
theorem apply_iota_of_isQuadratic {χ : MulChar (ZMod r) ℂ} (hχ : χ.IsQuadratic)
    {two : (ZMod r)ˣ} (htwo : (two : ZMod r) = 2) (u : (ZMod r)ˣ) :
    χ (iota two u) = χ (-2) * χ u := by
  set x : (ZMod r)ˣ := -(two * u) with hx
  have hxv : (x : ZMod r) = -2 * u := by rw [hx, Units.val_neg, Units.val_mul, htwo]; ring
  have hinv : iota two u = x⁻¹ := by rw [iota, hx, inv_neg]
  have h1 : χ (iota two u) * χ x = 1 := by
    rw [hinv, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h2 := apply_mul_self_of_isQuadratic hχ x
  have h3 : χ (iota two u) = χ x := by
    calc χ (iota two u) = χ (iota two u) * (χ x * χ x) := by rw [h2, mul_one]
      _ = χ x := by rw [← mul_assoc, h1, one_mul]
  rw [h3, hxv, map_mul]

end Units

/-! ## The Birch sum and its Fricke transform -/

section Birch

variable {r : ℕ} [NeZero r]

/-- **The Birch sum** `H_ψ(τ) = Σ_{a mod r} ψ(a) f₂(τ + a/r)`. -/
noncomputable def birch (ψ : DirichletCharacter ℂ r) (τ : ℍ) : ℂ :=
  ∑ a : ZMod r, ψ a * f2 (((a.val : ℝ) / r) +ᵥ τ)

/-- **`W_{2r²}` on the Birch sum**: for a quadratic `ψ` modulo an odd `r`,
`H_ψ(−1/(2r²z)) = −32 r¹⁰ z¹⁰ ψ(−2) H_ψ(z)`. -/
theorem birch_fricke {ψ : DirichletCharacter ℂ r} (hψ : ψ.IsQuadratic) {two : (ZMod r)ˣ}
    (htwo : (two : ZMod r) = 2) {L : ℕ} [NeZero L] (hL : L = 2 * r ^ 2) (z : ℍ) :
    birch ψ (frickeGL ℝ L • z) = -(32 * (r : ℂ) ^ 10 * (z : ℂ) ^ 10) * ψ (-2) * birch ψ z := by
  unfold birch
  rw [sum_mulChar_eq_sum_units ψ (fun a ↦ f2 (((a.val : ℝ) / r) +ᵥ (frickeGL ℝ L • z))),
    sum_mulChar_eq_sum_units ψ (fun a ↦ f2 (((a.val : ℝ) / r) +ᵥ z))]
  have key : ∀ u : (ZMod r)ˣ,
      ψ u * f2 ((((u : ZMod r).val : ℝ) / r) +ᵥ (frickeGL ℝ L • z)) =
        -(32 * (r : ℂ) ^ 10 * (z : ℂ) ^ 10) * ψ (-2) *
          (ψ (iota two u) * f2 ((((iota two u : ZMod r).val : ℝ) / r) +ᵥ z)) := by
    intro u
    have hdvd : (r : ℤ) ∣ 2 * ((u : ZMod r).val : ℤ) * ((iota two u : ZMod r).val : ℤ) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← htwo]
      exact two_mul_iota_add_one two u
    have h := f2_translate_fricke hL hdvd z
    simp only [Int.cast_natCast] at h
    rw [h, apply_iota_of_isQuadratic hψ htwo]
    have hsq : ψ (-2) * ψ (-2) = 1 := by
      have := apply_mul_self_of_isQuadratic hψ (-two)
      rwa [Units.val_neg, htwo] at this
    linear_combination (32 * (r : ℂ) ^ 10 * (z : ℂ) ^ 10 * ψ u *
      f2 ((((iota two u : ZMod r).val : ℝ) / r) +ᵥ z)) * hsq
  have hsum : ∑ u : (ZMod r)ˣ, ψ (iota two u) * f2 ((((iota two u : ZMod r).val : ℝ) / r) +ᵥ z) =
      ∑ u : (ZMod r)ˣ, ψ u * f2 ((((u : ZMod r).val : ℝ) / r) +ᵥ z) :=
    Fintype.sum_equiv (iotaEquiv two) _ _ fun _ ↦ rfl
  rw [Finset.sum_congr rfl fun u _ ↦ key u, ← Finset.mul_sum, hsum]

end Birch

/-! ## The twist `f₂ ⊗ ψ` and its Fricke eigenvalue -/

section Twist

variable {r : ℕ} [NeZero r]

instance neZero_level : NeZero (2 * r ^ 2) :=
  ⟨mul_ne_zero two_ne_zero (pow_ne_zero 2 (NeZero.ne r))⟩

omit [NeZero r] in
theorem two_mul_dvd_level : 2 * r ∣ 2 * r ^ 2 := ⟨r, by ring⟩

omit [NeZero r] in
theorem mul_self_dvd_level : r * r ∣ 2 * r ^ 2 := ⟨2, by ring⟩

/-- **The twist `f₂ ⊗ ψ = Σ ψ(n) a(n) qⁿ`** on `Γ₁(2r²)`, as Tau Ceti's `CuspForm.twist`. -/
noncomputable def twistF2 (ψ : DirichletCharacter ℂ r) :
    CuspForm ((Gamma1 (2 * r ^ 2)).map (mapGL ℝ)) 10 :=
  CuspForm.twist (ψ : ZMod r → ℂ) two_mul_dvd_level mul_self_dvd_level f2₁

theorem coeff_twistF2 (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    (qExpansion 1 (twistF2 ψ)).coeff n = ψ n * aLift n := by
  rw [twistF2, CuspForm.qExpansion_twist_coeff]
  congr 1
  exact TauTrack.Braiding.LevelTwoJoint.coeff_f2 n

/-- For primitive quadratic `ψ`, the twist is a multiple of the Birch sum:
`f₂ ⊗ ψ = r⁻¹ g(ψ) ψ(−1) H_ψ` (Mathlib's `𝓕ψ = g(ψ) ψ⁻¹(−·)`). -/
theorem twistF2_apply {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (τ : ℍ) :
    twistF2 ψ τ = (r : ℂ)⁻¹ * gaussSum ψ ZMod.stdAddChar * ψ (-1) * birch ψ τ := by
  have hcoe : ⇑f2₁ = ⇑f2 := rfl
  rw [twistF2, CuspForm.twist_apply, birch, Finset.mul_sum, Finset.mul_sum, hcoe]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hprim.fourierTransform_eq_inv_mul_gaussSum, hψ.inv, neg_eq_neg_one_mul, map_mul]
  ring

theorem twistF2_fricke_apply {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive)
    (hψ : ψ.IsQuadratic) (hr : Nat.Coprime 2 r) (z : ℍ) :
    twistF2 ψ (frickeGL ℝ (2 * r ^ 2) • z) =
      -(32 * (r : ℂ) ^ 10 * (z : ℂ) ^ 10) * ψ (-2) * twistF2 ψ z := by
  rw [twistF2_apply hprim hψ, twistF2_apply hprim hψ,
    birch_fricke hψ (two := ZMod.unitOfCoprime 2 hr) (by simp) rfl]
  ring

/-- **The Atkin–Li pseudo-eigenvalue**: `W_{2r²}(f₂ ⊗ ψ) = −ψ(−2) · (f₂ ⊗ ψ)` for a primitive
quadratic character `ψ` modulo an odd `r`. -/
theorem normalizedFricke_twistF2 {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive)
    (hψ : ψ.IsQuadratic) (hr : Nat.Coprime 2 r) :
    normalizedFrickeOperatorCusp 10 (twistF2 ψ) = (-ψ (-2)) • twistF2 ψ := by
  apply DFunLike.ext
  intro z
  rw [coe_normalizedFrickeOperatorCusp]
  have hdet : (0 : ℝ) < ((frickeGL ℝ (2 * r ^ 2)).det : ℝ) := val_det_frickeGL_pos
  have hσ : UpperHalfPlane.σ (frickeGL ℝ (2 * r ^ 2)) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ (2 * r ^ 2)) z = ((2 * r ^ 2 : ℕ) : ℂ) * z := by
    simp [denom]
  have hL : (((2 * r ^ 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne (2 * r ^ 2))
  have hN : atkinLehnerNormalizer (2 * r ^ 2) 10 = 1 / ((2 * r ^ 2 : ℕ) : ℂ) ^ 4 := by
    have hs : ((√((2 * r ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = ((2 * r ^ 2 : ℕ) : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
      norm_num
    rw [atkinLehnerNormalizer_def, show (2 - 10 : ℤ) = -8 by norm_num, zpow_neg,
      show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, zpow_natCast, show 8 = 2 * 4 by norm_num,
      pow_mul, hs, one_div]
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [Pi.smul_apply, hN, FunLike.coe_smul, Pi.smul_apply, ModularForm.slash_apply,
    twistF2_fricke_apply hprim hψ hr, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  field_simp
  push_cast
  ring

theorem I_zpow_ten : I ^ (10 : ℤ) = -1 := by
  rw [show (10 : ℤ) = ((10 : ℕ) : ℤ) from rfl, zpow_natCast, show 10 = 2 * 5 by norm_num,
    pow_mul, I_sq]
  norm_num

/-- **The functional equation of `L(f₂ ⊗ ψ, s)`, root number `ψ(−2)`**:
`Λ_{2r²}(10 − s) = ψ(−2) Λ_{2r²}(s)` for `Λ_{2r²}(s) = (2r²)^{s/2}(2π)^{−s}Γ(s)L(f₂ ⊗ ψ, s)`. -/
theorem twistF2_functional_equation {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive)
    (hψ : ψ.IsQuadratic) (hr : Nat.Coprime 2 r) (s : ℂ) :
    CuspForm.frickeCompletedL (twistF2 ψ) ((2 * r ^ 2).toPNat (NeZero.pos _)) (10 - s) =
      ψ (-2) * CuspForm.frickeCompletedL (twistF2 ψ) ((2 * r ^ 2).toPNat (NeZero.pos _)) s := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    (twistF2 ψ) (normalizedFricke_twistF2 hprim hψ hr) s
  rw [show ((10 : ℤ) : ℂ) = 10 by norm_num] at h
  rw [h, I_zpow_ten]
  ring

theorem ten_pos : (0 : ℤ) < 10 := by norm_num

/-- **Odd sign forces a central zero**: if `ψ(−2) = −1` then `L(f₂ ⊗ ψ, 5) = 0`. -/
theorem L_twistF2_five_eq_zero {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive)
    (hψ : ψ.IsQuadratic) (hr : Nat.Coprime 2 r) (h : ψ (-2) = -1) :
    ModularForm.L ten_pos (twistF2 ψ) 5 = 0 := by
  have hz := CuspForm.L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul (twistF2 ψ) ten_pos
    (normalizedFricke_twistF2 hprim hψ hr) (by rw [h, I_zpow_ten]; norm_num)
  rwa [show ((10 : ℤ) : ℂ) / 2 = 5 by norm_num] at hz

end Twist

/-! ## The characters of odd fundamental discriminants -/

section Discriminant

open TauCeti.Multiquadratic

/-- The Kronecker character `χ_D = (D/·)` of a fundamental discriminant, with complex values, at
level `|D|` (Tau Ceti's `fundamentalDiscriminantCharCast`). -/
noncomputable abbrev chiD {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    DirichletCharacter ℂ D.natAbs :=
  fundamentalDiscriminantCharCast ℂ D hD

/-- `χ_D(−2) = sign(D) · χ₈(D)`. -/
theorem chiD_neg_two {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    chiD hD (-2) = (D.sign : ℂ) * (ZMod.χ₈ (D : ZMod 8) : ℂ) := by
  rw [show (-2 : ZMod D.natAbs) = (-1) * 2 by ring, map_mul]
  simp only [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one,
    fundamentalDiscriminantChar_two]

theorem coprime_two_natAbs {D : ℤ} (hodd : Odd D) : Nat.Coprime 2 D.natAbs :=
  (Nat.coprime_two_left).mpr (Int.natAbs_odd.mpr hodd)

/-- **The functional equation of `L(f₂ ⊗ χ_D, s)` for an odd fundamental discriminant `D`**:
`Λ(10 − s) = sign(D) χ₈(D) Λ(s)` at level `2D²`, the classical root number `χ_D(−2)`. -/
theorem twist_chiD_functional_equation {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : Odd D)
    [NeZero D.natAbs] (s : ℂ) :
    CuspForm.frickeCompletedL (twistF2 (chiD hD)) ((2 * D.natAbs ^ 2).toPNat (NeZero.pos _))
        (10 - s) =
      (D.sign : ℂ) * (ZMod.χ₈ (D : ZMod 8) : ℂ) *
        CuspForm.frickeCompletedL (twistF2 (chiD hD)) ((2 * D.natAbs ^ 2).toPNat (NeZero.pos _))
          s := by
  rw [twistF2_functional_equation (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) (coprime_two_natAbs hodd), chiD_neg_two]

/-- On odd `m`, `χ_{−t}(m)` is S76's ray character `χ_t(m) = (−t/m)`. -/
theorem chiD_natCast_eq_rayChi {t m : ℕ} (hD : Int.IsFundamentalDiscr (-(t : ℤ))) (hm : Odd m) :
    chiD hD m = (TauTrack.Braiding.ShimuraRay.rayChi t m : ℂ) := by
  rw [TauTrack.Braiding.ShimuraRay.rayChi_apply, ite_eq_left hm, chiD,
    show ((m : ℕ) : ZMod (-(t : ℤ)).natAbs) = ((m : ℤ) : ZMod (-(t : ℤ)).natAbs) by push_cast; rfl,
    fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_natCast_eq_jacobiSym hD hm]

/-- For `D = −t`, `t ≡ 3 (mod 4)`: the root number is `+1` if `t ≡ 3 (mod 8)` and `−1` if
`t ≡ 7 (mod 8)`. -/
theorem chiD_neg_two_of_neg {t : ℕ} (hD : Int.IsFundamentalDiscr (-(t : ℤ))) (ht : t % 4 = 3) :
    chiD hD (-2) = if t % 8 = 7 then -1 else 1 := by
  rw [chiD_neg_two]
  have hsign : (-(t : ℤ)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
  have h8 := ZMod.χ₈_int_eq_if_mod_eight (-(t : ℤ))
  push_cast at h8 ⊢
  rw [hsign, h8]
  split_ifs <;> first | omega | norm_num

/-- `−t` is a fundamental discriminant for squarefree `t ≡ 3 (mod 4)`. -/
theorem isFundamentalDiscr_neg {t : ℕ} (ht : t % 4 = 3) (hsq : Squarefree t) :
    Int.IsFundamentalDiscr (-(t : ℤ)) :=
  Int.isFundamentalDiscr_iff_squarefree.mpr
    (Or.inl ⟨by omega, (Int.squarefree_natCast.mpr hsq).neg⟩)

/-- **The class `t ≡ 7 (mod 8)` seen from both sides.** For squarefree `t ≡ 7 (mod 8)`, the
twist `f₂ ⊗ χ_{−t}` has root number `−1`, so `L(f₂ ⊗ χ_{−t}, 5) = 0`; and S76's ray of the
weight-`11/2` form is empty: `b(tm²) = 0` for every `m ≥ 1` (`cubeSum_P4Z_class_seven`).
Waldspurger's theorem (not proved here) ties `b(t)²` to `L(f₂ ⊗ χ_{−t}, 5)`; here both vanish for their own
reasons, the sign of a functional equation on one side and a congruence on the other. -/
theorem class_seven_twist_and_ray {t : ℕ} (ht : t % 8 = 7) (hsq : Squarefree t)
    [NeZero (-(t : ℤ)).natAbs] :
    ModularForm.L ten_pos (twistF2 (chiD (isFundamentalDiscr_neg (by omega) hsq))) 5 = 0 ∧
      ∀ m : ℕ, m ≠ 0 →
        TauTrack.Braiding.ShimuraLift.cubeSum TauTrack.Braiding.ShimuraLift.P4Z
          (t * m ^ 2) = 0 := by
  have hD := isFundamentalDiscr_neg (t := t) (by omega) hsq
  have hodd : Odd (-(t : ℤ)) := by
    rw [odd_neg, Int.odd_natCast, Nat.odd_iff]
    omega
  refine ⟨L_twistF2_five_eq_zero (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) (coprime_two_natAbs hodd) ?_,
    fun m hm ↦ TauTrack.Braiding.ShimuraRayJoint.cubeSum_P4Z_class_seven ht hm⟩
  rw [chiD_neg_two_of_neg hD (by omega)]
  simp [ht]

end Discriminant

end TauTrack.S75.TwistFricke
