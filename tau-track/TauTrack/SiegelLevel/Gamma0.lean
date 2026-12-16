import TauTrack.SiegelLevel.Covariance
import TauTrack.Siegel.ThetaModular

/-!
# The theta series of degree `n` on `Γ₀⁽ⁿ⁾(N)`

* `Gamma0 n N`: the subgroup `Γ₀⁽ⁿ⁾(N)` of `Sp(2n, ℤ)` of matrices `(A B; C D)` with
  `C ≡ 0 (mod N)`.
* `exists_eval_zero_of_mem_Gamma0`: for an even lattice `L` whose level divides `N` and
  `γ ∈ Γ₀⁽ⁿ⁾(N)`, every Weil operator `R` of `γ` satisfies `(R f)(0) = c · f(0)` for a scalar
  `c`: evaluation at `0` is an eigenvector of the transpose of `R`. The proof uses the
  covariance of `R` on the multiplication operators only: `R ∘ W(p, 0) = W(A p, C p) ∘ R`, and
  `W(A p, C p) = W(A p, 0)` because `N` kills `A_L` and `N ⟪x, x⟫ ∈ 2ℤ` on `L^∨`.
* `exists_scalar_siegelTheta_smul`: **for `L` even of rank `2k` and level dividing `N`, and
  `γ ∈ Γ₀⁽ⁿ⁾(N)`, there is a scalar `c` with `Θ_L(γ·Z) = c · det(CZ + D)^k · Θ_L(Z)` on `ℍ_n`.**
* `thetaMultiplier hL hk hN : Γ₀⁽ⁿ⁾(N) →* ℂ`: the scalar as a character, with the law
  `siegelTheta_smul_of_mem_Gamma0`.

No Gauss sum of degree `n` is evaluated.
-/

open Matrix Complex Module
open scoped Real RealInnerProductSpace

namespace TauTrack.SiegelLevel

open TauCeti FiniteQuadraticModule ZLattice
open TauTrack.Braiding TauTrack.Braiding.SiegelMetaplecticTower
open TauTrack.Siegel

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The subgroup `Γ₀⁽ⁿ⁾(N)` -/

/-- The lower-left block of the inverse of a symplectic matrix is `−Cᵀ`. -/
theorem coe_inv_inr_inl (γ : symplecticGroup n ℤ) (i j : n) :
    (γ⁻¹).1 (Sum.inr i) (Sum.inl j) = -γ.1 (Sum.inr j) (Sum.inl i) := by
  rw [SymplecticGroup.coe_inv]
  conv_lhs => rw [← fromBlocks_toBlocks γ.1]
  simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, toBlocks₂₁]

/-- The lower-right block of the inverse of a symplectic matrix is `Aᵀ`. -/
theorem coe_inv_inr_inr (γ : symplecticGroup n ℤ) (i j : n) :
    (γ⁻¹).1 (Sum.inr i) (Sum.inr j) = γ.1 (Sum.inl j) (Sum.inl i) := by
  rw [SymplecticGroup.coe_inv]
  conv_lhs => rw [← fromBlocks_toBlocks γ.1]
  simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, toBlocks₁₁]

/-- **The congruence subgroup `Γ₀⁽ⁿ⁾(N)` of `Sp(2n, ℤ)`**: the matrices `(A B; C D)` with
`C ≡ 0 (mod N)`. -/
def Gamma0 (n : Type*) [Fintype n] [DecidableEq n] (N : ℕ) : Subgroup (symplecticGroup n ℤ) where
  carrier := {γ | ∀ i j, (N : ℤ) ∣ γ.1 (Sum.inr i) (Sum.inl j)}
  one_mem' i j := by simp
  mul_mem' {γ δ} hγ hδ i j := by
    rw [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_sum_type]
    exact dvd_add (Finset.dvd_sum fun l _ ↦ Dvd.dvd.mul_right (hγ i l) _)
      (Finset.dvd_sum fun l _ ↦ Dvd.dvd.mul_left (hδ l j) _)
  inv_mem' {γ} hγ i j := by
    rw [coe_inv_inr_inl]
    exact (dvd_neg).mpr (hγ j i)

theorem mem_Gamma0 {N : ℕ} {γ : symplecticGroup n ℤ} :
    γ ∈ Gamma0 n N ↔ ∀ i j, (N : ℤ) ∣ γ.1 (Sum.inr i) (Sum.inl j) := Iff.rfl

theorem Gamma0_one : Gamma0 n 1 = ⊤ :=
  eq_top_iff.mpr fun γ _ i j ↦ by simp

theorem Gamma0_mono {N M : ℕ} (h : N ∣ M) : Gamma0 n M ≤ Gamma0 n N := fun _ hγ i j ↦
  (Int.natCast_dvd_natCast.mpr h).trans (hγ i j)

/-! ## The level kills the discriminant module -/

section Level

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

theorem natCast_smul_mem_of_level_dvd {N : ℕ} (hN : level L ∣ N) {x : E} (hx : x ∈ dual L) :
    (N : ℤ) • x ∈ L := by
  obtain ⟨m, rfl⟩ := hN
  have h := L.smul_mem (m : ℤ) (level_nsmul_mem hx)
  have e : ((level L * m : ℕ) : ℤ) • x = (m : ℤ) • (level L • x) := by
    rw [Nat.cast_mul, mul_comm, mul_smul, natCast_zsmul x (level L)]
  rw [e]
  exact h

theorem zsmul_cls_eq_zero (hL : IsEven L) {N : ℕ} (hN : level L ∣ N) {c : ℤ}
    (hc : (N : ℤ) ∣ c) (x : dual L) : c • cls hL x = 0 := by
  obtain ⟨d, rfl⟩ := hc
  have h0 : (N : ℤ) • cls hL x = 0 := by
    rw [← map_zsmul, cls_eq_zero_iff, Submodule.coe_smul]
    exact natCast_smul_mem_of_level_dvd hN x.2
  rw [mul_comm, mul_smul, h0, smul_zero]

/-- If `N` kills every entry of `C` modulo the level, then `C p` is a tuple of lattice vectors. -/
theorem clsT_mv_eq_zero (hL : IsEven L) {N : ℕ} (hN : level L ∣ N) {C : Matrix n n ℤ}
    (hC : ∀ i j, (N : ℤ) ∣ C i j) (p : n → dual L) : clsT hL (mv C p) = 0 := by
  rw [clsT_mv]
  funext i
  rw [mv_apply]
  exact Finset.sum_eq_zero fun j _ ↦ zsmul_cls_eq_zero hL hN (hC i j) (p j)

/-- `N ⟪x, y⟫` is an integer for `x, y ∈ L^∨` when the level divides `N`. -/
theorem exists_int_natCast_mul_inner {N : ℕ} (hN : level L ∣ N) (x y : dual L) :
    ∃ g : ℤ, (g : ℝ) = N * ⟪(x : E), (y : E)⟫ := by
  obtain ⟨g, hg⟩ := mem_dual.mp x.2 _ (natCast_smul_mem_of_level_dvd hN y.2)
  refine ⟨g, ?_⟩
  rw [← hg, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
  push_cast
  rfl

/-- For `S` symmetric integral with entries divisible by `N` (a multiple of the level), the
quadratic expression `∑_{i,j} S_ij ⟪p_i, p_j⟫` is an even integer. -/
theorem exists_ip_mv_eq_two_mul {N : ℕ} (hN : level L ∣ N) {S : Matrix n n ℤ} (hS : S.IsSymm)
    (hdvd : ∀ i j, (N : ℤ) ∣ S i j) (p : n → dual L) : ∃ r : ℤ, ip p (mv S p) = 2 * r := by
  choose g hg using fun i j ↦ exists_int_natCast_mul_inner hN (p i) (p j)
  let B : Matrix n n ℤ := Matrix.of fun i j ↦ S i j / N
  let G : Matrix n n ℤ := Matrix.of g
  have hB : B.IsSymm := by
    ext i j
    simp only [B, Matrix.transpose_apply, Matrix.of_apply]
    rw [hS.apply]
  have hG : G.IsSymm := by
    ext i j
    simp only [G, Matrix.transpose_apply, Matrix.of_apply]
    have h : (g j i : ℝ) = g i j := by rw [hg, hg, real_inner_comm]
    exact_mod_cast h
  have hGd : ∀ i, Even (G i i) := fun i ↦ by
    obtain ⟨r, hr⟩ := level_dvd_iff.mp hN (p i) (p i).2
    have h : (g i i : ℝ) = 2 * r := by
      rw [hg, real_inner_self_eq_norm_sq, hr]
    have h' : g i i = 2 * r := by exact_mod_cast h
    exact ⟨r, by simp only [G, Matrix.of_apply]; omega⟩
  obtain ⟨r, hr⟩ := even_sum_mul_of_isSymm hB hG hGd
  refine ⟨r, ?_⟩
  rw [ip_mv_right]
  have h1 : ∀ i j, (S i j : ℝ) * ⟪(p i : E), (p j : E)⟫ = ((B i j * G i j : ℤ) : ℝ) := by
    intro i j
    have hSB : S i j = N * B i j := (Int.mul_ediv_cancel' (hdvd i j)).symm
    simp only [G, Matrix.of_apply]
    rw [hSB]
    push_cast
    rw [hg]
    ring
  simp only [h1]
  rw [← two_mul] at hr
  exact_mod_cast congrArg (fun z : ℤ ↦ (z : ℝ)) hr

end Level

/-! ## Evaluation at zero is an eigenvector on `Γ₀⁽ⁿ⁾(N)` -/

section Eigen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- For `γ = (A B; C D) ∈ Γ₀⁽ⁿ⁾(N)` and `N` a multiple of the level, the Weyl operator
`W(γ (p, 0)) = W(A p, C p)` is the multiplication operator `W(A p, 0)`. -/
theorem weylH_mv_of_mem_Gamma0 (hL : IsEven L) {N : ℕ} (hN : level L ∣ N)
    {γ : symplecticGroup n ℤ} (hγ : γ ∈ Gamma0 n N) (p : n → dual L) :
    weylH hL (mv γ.1 (Sum.elim p 0)) = weyl hL (mv γ.1.toBlocks₁₁ p) 0 := by
  have hC : ∀ i j, (N : ℤ) ∣ γ.1.toBlocks₂₁ i j := fun i j ↦ hγ i j
  have hsymm : (γ.1.toBlocks₁₁ᵀ * γ.1.toBlocks₂₁).IsSymm := by
    have h := γ.2
    rw [← fromBlocks_toBlocks γ.1, SymplecticGroup.fromBlocks_mem_iff] at h
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact h.1.symm
  have hdvd : ∀ i j, (N : ℤ) ∣ (γ.1.toBlocks₁₁ᵀ * γ.1.toBlocks₂₁) i j := fun i j ↦ by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ ↦ Dvd.dvd.mul_left (hC l j) _
  rw [weylH, mv_comp_inl, mv_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, mv_zero, mv_zero,
    add_zero, add_zero]
  refine weyl_eq_of_clsT_eq_zero hL _ _ (clsT_mv_eq_zero hL hN hC p) ?_
  obtain ⟨r, hr⟩ := exists_ip_mv_eq_two_mul hN hsymm hdvd p
  rw [ip_mv, ← mv_mul, hr]
  have h : -(π * I * ((2 * r : ℝ) : ℂ)) = ((-r : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- **Evaluation at `0` is an eigenvector on `Γ₀⁽ⁿ⁾(N)`.** If `R` is a Weil operator of
`γ ∈ Γ₀⁽ⁿ⁾(N)` and the level of `L` divides `N`, then `(R f)(0) = c · f(0)` for a scalar `c`
and every `f ∈ ℂ[Aⁿ]`. -/
theorem exists_eval_zero_of_mem_Gamma0 (hL : IsEven L) {k N : ℕ} (hN : level L ∣ N)
    {γ : symplecticGroup n ℤ} (hγ : γ ∈ Gamma0 n N)
    {R : ((n → latticeModule hL) → ℂ) →ₗ[ℂ] ((n → latticeModule hL) → ℂ)}
    (hR : IsWeilOperator hL k γ R) :
    ∃ c : ℂ, ∀ f : (n → latticeModule hL) → ℂ, R f 0 = c * f 0 := by
  refine eq_smul_eval_zero_of_weyl_invariant hL
    ((LinearMap.proj (0 : n → latticeModule hL)) ∘ₗ R) fun p f ↦ ?_
  have hcov := hR.covariant (Sum.elim p 0)
  rw [weylH_mv_of_mem_Gamma0 hL hN hγ, weylH, Sum.elim_comp_inl, Sum.elim_comp_inr] at hcov
  have h := congrArg (fun T ↦ T f 0) hcov
  simp only [LinearMap.comp_apply, weyl_zero_right_apply, pairC_zero_right, one_mul] at h
  simpa using h

variable {k : ℕ}

/-- **Modularity of the degree-`n` theta series on `Γ₀⁽ⁿ⁾(N)` up to a scalar.** For an even
lattice `L` of rank `2k` whose level divides `N`, and `γ ∈ Γ₀⁽ⁿ⁾(N)`, there is `c ∈ ℂ` with
`Θ_L(γ·Z) = c · det(CZ + D)^k · Θ_L(Z)` for every `Z ∈ ℍ_n`. -/
theorem exists_scalar_siegelTheta_smul (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) {γ : symplecticGroup n ℤ} (hγ : γ ∈ Gamma0 n N) :
    ∃ c : ℂ, ∀ Z : SiegelUpperHalfSpace n,
      siegelTheta L (ofInt γ • Z).1 = c * j (ofInt γ).1 Z.1 ^ k * siegelTheta L Z.1 := by
  obtain ⟨R, hR⟩ := exists_isWeilOperator hL hk γ
  obtain ⟨c, hc⟩ := exists_eval_zero_of_mem_Gamma0 hL hN hγ hR
  refine ⟨c, fun Z ↦ ?_⟩
  have h := congrFun (hR.theta Z) 0
  rw [siegelThetaVec_zero, Pi.smul_apply, smul_eq_mul, hc, siegelThetaVec_zero] at h
  rw [h]
  ring

/-! ## The multiplier as a character -/

/-- The point `i · 1` of the Siegel upper half-space. -/
noncomputable def iPoint (n : Type*) [Fintype n] [DecidableEq n] : SiegelUpperHalfSpace n :=
  ⟨(I : ℂ) • (1 : Matrix n n ℂ), by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one], isSiegel_I_smul_one⟩

theorem siegelTheta_iPoint_ne_zero (L : Submodule ℤ E) [DiscreteTopology L] :
    siegelTheta L (iPoint n).1 ≠ 0 := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  change siegelTheta L ((I : ℂ) • (1 : Matrix n n ℂ)) ≠ 0
  rw [siegelTheta_I_smul_one]
  exact pow_ne_zero _ (Siegel.gaussSum_ne_zero L)

/-- The scalar of a transformation law of the theta series is determined by the law. -/
theorem scalar_unique (L : Submodule ℤ E) [DiscreteTopology L] (k : ℕ)
    (γ : symplecticGroup n ℤ) {c c' : ℂ}
    (h : ∀ Z : SiegelUpperHalfSpace n,
      siegelTheta L (ofInt γ • Z).1 = c * j (ofInt γ).1 Z.1 ^ k * siegelTheta L Z.1)
    (h' : ∀ Z : SiegelUpperHalfSpace n,
      siegelTheta L (ofInt γ • Z).1 = c' * j (ofInt γ).1 Z.1 ^ k * siegelTheta L Z.1) :
    c = c' := by
  have h1 := (h (iPoint n)).symm.trans (h' (iPoint n))
  have hj : j (ofInt γ).1 (iPoint n).1 ^ k ≠ 0 :=
    pow_ne_zero _ (j_ne_zero (ofInt γ).2 (iPoint n).2)
  exact mul_right_cancel₀ hj (mul_right_cancel₀ (siegelTheta_iPoint_ne_zero L) h1)

/-- The scalar `c(γ)` of the transformation law of `Θ_L` under `γ ∈ Γ₀⁽ⁿ⁾(N)`. -/
noncomputable def thetaScalar (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (γ : Gamma0 n N) : ℂ :=
  (exists_scalar_siegelTheta_smul hL hk hN γ.2).choose

theorem thetaScalar_spec (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (γ : Gamma0 n N) (Z : SiegelUpperHalfSpace n) :
    siegelTheta L (ofInt (γ : symplecticGroup n ℤ) • Z).1 =
      thetaScalar hL hk hN γ * j (ofInt (γ : symplecticGroup n ℤ)).1 Z.1 ^ k *
        siegelTheta L Z.1 :=
  (exists_scalar_siegelTheta_smul hL hk hN γ.2).choose_spec Z

/-- Any scalar that gives the transformation law under `γ` is `thetaScalar γ`. -/
theorem thetaScalar_eq (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (γ : Gamma0 n N) {c : ℂ}
    (h : ∀ Z : SiegelUpperHalfSpace n,
      siegelTheta L (ofInt (γ : symplecticGroup n ℤ) • Z).1 =
        c * j (ofInt (γ : symplecticGroup n ℤ)).1 Z.1 ^ k * siegelTheta L Z.1) :
    thetaScalar hL hk hN γ = c :=
  scalar_unique L k (γ : symplecticGroup n ℤ) (thetaScalar_spec hL hk hN γ) h

/-- **The multiplier of the degree-`n` theta series, as a character of `Γ₀⁽ⁿ⁾(N)`.** -/
noncomputable def thetaMultiplier (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) : Gamma0 n N →* ℂ where
  toFun := thetaScalar hL hk hN
  map_one' := thetaScalar_eq hL hk hN 1 fun Z ↦ by
    rw [Subgroup.coe_one, map_one, one_smul, Submonoid.coe_one, j_one, one_pow, one_mul, one_mul]
  map_mul' γ δ := thetaScalar_eq hL hk hN (γ * δ) fun Z ↦ by
    rw [Subgroup.coe_mul, map_mul, mul_smul, thetaScalar_spec hL hk hN γ,
      thetaScalar_spec hL hk hN δ, Submonoid.coe_mul,
      j_mul _ _ (isUnit_den (ofInt (δ : symplecticGroup n ℤ)).2 Z.2), mul_pow, ← smul_val]
    ring

/-- **Modularity of the degree-`n` theta series on `Γ₀⁽ⁿ⁾(N)` with a character**: for `L` even
of rank `2k` and level dividing `N`,
`Θ_L(γ·Z) = χ(γ) · det(CZ + D)^k · Θ_L(Z)` for `γ ∈ Γ₀⁽ⁿ⁾(N)`, where
`χ = thetaMultiplier hL hk hN` is a homomorphism `Γ₀⁽ⁿ⁾(N) → ℂ`. -/
theorem siegelTheta_smul_of_mem_Gamma0 (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (γ : Gamma0 n N) (Z : SiegelUpperHalfSpace n) :
    siegelTheta L (ofInt (γ : symplecticGroup n ℤ) • Z).1 =
      thetaMultiplier hL hk hN γ * j (ofInt (γ : symplecticGroup n ℤ)).1 Z.1 ^ k *
        siegelTheta L Z.1 :=
  thetaScalar_spec hL hk hN γ Z

theorem thetaMultiplier_ne_zero (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (γ : Gamma0 n N) : thetaMultiplier (n := n) hL hk hN γ ≠ 0 :=
  ((Group.isUnit γ).map (thetaMultiplier hL hk hN)).ne_zero

/-- The multiplier is characterised by the transformation law. -/
theorem thetaMultiplier_eq (hL : IsEven L) (hk : finrank ℝ E = 2 * k) {N : ℕ}
    (hN : level L ∣ N) (γ : Gamma0 n N) {c : ℂ}
    (h : ∀ Z : SiegelUpperHalfSpace n,
      siegelTheta L (ofInt (γ : symplecticGroup n ℤ) • Z).1 =
        c * j (ofInt (γ : symplecticGroup n ℤ)).1 Z.1 ^ k * siegelTheta L Z.1) :
    thetaMultiplier hL hk hN γ = c :=
  thetaScalar_eq hL hk hN γ h

end Eigen

end TauTrack.SiegelLevel
