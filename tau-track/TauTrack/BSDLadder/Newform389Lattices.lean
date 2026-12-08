import TauTrack.S52.Cusp37
import TauTrack.BSDLadder.Newform389Check

/-!
# Quaternary lattices of level 389, their theta series, and cuspidal combinations

The level-389 analogue of `S52/Theta37.lean`, `S52/Shells37.lean` and `S52/Cusp37.lean`, with
representation numbers read through the integer form `qform` of `Newform389Eichler.lean`.

* `Gram389`: an even positive definite Gram matrix `G` of size 4 with `G · A = 389`, `A` integral
  with even diagonal, `det G = 389²`. Its lattice has level exactly 389 (`level_lattice`), and its
  theta series is a modular form of weight 2 on `Γ₀(389)` (`thetaForm`, from TauCeti's
  general-level theorem; the nebentypus is trivial because `389²` is a square).
* `representationNumber_eq_rep`: the representation numbers of the lattice are those of `qform`;
  `finite_qform`: each shell `Q = m` is finite (the box `389 xᵢ² ≤ Q(x) Aᵢᵢ`, `coord_sq_le`).
* `rep_eq_shellCount`: a shell is the count over a box (S52's `shellCount`), when the box is
  large enough.
* `thetaForm_S_smul`: inversion, `θ_L(−1/τ) = −(1/389) τ² θ_{L^∨}(τ)`.
* `comb`, `combCusp`: **a combination `½ Σ wₖ θₖ` with `Σ wₖ = 0` is a cusp form on `Γ₀(389)`**
  (it vanishes at `∞` and at `0`, the two cusps), with `q`-expansion coefficients
  `½ Σ wₖ r_k(2m)` (`qExpansion_combCusp_coeff`).

Lane D of the 8 Dec 2026 push (round 3).
-/

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open Filter Topology
open scoped MatrixGroups

namespace TauTrack.BSDLadder.Newform389

open TauCeti.IntegralLattice TauTrack.S52

/-- The data of an even positive definite quaternary form of determinant `389²` and level
dividing 389: a Gram matrix `G` and the integral matrix `A = 389·G⁻¹` with even diagonal. -/
structure Gram389 where
  /-- The Gram matrix. -/
  G : Matrix (Fin 4) (Fin 4) ℤ
  /-- `389·G⁻¹`. -/
  A : Matrix (Fin 4) (Fin 4) ℤ
  symm : G.IsSymm
  even : ∀ i, Even (G i i)
  evenA : ∀ i, Even (A i i)
  mul : G * A = Matrix.diagonal fun _ ↦ 389
  det : G.det = 151321
  pos : ∀ x : Fin 4 → ℚ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, ((G i j : ℤ) : ℚ) * x j

namespace Gram389

variable (c : Gram389)

/-- The lattice `ℤ⁴ ⊂ ℚ⁴` with Gram matrix `c.G`. -/
noncomputable def lattice : IntegralLattice (Fin 4 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.symm

theorem isEven_lattice : c.lattice.IsEven :=
  (isEven_ofGramMatrix_iff _ _ _).mpr c.even

theorem isPosDef_lattice : c.lattice.IsPosDef := by
  rw [isPosDef_iff]
  intro x hx
  rw [lattice, form_ofGramMatrix_basisFun_apply]
  exact c.pos x hx

theorem determinant_lattice : c.lattice.determinant = 151321 := by
  rw [lattice, determinant_ofGramMatrix, c.det]

instance : c.lattice.IsNondegenerate :=
  ⟨(c.lattice.determinant_ne_zero_iff).mp (by rw [determinant_lattice]; norm_num)⟩

/-- The level divides 389: `389·G⁻¹` is integral with even diagonal. -/
theorem level_lattice_dvd : c.lattice.level ∣ 389 := by
  have h := (c.lattice.level_dvd_iff_gramMatrix
    (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) 389).mpr ?_
  · exact_mod_cast h
  refine ⟨c.A, c.evenA, ?_⟩
  have hG : c.lattice.gramMatrix (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) = c.G :=
    gramMatrix_ofGramMatrix _ _ _
  rw [hG]
  have hmul : c.G.map (Int.cast : ℤ → ℚ) * ((1 / 389 : ℚ) • c.A.map (Int.cast : ℤ → ℚ)) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) c.mul
    simp only [Matrix.map_mul_intCast] at h
    rw [Matrix.mul_smul, h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> norm_num
  rw [Matrix.inv_eq_right_inv hmul, smul_smul]
  norm_num

/-- **The level is 389.** -/
theorem level_lattice : c.lattice.level = 389 := by
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 389)).mp c.level_lattice_dvd with h | h
  · exfalso
    have hu := (c.lattice.level_eq_one_iff.mp h).2
    have hc := (c.lattice.isUnimodular_iff_natCard_discriminantGroup_eq_one).mp hu
    rw [c.lattice.natCard_discriminantGroup, discriminant_def, determinant_lattice] at hc
    norm_num at hc
  · exact h

theorem finrank_lattice : finrank ℤ c.lattice = 4 := by
  rw [finrank_carrier, Module.finrank_fin_fun]

theorem signedDiscr_realModel_lattice :
    ZLattice.signedDiscr (c.lattice.realModel c.isPosDef_lattice) = 151321 := by
  rw [signedDiscr_realModel, finrank_lattice, determinant_lattice]
  norm_num

/-- The nebentypus is trivial: the discriminant `389²` is a square. -/
theorem nebentypus_realModel_lattice :
    ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice).nebentypus ℂ
      ⟨2, by simp [finrank_carrier]⟩ = 1 :=
  (ZLattice.IsEven.nebentypus_eq_one_iff_isSquare _ _).mpr
    ⟨389, by rw [signedDiscr_realModel_lattice]; norm_num⟩

/-- **The theta series of the lattice as a modular form of weight 2 on `Γ₀(389)`.** -/
noncomputable def thetaForm : ModularForm ((Gamma0 389).map (mapGL ℝ)) 2 :=
  (ZLattice.thetaFormGamma0
    ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice)
    (k := 2) (by simp [finrank_carrier])
    c.nebentypus_realModel_lattice).mcast rfl
    (by rw [level_realModel, level_lattice])

theorem coe_thetaForm :
    ⇑c.thetaForm = ZLattice.thetaSeries (c.lattice.realModel c.isPosDef_lattice) := by
  funext z
  unfold thetaForm
  exact (ModularForm.mcast_apply _ _ _ z).trans (congrFun (ZLattice.coe_thetaFormGamma0 _ _ _) z)

/-- The `m`-th coefficient of the theta series is the number of lattice vectors with `Q = 2m`. -/
theorem qExpansion_thetaForm_coeff (m : ℕ) :
    (qExpansion 1 c.thetaForm).coeff m = (c.lattice.representationNumber (2 * m) : ℂ) := by
  rw [coe_thetaForm]
  exact c.isEven_lattice.qExpansion_thetaSeries_realModel_coeff c.isPosDef_lattice m

/-! ### Coordinates -/

/-- `G·A = 389`, entry by entry, over `ℚ`. -/
theorem row_mul (k i : Fin 4) :
    ∑ j, ((c.G k j : ℤ) : ℚ) * ((c.A j i : ℤ) : ℚ) = if k = i then 389 else 0 := by
  have h := congrFun (congrFun c.mul k) i
  rw [Matrix.mul_apply, Matrix.diagonal_apply] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  exact h'

theorem form_lattice (x y : Fin 4 → ℚ) :
    c.lattice.form x y = ∑ i, x i * ∑ j, ((c.G i j : ℤ) : ℚ) * y j :=
  form_ofGramMatrix_basisFun_apply _ _ _ _

/-- **The box.** `389·xᵢ² ≤ Q(x)·Aᵢᵢ`: Cauchy–Schwarz between `x` and the `i`-th column of
`G⁻¹`. -/
theorem coord_sq_le (x : Fin 4 → ℚ) (i : Fin 4) :
    389 * x i ^ 2 ≤ c.lattice.form x x * ((c.A i i : ℤ) : ℚ) := by
  set y : Fin 4 → ℚ := fun j ↦ ((c.A j i : ℤ) : ℚ) / 389 with hy
  have hGy : ∀ k, ∑ j, ((c.G k j : ℤ) : ℚ) * y j = if k = i then 1 else 0 := by
    intro k
    have h := c.row_mul k i
    simp only [hy, mul_div_assoc']
    rw [← Finset.sum_div, h]
    split_ifs <;> norm_num
  have hxy : c.lattice.form x y = x i := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hyy : c.lattice.form y y = ((c.A i i : ℤ) : ℚ) / 389 := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hy]
  have hyx : c.lattice.form y x = x i := by
    rw [← hxy]
    exact c.lattice.isSymm.eq y x
  have hs : ∀ z, 0 ≤ c.lattice.form z z := by
    intro z
    have hp := c.isPosDef_lattice
    rw [isPosDef_iff] at hp
    by_cases hz : z = 0
    · simp [hz]
    · exact (hp z hz).le
  have hcs := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le c.lattice.form hs x y
  rw [hxy, hyx, hyy] at hcs
  linarith

/-- Integer coordinates on the lattice. -/
noncomputable def coordEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] c.lattice :=
  ofGramMatrixBasisFunEquiv c.G c.symm

theorem coe_coordEquiv (v : Fin 4 → ℤ) :
    (c.coordEquiv v : Fin 4 → ℚ) = fun j ↦ (v j : ℚ) :=
  coe_ofGramMatrixBasisFunEquiv_apply _ _ _

/-- The norm of a lattice point is `qform` of its coordinates. -/
theorem norm_coordEquiv (v : Fin 4 → ℤ) :
    c.lattice.norm (c.coordEquiv v : Fin 4 → ℚ) = (qform c.G v : ℤ) := by
  rw [norm_apply, coe_coordEquiv, form_lattice, qform_eq]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The representation numbers of the lattice are those of `qform`.** -/
theorem representationNumber_eq_rep (n : ℤ) :
    c.lattice.representationNumber (n : ℚ) = rep c.G n := by
  have hset : c.lattice.vectorsOfNorm (n : ℚ) =
      c.coordEquiv '' {v : Fin 4 → ℤ | qform c.G v = n} := by
    ext x
    simp only [mem_vectorsOfNorm, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨c.coordEquiv.symm x, ?_, LinearEquiv.apply_symm_apply _ _⟩
      have h := c.norm_coordEquiv (c.coordEquiv.symm x)
      rw [LinearEquiv.apply_symm_apply, hx] at h
      exact_mod_cast h.symm
    · rintro ⟨v, hv, rfl⟩
      rw [c.norm_coordEquiv, hv]
  rw [representationNumber_def, hset, Set.ncard_image_of_injective _ c.coordEquiv.injective]
  rfl

/-- **Each shell is finite.** -/
theorem finite_qform (m : ℤ) : {v : Fin 4 → ℤ | qform c.G v = m}.Finite := by
  set B : ℤ := |m| * (|c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3|) with hB
  refine (Set.Finite.pi (t := fun _ : Fin 4 ↦ Set.Icc (-B) B)
    fun _ ↦ Set.finite_Icc _ _).subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro i
  have h := c.coord_sq_le (c.coordEquiv v : Fin 4 → ℚ) i
  rw [← norm_apply, c.norm_coordEquiv, hv, coe_coordEquiv] at h
  have h' : 389 * v i ^ 2 ≤ m * c.A i i := by
    simp only at h
    exact_mod_cast h
  have hAi : |c.A i i| ≤ |c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3| := by
    have := abs_nonneg (c.A 0 0); have := abs_nonneg (c.A 1 1)
    have := abs_nonneg (c.A 2 2); have := abs_nonneg (c.A 3 3)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hsq : v i ^ 2 ≤ B := by
    have e1 : m * c.A i i ≤ |m| * |c.A i i| := by
      rw [← abs_mul]
      exact le_abs_self _
    have e2 : |m| * |c.A i i| ≤ B := mul_le_mul_of_nonneg_left hAi (abs_nonneg m)
    nlinarith [sq_nonneg (v i)]
  have habs : |v i| ≤ B := by
    have h1 : |v i| ≤ v i ^ 2 := by
      rcases eq_or_ne (v i) 0 with h0 | h0
      · simp [h0]
      · have : 1 ≤ |v i| := Int.one_le_abs h0
        rw [← sq_abs]
        nlinarith
    exact h1.trans hsq
  exact abs_le.mp habs

/-- `qform` in the coordinates of S52's `qf`. -/
theorem qform_vec (G : Matrix (Fin 4) (Fin 4) ℤ) (a b c d : ℤ) :
    qform G ![a, b, c, d] = qf G a b c d := by
  simp [qform_eq, Fin.sum_univ_four, qf]
  ring

/-- **A shell is a count over a box**, when the box is large enough (`n Aᵢᵢ < 389 (bᵢ + 1)²`). -/
theorem rep_eq_shellCount (n : ℤ) (b0 b1 b2 b3 : ℕ)
    (h0 : n * c.A 0 0 < 389 * ((b0 : ℤ) + 1) ^ 2) (h1 : n * c.A 1 1 < 389 * ((b1 : ℤ) + 1) ^ 2)
    (h2 : n * c.A 2 2 < 389 * ((b2 : ℤ) + 1) ^ 2) (h3 : n * c.A 3 3 < 389 * ((b3 : ℤ) + 1) ^ 2) :
    rep c.G n = shellCount c.G b0 b1 b2 b3 n := by
  classical
  set F : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-(b0 : ℤ)) b0 ×ˢ Finset.Icc (-(b1 : ℤ)) b1 ×ˢ Finset.Icc (-(b2 : ℤ)) b2 ×ˢ
      Finset.Icc (-(b3 : ℤ)) b3).filter fun t ↦ qf c.G t.1 t.2.1 t.2.2.1 t.2.2.2 = n with hF
  set e : ℤ × ℤ × ℤ × ℤ → (Fin 4 → ℤ) := fun t ↦ ![t.1, t.2.1, t.2.2.1, t.2.2.2] with he
  have hinj : Function.Injective e := by
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [he] at h0 h1 h2 h3
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
  have hbound : ∀ x : Fin 4 → ℤ, qform c.G x = n → ∀ i (b : ℕ),
      n * c.A i i < 389 * ((b : ℤ) + 1) ^ 2 → -(b : ℤ) ≤ x i ∧ x i ≤ b := by
    intro x hx i b hb
    have h := c.coord_sq_le (c.coordEquiv x : Fin 4 → ℚ) i
    rw [← norm_apply, c.norm_coordEquiv, hx, coe_coordEquiv] at h
    simp only at h
    have h' : 389 * x i ^ 2 ≤ n * c.A i i := by exact_mod_cast h
    have hlt : x i ^ 2 < ((b : ℤ) + 1) ^ 2 := by nlinarith
    have habs := abs_lt_of_sq_lt_sq hlt (by positivity)
    rw [abs_lt] at habs
    constructor <;> omega
  have hset : {x : Fin 4 → ℤ | qform c.G x = n} = e '' (F : Set (ℤ × ℤ × ℤ × ℤ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hx
      have hex : e (x 0, x 1, x 2, x 3) = x := by
        ext i
        fin_cases i <;> rfl
      refine ⟨(x 0, x 1, x 2, x 3), ?_, hex⟩
      rw [hF, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨hbound x hx 0 b0 h0, hbound x hx 1 b1 h1, hbound x hx 2 b2 h2,
          hbound x hx 3 b3 h3⟩
      · rw [← qform_vec, ← hx]
        exact congrArg _ hex
    · rintro ⟨t, ht, rfl⟩
      rw [hF, Finset.mem_filter] at ht
      rw [he, qform_vec]
      exact ht.2
  rw [rep, hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hF,
    Finset.card_filter, Finset.sum_product, shellCount, sumZ_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [sumZ_eq]

/-! ### Inversion and the cusp `0` -/

/-- The theta series of the dual lattice. -/
noncomputable def dualTheta : ℍ → ℂ :=
  ZLattice.thetaSeries (ZLattice.dual (c.lattice.realModel c.isPosDef_lattice))

theorem tendsto_thetaForm : Tendsto c.thetaForm atImInfty (𝓝 1) := by
  rw [coe_thetaForm]
  exact ZLattice.tendsto_thetaSeries_atImInfty _

theorem tendsto_dualTheta : Tendsto c.dualTheta atImInfty (𝓝 1) :=
  ZLattice.tendsto_thetaSeries_atImInfty _

/-- **Inversion**: `θ_L(−1/τ) = −(1/389)·τ²·θ_{L^∨}(τ)`. -/
theorem thetaForm_S_smul (τ : ℍ) :
    c.thetaForm (ModularGroup.S • τ) = -(389 : ℂ)⁻¹ * (τ : ℂ) ^ 2 * c.dualTheta τ := by
  borelize (c.lattice.RealModelSpace c.isPosDef_lattice)
  have hcov : ZLattice.covolume (c.lattice.realModel c.isPosDef_lattice) = 389 := by
    rw [(c.lattice.isIntegral_realModel c.isPosDef_lattice).covolume_eq_sqrt_card_discriminantGroup,
      natCard_discriminantGroup_realModel, c.lattice.natCard_discriminantGroup, discriminant_def,
      determinant_lattice]
    rw [show ((Int.natAbs 151321 : ℕ) : ℝ) = 389 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h := ZLattice.thetaSeries_S_smul (c.lattice.realModel c.isPosDef_lattice) (k := 2)
    (by simp [finrank_carrier]) τ
  rw [congrFun c.coe_thetaForm _, h, hcov, dualTheta]
  have hI : ((-Complex.I) ^ 2 : ℂ) = -1 := by simp
  rw [hI]
  push_cast
  ring

end Gram389

/-- A bottom row `(c, d)` with `389 ∤ c` is proportional to `(1, j)` modulo 389. -/
theorem exists_row389 (γ : SL(2, ℤ)) (h : ¬ (389 : ℤ) ∣ γ 1 0) :
    ∃ j : ℤ, γ * (rowMat j)⁻¹ ∈ Gamma0 389 := by
  have : Fact (Nat.Prime 389) := ⟨by norm_num⟩
  have hu : ((γ 1 0 : ℤ) : ZMod 389) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  refine ⟨((((γ 1 1 : ℤ) : ZMod 389) / ((γ 1 0 : ℤ) : ZMod 389)).val : ℤ), ?_⟩
  rw [Gamma0_mem]
  have h10 : ∀ j : ℤ, (γ * (rowMat j)⁻¹) 1 0 = γ 1 0 * j - γ 1 1 := by
    intro j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    simp [rowMat]
    ring
  rw [h10]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hu, sub_self]

/-! ### Cuspidal combinations -/

section Comb

variable {n : ℕ} (L : Fin n → Gram389) (w : Fin n → ℤ)

/-- The combination `½ Σ wₖ θₖ`. -/
noncomputable def comb : ModularForm ((Gamma0 389).map (mapGL ℝ)) 2 :=
  (1 / 2 : ℂ) • ∑ k, (w k : ℂ) • (L k).thetaForm

theorem comb_apply (τ : ℍ) : comb L w τ = (1 / 2 : ℂ) * ∑ k, (w k : ℂ) * (L k).thetaForm τ := by
  simp [comb]

/-- The coefficients of the combination. -/
theorem qExpansion_comb_coeff (m : ℕ) :
    (qExpansion 1 (comb L w)).coeff m =
      (1 / 2 : ℂ) * ∑ k, (w k : ℂ) * ((L k).lattice.representationNumber (2 * m) : ℂ) := by
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map 389
  have e := congrArg (PowerSeries.coeff m)
    (TauCeti.ModularForm.qExpansionLinearMap_apply one_pos h1 (comb L w))
  rw [← e, comb, map_smul, map_sum, PowerSeries.coeff_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, PowerSeries.coeff_smul, TauCeti.ModularForm.qExpansionLinearMap_apply,
    Gram389.qExpansion_thetaForm_coeff, smul_eq_mul]

variable {L w}

theorem isZeroAtImInfty_comb (hw : ∑ k, w k = 0) : IsZeroAtImInfty (comb L w) := by
  have h := (tendsto_finsetSum Finset.univ fun k _ ↦
    ((L k).tendsto_thetaForm.const_mul (w k : ℂ))).const_mul (1 / 2 : ℂ)
  have h0 : (1 / 2 : ℂ) * ∑ k, (w k : ℂ) * 1 = 0 := by
    simp only [mul_one]
    exact_mod_cast (by rw [hw]; simp : (1 / 2 : ℂ) * ((∑ k, w k : ℤ) : ℂ) = 0)
  rw [h0] at h
  refine h.congr fun τ ↦ ?_
  rw [comb_apply]

theorem isZeroAtImInfty_comb_slash_S (hw : ∑ k, w k = 0) :
    IsZeroAtImInfty ((comb L w : ℍ → ℂ) ∣[(2 : ℤ)] ModularGroup.S) := by
  have h := (tendsto_finsetSum Finset.univ fun k _ ↦
    ((L k).tendsto_dualTheta.const_mul (w k : ℂ))).const_mul (-(389 : ℂ)⁻¹ / 2)
  have h0 : (-(389 : ℂ)⁻¹ / 2) * ∑ k, (w k : ℂ) * 1 = 0 := by
    simp only [mul_one]
    rw [show (∑ k, (w k : ℂ)) = ((∑ k, w k : ℤ) : ℂ) by push_cast; rfl, hw]
    simp
  rw [h0] at h
  refine h.congr fun τ ↦ ?_
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, comb_apply]
  simp only [Gram389.thetaForm_S_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [zpow_neg, zpow_ofNat, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp

theorem isZeroAtImInfty_comb_slash (hw : ∑ k, w k = 0) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((comb L w : ℍ → ℂ) ∣[(2 : ℤ)] γ) := by
  have hinv : ∀ δ ∈ Gamma0 389, (comb L w : ℍ → ℂ) ∣[(2 : ℤ)] δ = comb L w := by
    intro δ hδ
    rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    exact (comb L w).slash_action_eq' _ (Subgroup.mem_map_of_mem _ hδ)
  by_cases h389 : (389 : ℤ) ∣ γ 1 0
  · have hγ : γ ∈ Gamma0 389 := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h389
    rw [hinv γ hγ]
    exact isZeroAtImInfty_comb hw
  · obtain ⟨j, hj⟩ := exists_row389 γ h389
    have hγ : γ = (γ * (rowMat j)⁻¹) * ModularGroup.S * transMat j := by
      rw [mul_assoc, ← rowMat_eq, inv_mul_cancel_right]
    rw [hγ, SlashAction.slash_mul, SlashAction.slash_mul, hinv _ hj, ModularForm.SL_slash]
    refine IsZeroAtImInfty.slash 2 ?_ (isZeroAtImInfty_comb_slash_S hw)
    change (Int.castRingHom ℝ) ((transMat j) 1 0) = 0
    simp [transMat]

variable (L w) in
/-- **A combination of theta series with weights summing to 0 is a cusp form.** -/
noncomputable def combCusp (hw : ∑ k, w k = 0) : CuspForm ((Gamma0 389).map (mapGL ℝ)) 2 where
  toSlashInvariantForm := (comb L w).toSlashInvariantForm
  holo' := (comb L w).holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ isZeroAtImInfty_comb_slash hw γ

theorem coe_combCusp (hw : ∑ k, w k = 0) : ⇑(combCusp L w hw) = ⇑(comb L w) := rfl

/-- **The coefficients of the cusp form**: `½ Σ wₖ r_k(2m)`. -/
theorem qExpansion_combCusp_coeff (hw : ∑ k, w k = 0) (m : ℕ) :
    (qExpansion 1 (combCusp L w hw)).coeff m =
      (1 / 2 : ℂ) * ∑ k, (w k : ℂ) * (rep (L k).G (2 * m) : ℂ) := by
  rw [coe_combCusp, qExpansion_comb_coeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (2 * (m : ℚ)) = ((2 * m : ℤ) : ℚ) by push_cast; rfl,
    Gram389.representationNumber_eq_rep]

end Comb

end TauTrack.BSDLadder.Newform389
