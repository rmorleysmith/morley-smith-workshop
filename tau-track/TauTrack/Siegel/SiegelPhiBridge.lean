import TauTrack.Siegel.SiegelPhi
import TauTrack.Siegel.SiegelPhiNForm
import TauTrack.Siegel.SiegelPhiTower
import TauTrack.Siegel.DegreeOne

/-!
# Bridging the Two `SiegelPhi` Stacks (`Fin 2` vs `n ⊕ Fin 1` and `tower m ≃ Fin m`)

Connects the degree-2 Fourier–Jacobi Siegel `Φ` operator (`SiegelModularForm.siegelPhi` in
`Siegel/SiegelPhi.lean`) with the all-genera limit/Fourier `Φ` operator (`SiegelModularForm.phi` in
`Siegel/SiegelPhiNForm.lean`) and the `tower m` inverse system (`Siegel/SiegelPhiTower.lean`):

* `fin2EquivSum : Fin 2 ≃ Fin 1 ⊕ Fin 1`: explicit index equivalence between degree-2 forms on
  `Fin 2` and on `Fin 1 ⊕ Fin 1`.
* `towerEquivFin (m : ℕ) : tower m ≃ Fin m`: canonical equivalence identifying the inductive tower
  index type `tower m` with `Fin m` for every degree `m`.
* `reindexPoint`, `reindexSp`, `SiegelModularForm.reindex`, `SiegelModularForm.coeff_reindex`:
  functorial transport of Siegel upper half-space points, symplectic groups, Siegel modular forms,
  and their Fourier coefficients along any index equivalence `e : m ≃ n`.
* `siegelPhi_eq_phi`: **exact agreement at degree 2 (`n = Fin 1`)**: for every
  `F : SiegelModularForm (Fin 2) k` and `z : ℍ`,
  `(F.reindex fin2EquivSum.symm).phi (DegreeOne.toSiegel z) = F.siegelPhi z`
  (and symmetrically for `G : SiegelModularForm (Fin 1 ⊕ Fin 1) k`).
-/

open Matrix Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.Siegel

/-! ## Index Equivalences (`Fin 2 ≃ Fin 1 ⊕ Fin 1`, `tower m ≃ Fin m`) -/

/-- Canonical index equivalence `Fin 2 ≃ Fin 1 ⊕ Fin 1`. -/
def fin2EquivSum : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun := ![Sum.inl 0, Sum.inr 0]
  invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

@[simp] theorem fin2EquivSum_zero : fin2EquivSum 0 = Sum.inl 0 := rfl
@[simp] theorem fin2EquivSum_one : fin2EquivSum 1 = Sum.inr 0 := rfl
@[simp] theorem fin2EquivSum_symm_inl (i : Fin 1) : fin2EquivSum.symm (Sum.inl i) = 0 := rfl
@[simp] theorem fin2EquivSum_symm_inr (i : Fin 1) : fin2EquivSum.symm (Sum.inr i) = 1 := rfl

/-- Canonical equivalence identifying the inductive degree type `tower m` with `Fin m`. -/
def towerEquivFin : (m : ℕ) → tower m ≃ Fin m
  | 0 => Equiv.refl (Fin 0)
  | m + 1 => (Equiv.sumCongr (towerEquivFin m) (Equiv.refl (Fin 1))).trans finSumFinEquiv

/-! ## Reindexing Siegel Upper Half-Spaces, `Sp(2n)`, and Siegel Modular Forms -/

section ReindexBasic

variable {m n : Type*}

private theorem reindex_mul_eq {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (e : α ≃ β) (A B : Matrix α α R) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)).symm

private theorem reindex_add_eq {α β R : Type*} [Add R]
    (e : α ≃ β) (A B : Matrix α α R) :
    (A + B).reindex e e = A.reindex e e + B.reindex e e := by
  ext i j; rfl

private theorem reindex_transpose_eq {α β R : Type*} (e : α ≃ β) (A : Matrix α α R) :
    Aᵀ.reindex e e = (A.reindex e e)ᵀ := by
  ext i j; rfl

theorem isSymm_reindex (e : m ≃ n) {A : Matrix m m ℂ} (hA : A.IsSymm) :
    (A.reindex e e).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact hA.apply (e.symm i) (e.symm j)

theorem posDef_reindex (e : m ≃ n) {Y : Matrix m m ℝ} (hY : Y.PosDef) :
    (Y.reindex e e).PosDef := by
  rw [Matrix.reindex_apply]
  exact hY.submatrix e.symm.injective

theorem posSemidef_reindex (e : m ≃ n) {Y : Matrix m m ℝ} (hY : Y.PosSemidef) :
    (Y.reindex e e).PosSemidef := by
  rw [Matrix.reindex_apply]
  exact hY.submatrix e.symm

theorem isSiegel_reindex (e : m ≃ n) {Z : Matrix m m ℂ} (hZ : IsSiegel Z) :
    IsSiegel (Z.reindex e e) := by
  refine ⟨isSymm_reindex e hZ.1, ?_⟩
  have hmap : (Z.reindex e e).map Complex.im = (Z.map Complex.im).reindex e e := by
    ext i j; rfl
  rw [hmap]
  exact posDef_reindex e hZ.2

private theorem reindex_toBlocks₁₁ (e : m ≃ n) {R : Type*} (M : Matrix (m ⊕ m) (m ⊕ m) R) :
    (M.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)).toBlocks₁₁ = M.toBlocks₁₁.reindex e e := by
  ext i j; rfl

private theorem reindex_toBlocks₁₂ (e : m ≃ n) {R : Type*} (M : Matrix (m ⊕ m) (m ⊕ m) R) :
    (M.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)).toBlocks₁₂ = M.toBlocks₁₂.reindex e e := by
  ext i j; rfl

private theorem reindex_toBlocks₂₁ (e : m ≃ n) {R : Type*} (M : Matrix (m ⊕ m) (m ⊕ m) R) :
    (M.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)).toBlocks₂₁ = M.toBlocks₂₁.reindex e e := by
  ext i j; rfl

private theorem reindex_toBlocks₂₂ (e : m ≃ n) {R : Type*} (M : Matrix (m ⊕ m) (m ⊕ m) R) :
    (M.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)).toBlocks₂₂ = M.toBlocks₂₂.reindex e e := by
  ext i j; rfl

private theorem cx_reindex (e : m ≃ n) (A : Matrix m m ℝ) :
    cx (A.reindex e e) = (cx A).reindex e e := by
  ext i j; rfl

private theorem reindex_J [DecidableEq m] [DecidableEq n] (e : m ≃ n) (R : Type*) [CommRing R] :
    (Matrix.J m R).reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) = Matrix.J n R := by
  ext (i | i) (j | j) <;>
    simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

theorem fpair_reindex [Fintype m] [Fintype n] (e : m ≃ n) (M : Matrix m m ℤ) (Z : Matrix m m ℂ) :
    fpair (M.reindex e e) (Z.reindex e e) = fpair M Z := by
  simp only [fpair, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp e.symm (fun i ↦ ∑ j : n, (M i (e.symm j) : ℂ) * Z i (e.symm j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Equiv.sum_comp e.symm (fun j ↦ (M i j : ℂ) * Z i j)

private theorem num_reindex [Fintype m] [Fintype n] (e : m ≃ n)
    (M : Matrix (m ⊕ m) (m ⊕ m) ℝ) (Z : Matrix m m ℂ) :
    num (M.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)) (Z.reindex e e) =
      (num M Z).reindex e e := by
  simp only [num, reindex_toBlocks₁₁, reindex_toBlocks₁₂, cx_reindex, ← reindex_mul_eq,
    ← reindex_add_eq]

private theorem den_reindex [Fintype m] [Fintype n] (e : m ≃ n)
    (M : Matrix (m ⊕ m) (m ⊕ m) ℝ) (Z : Matrix m m ℂ) :
    den (M.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)) (Z.reindex e e) =
      (den M Z).reindex e e := by
  simp only [den, reindex_toBlocks₂₁, reindex_toBlocks₂₂, cx_reindex, ← reindex_mul_eq,
    ← reindex_add_eq]

end ReindexBasic

section Reindex

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Transport a point of `ℍ_m` to `ℍ_n` along `e : m ≃ n`. -/
def reindexPoint (e : m ≃ n) (Z : SiegelUpperHalfSpace m) : SiegelUpperHalfSpace n :=
  ⟨Z.1.reindex e e, isSiegel_reindex e Z.2⟩

@[simp]
theorem reindexPoint_val (e : m ≃ n) (Z : SiegelUpperHalfSpace m) :
    (reindexPoint e Z).1 = Z.1.reindex e e := rfl

@[simp]
theorem reindexPoint_symm_apply (e : m ≃ n) (Z : SiegelUpperHalfSpace m) :
    reindexPoint e.symm (reindexPoint e Z) = Z := by
  apply Subtype.ext
  ext i j
  simp [reindexPoint]

@[simp]
theorem reindexPoint_apply_symm (e : m ≃ n) (Z : SiegelUpperHalfSpace n) :
    reindexPoint e (reindexPoint e.symm Z) = Z := by
  apply Subtype.ext
  ext i j
  simp [reindexPoint]

/-- Group isomorphism `Sp(2m, R) ≃* Sp(2n, R)` induced by `e : m ≃ n`. -/
def reindexSp (e : m ≃ n) (R : Type*) [CommRing R] :
    symplecticGroup m R ≃* symplecticGroup n R where
  toFun M :=
    ⟨M.1.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e), by
      have hM := SymplecticGroup.mem_iff.mp M.2
      rw [SymplecticGroup.mem_iff]
      have h1 := congrArg (Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)) hM
      rw [reindex_mul_eq, reindex_mul_eq, reindex_transpose_eq, reindex_J] at h1
      exact h1⟩
  invFun M :=
    ⟨M.1.reindex (Equiv.sumCongr e.symm e.symm) (Equiv.sumCongr e.symm e.symm), by
      have hM := SymplecticGroup.mem_iff.mp M.2
      rw [SymplecticGroup.mem_iff]
      have h1 := congrArg
        (Matrix.reindex (Equiv.sumCongr e.symm e.symm) (Equiv.sumCongr e.symm e.symm)) hM
      rw [reindex_mul_eq, reindex_mul_eq, reindex_transpose_eq, reindex_J] at h1
      exact h1⟩
  left_inv M := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> simp
  right_inv M := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> simp
  map_mul' M N := by
    apply Subtype.ext
    exact reindex_mul_eq (Equiv.sumCongr e e) M.1 N.1

theorem j_reindex (e : m ≃ n) (M : Matrix (m ⊕ m) (m ⊕ m) ℝ) (Z : Matrix m m ℂ) :
    j (M.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)) (Z.reindex e e) = j M Z := by
  rw [j, den_reindex, Matrix.det_reindex_self, j]

theorem act_reindex (e : m ≃ n) (M : Matrix (m ⊕ m) (m ⊕ m) ℝ) (Z : Matrix m m ℂ) :
    act (M.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e)) (Z.reindex e e) =
      (act M Z).reindex e e := by
  rw [act, act, num_reindex, den_reindex, Matrix.inv_reindex, ← reindex_mul_eq]

theorem ofInt_reindexSp (e : m ≃ n) (γ : symplecticGroup m ℤ) :
    ofInt (reindexSp e ℤ γ) = reindexSp e ℝ (ofInt γ) := by
  apply Subtype.ext
  ext (i | i) (j | j) <;> rfl

theorem reindexPoint_smul (e : m ≃ n) (M : symplecticGroup m ℝ) (Z : SiegelUpperHalfSpace m) :
    reindexPoint e (M • Z) = reindexSp e ℝ M • reindexPoint e Z := by
  apply Subtype.ext
  exact (act_reindex e M.1 Z.1).symm

/-- Reindexing a Siegel modular form along an index equivalence `e : m ≃ n`. -/
noncomputable def SiegelModularForm.reindex (e : m ≃ n) {k : ℤ}
    (F : SiegelModularForm n k) : SiegelModularForm m k where
  toFun Z := F (reindexPoint e Z)
  holo := by
    let L : (m → m → ℂ) →ₗ[ℂ] (n → n → ℂ) :=
      { toFun := fun X i j ↦ X (e.symm i) (e.symm j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hL : Differentiable ℂ (L : (m → m → ℂ) → (n → n → ℂ)) :=
      L.toContinuousLinearMap.differentiable
    have hsym (X : m → m → ℂ) :
        symPart (Matrix.of (L X)) = (symPart (Matrix.of X)).reindex e e := by
      ext i j
      simp only [symPart, L, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, LinearMap.coe_mk,
        AddHom.coe_mk, smul_eq_mul]
    have hmaps : Set.MapsTo L (domain m) (domain n) := by
      intro X hX
      change IsSiegel (symPart (Matrix.of (L X)))
      rw [hsym]
      exact isSiegel_reindex e hX
    refine (F.holo.comp hL.differentiableOn hmaps).congr fun X hX ↦ ?_
    simp only [Function.comp_apply]
    rw [extend_apply (hmaps hX), extend_apply hX]
    exact congrArg F (Subtype.ext (hsym X))
  slash_eq γ := by
    funext Z
    rw [slash_apply]
    have hslash := congrFun (F.slash_eq (reindexSp e ℤ γ)) (reindexPoint e Z)
    rw [slash_apply, ofInt_reindexSp] at hslash
    have hj : j (ofInt γ).1 Z.1 = j (reindexSp e ℝ (ofInt γ)).1 (reindexPoint e Z).1 :=
      (j_reindex e (ofInt γ).1 Z.1).symm
    rw [hj, reindexPoint_smul]
    exact hslash
  bdd := by
    obtain ⟨c, B, hB⟩ := F.bdd
    refine ⟨c, B, fun Z hZ ↦ hB (reindexPoint e Z) ?_⟩
    have hsub : (reindexPoint e Z).1.map Complex.im - c • (1 : Matrix n n ℝ) =
        (Z.1.map Complex.im - c • (1 : Matrix m m ℝ)).reindex e e := by
      ext i j
      simp [reindexPoint, Matrix.one_apply]
    rw [hsub]
    exact posSemidef_reindex e hZ

@[simp]
theorem SiegelModularForm.reindex_apply (e : m ≃ n) {k : ℤ}
    (F : SiegelModularForm n k) (Z : SiegelUpperHalfSpace m) :
    F.reindex e Z = F (reindexPoint e Z) := rfl

/-- **Fourier coefficients commute with index reindexing**:
`(F.reindex e).coeff M = F.coeff (M.reindex e e)`. -/
theorem SiegelModularForm.coeff_reindex (e : m ≃ n) {k : ℤ}
    (F : SiegelModularForm n k) (M : Matrix m m ℤ) :
    (F.reindex e).coeff M = F.coeff (M.reindex e e) := by
  let Z₀ : Matrix m m ℂ := (Complex.I : ℂ) • (1 : Matrix m m ℂ)
  have hZ₀ : IsSiegel Z₀ := isSiegel_basePoint
  let b : Matrix m m ℤ → ℂ := fun N ↦ F.coeff (N.reindex e e)
  have hb : ∀ N, ¬ N.IsSymm → b N = 0 := fun N hN ↦ by
    apply F.coeff_eq_zero_of_not_isSymm
    intro hsym
    apply hN
    ext i j
    have h := congrFun (congrFun hsym (e i)) (e j)
    simpa [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using h
  let reMat : Matrix m m ℤ ≃ Matrix n n ℤ :=
    { toFun := Matrix.reindex e e
      invFun := Matrix.reindex e.symm e.symm
      left_inv := fun A ↦ by ext i j; simp
      right_inv := fun A ↦ by ext i j; simp }
  have hs : Summable fun N ↦ ‖b N * cexp (π * Complex.I * fpair N Z₀)‖ := by
    have hsum := F.summable_norm_fourier (isSiegel_reindex e hZ₀)
    have hcomp : Summable ((fun K ↦ ‖F.coeff K * cexp (π * Complex.I * fpair K (Z₀.reindex e e))‖) ∘
        reMat) := reMat.summable_iff.mpr hsum
    refine hcomp.congr fun N ↦ ?_
    simp only [Function.comp_apply, reMat, Equiv.coe_fn_mk, b, fpair_reindex]
  have hhas : ∀ x : m × m → ℝ,
      HasSum (fun N ↦ b N * cexp (π * Complex.I * fpair N (Z₀ + cx (symOf x))))
        (slice (F.reindex e) Z₀ x) := by
    intro x
    have hZx : IsSiegel (Z₀ + cx (symOf x)) := isSiegel_add_cx hZ₀ (symOf_isSymm x)
    have hF := F.hasSum_fourier ⟨(Z₀ + cx (symOf x)).reindex e e, isSiegel_reindex e hZx⟩
    have hre : HasSum
        ((fun K ↦ F.coeff K * cexp (π * Complex.I * fpair K ((Z₀ + cx (symOf x)).reindex e e))) ∘
          reMat)
        (F ⟨(Z₀ + cx (symOf x)).reindex e e, isSiegel_reindex e hZx⟩) :=
      reMat.hasSum_iff.mpr hF
    have hslice : slice (F.reindex e) Z₀ x =
        F ⟨(Z₀ + cx (symOf x)).reindex e e, isSiegel_reindex e hZx⟩ := by
      rw [slice_eq (F.reindex e) hZ₀ x]
      rfl
    rw [hslice]
    refine hre.congr_fun fun N ↦ ?_
    simp only [Function.comp_apply, reMat, Equiv.coe_fn_mk, b, fpair_reindex]
  exact (F.reindex e).coeff_eq_of_hasSum hb hZ₀ hs hhas M

end Reindex

/-! ## Exact Agreement Between `SiegelModularForm.siegelPhi` and `SiegelModularForm.phi` -/

private theorem padZero_m1_reindex (a : ℤ) :
    (padZero (DegreeOne.m1 a)).reindex fin2EquivSum.symm fin2EquivSum.symm =
      !![a, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padZero, DegreeOne.m1, fin2EquivSum]

private theorem hasSum_phi_of_coeff_eq {k : ℤ} (F : SiegelModularForm (Fin 2) k)
    (G : SiegelModularForm (Fin 1 ⊕ Fin 1) k)
    (hcoeff_eq : ∀ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ,
      G.coeff M = F.coeff (M.reindex fin2EquivSum.symm fin2EquivSum.symm))
    (z : ℍ) :
    G.phi (DegreeOne.toSiegel z) = F.siegelPhi z := by
  have h1 : HasSum (fun n : ℕ ↦ F.coeff (fjMatrix 0 n 0) * cexp (2 * π * Complex.I * (n * (z : ℂ))))
      (F.siegelPhi z) := F.hasSum_siegelPhi z
  let ι : ℕ → Matrix (Fin 1) (Fin 1) ℤ := fun n ↦ DegreeOne.m1 (2 * (n : ℤ))
  have hι : Function.Injective ι := fun a b hab ↦ by
    have h := DegreeOne.m1_injective hab
    omega
  have hterm : ∀ n : ℕ,
      G.coeff (padZero (ι n)) * cexp (π * Complex.I * fpair (ι n) (DegreeOne.toSiegel z).1) =
        F.coeff (fjMatrix 0 n 0) * cexp (2 * π * Complex.I * (n * (z : ℂ))) := by
    intro n
    have hcoeff : G.coeff (padZero (ι n)) = F.coeff (fjMatrix 0 n 0) := by
      rw [hcoeff_eq]
      dsimp only [ι]
      rw [padZero_m1_reindex]
      have hmat : !![2 * (n : ℤ), 0; 0, 0] = fjMatrix 0 n 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [fjMatrix]
      rw [hmat]
    have hfp : π * Complex.I * fpair (ι n) (DegreeOne.toSiegel z).1 =
        2 * π * Complex.I * (n * (z : ℂ)) := by
      simp only [fpair, ι, DegreeOne.toSiegel_val, DegreeOne.m1_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      ring
    rw [hcoeff, hfp]
  let g : Matrix (Fin 1) (Fin 1) ℤ → ℂ := fun M ↦
    G.coeff (padZero M) * cexp (π * Complex.I * fpair M (DegreeOne.toSiegel z).1)
  have hzero : ∀ M : Matrix (Fin 1) (Fin 1) ℤ, M ∉ Set.range ι → g M = 0 := by
    intro M hM
    dsimp only [g]
    by_cases hc : G.coeff (padZero M) = 0
    · rw [hc, zero_mul]
    · exfalso
      apply hM
      have hM_eq : M = DegreeOne.m1 (M 0 0) := DegreeOne.eq_m1 M
      have hev : Even ((padZero M) (Sum.inl 0) (Sum.inl 0)) :=
        G.even_of_coeff_ne_zero hc (Sum.inl 0)
      have hev0 : Even (M 0 0) := by simpa [padZero] using hev
      have hnn : (0 : ℝ) ≤ ((padZero M) (Sum.inl 0) (Sum.inl 0) : ℝ) := by
        simpa using (G.posSemidef_of_coeff_ne_zero hc).diag_nonneg (i := Sum.inl 0)
      have hnn0 : 0 ≤ M 0 0 := by
        have hnn' : (0 : ℝ) ≤ (M 0 0 : ℝ) := by simpa [padZero] using hnn
        exact_mod_cast hnn'
      obtain ⟨r, hr⟩ := hev0
      have hr0 : 0 ≤ r := by omega
      refine ⟨r.toNat, ?_⟩
      dsimp only [ι]
      rw [Int.toNat_of_nonneg hr0, show 2 * r = M 0 0 by omega, ← hM_eq]
  have hcomp : HasSum (g ∘ ι) (F.siegelPhi z) := by
    have heq : (fun n : ℕ ↦ F.coeff (fjMatrix 0 n 0) * cexp (2 * π * Complex.I * (n * (z : ℂ)))) = g ∘ ι :=
      funext fun n ↦ (hterm n).symm
    rwa [heq] at h1
  have h2 : HasSum g (F.siegelPhi z) := (Function.Injective.hasSum_iff hι hzero).mp hcomp
  rw [SiegelModularForm.phi_apply]
  exact h2.tsum_eq

/-- **Exact agreement between `SiegelModularForm.phi` (`SiegelPhiNForm`) and
`SiegelModularForm.siegelPhi` (`SiegelPhi`) at degree 2 (`n = Fin 1`)**:
for every `F : SiegelModularForm (Fin 2) k` and `z : ℍ`,
`(F.reindex fin2EquivSum.symm).phi (DegreeOne.toSiegel z) = F.siegelPhi z`. -/
theorem siegelPhi_eq_phi {k : ℤ} (F : SiegelModularForm (Fin 2) k) (z : ℍ) :
    (F.reindex fin2EquivSum.symm).phi (DegreeOne.toSiegel z) = F.siegelPhi z :=
  hasSum_phi_of_coeff_eq F (F.reindex fin2EquivSum.symm)
    (fun M ↦ F.coeff_reindex fin2EquivSum.symm M) z

/-- Symmetric form: for any `G : SiegelModularForm (Fin 1 ⊕ Fin 1) k` and `z : ℍ`,
`G.phi (DegreeOne.toSiegel z) = (G.reindex fin2EquivSum).siegelPhi z`. -/
theorem phi_eq_siegelPhi {k : ℤ} (G : SiegelModularForm (Fin 1 ⊕ Fin 1) k) (z : ℍ) :
    G.phi (DegreeOne.toSiegel z) = (G.reindex fin2EquivSum).siegelPhi z := by
  have h := siegelPhi_eq_phi (G.reindex fin2EquivSum) z
  have hG : (G.reindex fin2EquivSum).reindex fin2EquivSum.symm = G := by
    ext Z
    simp [SiegelModularForm.reindex_apply]
  rwa [hG] at h

end TauTrack.Siegel
