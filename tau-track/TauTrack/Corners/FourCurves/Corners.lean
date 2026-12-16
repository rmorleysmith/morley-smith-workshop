import TauTrack.Corners.FourCurves.PrincipalCM
import TauTrack.Zeta12.GaloisRho
import TauTrack.S48.GlueIndex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The four curves at the two corners of the modular triangle

`PrincipalCM.lean` at `(b, c) = (0, 1)` (`τ = i`, the square corner, `D = −4`) and `(1, 1)`
(`τ = ρ = e^{2πi/3}`, the hexagonal corner, `D = −3`).

## The period lattice
* `periodLattice τ = ℤ + ℤτ ⊂ ℂ`; `trIsometry`: **`T(E_τ × E_τ) ≅ ℤ + ℤτ` by the period
  `y ↦ y₁₄ − y₁₂τ`, with `y² = 2|period|²`** (`inter_trIsometry`), for every principal CM point.

## The square corner `i`
* `nsPrin_i`, `classGraphTau_i`, `algPrin_i`: the general objects are S42's Hodge classes of
  `hodgeI`, S43's `classGraphI` and S43's `algEiEi`; `integralHodgeConjectureFor_EiEi'` re-derives
  S43's `integralHodgeConjectureFor_EiEi`.
* `gram_fourCurves_i`, `det_gram_fourCurves_i`: S51's Gram matrix and determinant `−4`.
* `gram_tr_i`: **`T = ⟨2⟩² = [[2,0],[0,2]]`**, basis `e₁₄ − e₂₃`, `e₁₂ − e₃₄`; `trPrin_i_eq`,
  `nsPrin_i_eq`: these are S48's `trLattice 1` and `nsLattice 1`.
* `trGaussianEquiv`, `inter_trGaussianEquiv`, `toComplex_trGaussianEquiv`: **`T ≅ (ℤ[i], 2·N)`**,
  Mathlib's Gaussian integers, through the period.
* `discT_i_equiv`, `discNS_i_equiv`, `glue_i_equiv`, `index_glue_i`: **`T^∨/T ≅ NS^∨/NS ≅
  Λ²ℤ⁴/(NS ⊕ T) ≅ ℤ/2 × ℤ/2`**, of order 4 (S48's `index_one`).

## The hexagonal corner `ρ`
* `nsPrin_rho`, `classGraphTau_rho`: the general objects are Zeta12's `NSRho` and `classGraphRho`.
* `integralHodgeConjectureFor_ERhoERho`: **`E × 0`, `0 × E`, `Δ`, `Γ_ρ` span `NS(E_ρ × E_ρ)` over
  `ℤ`**: the integral Hodge conjecture for `E_ρ × E_ρ` with explicit cycles, the analogue of S43's.
* `classGraphRho_eq`: `Γ_ρ = −e₁₂ + e₁₃ − e₃₄ + e₂₄ − e₂₃`.
* `gram_fourCurves_rho`, `det_gram_fourCurves_rho`: **Gram `[[0,1,1,1],[1,0,1,1],[1,1,0,3],
  [1,1,3,0]]`, determinant `−3`** (`Δ·Γ_ρ = deg(1 − ρ) = 3`).
* `gram_tr_rho`: **`T = A₂ = [[2,1],[1,2]]`**, basis `e₁₄ − e₂₃ − e₃₄`, `e₁₂ − e₃₄`;
  `inter_trIsometry_rho`: **`T ≅ (ℤ[ρ], 2·N)`**.
* `discT_rho_equiv`, `discNS_rho_equiv`, `glue_rho_equiv`, `index_glue_rho`: **`ℤ/3`**, of order 3.

Classical: Shioda–Mitani (1974) (`T(E_i × E_i) = ⟨2⟩²`, `T(E_ρ × E_ρ) = A₂`); Nikulin (1979) for the
glue.
-/

namespace TauTrack.Corners.FourCurves

open TauTrack.S42 TauTrack.S43 TauTrack.S48 TauTrack.S51 TauTrack.Zeta12 TauCeti.Hodge
  TauCeti.Hodge.StandardWeightOne Sum Complex

/-! ### The period lattice -/

/-- `ℤ + ℤτ ⊂ ℂ`. -/
def periodLattice (τ : ℂ) : Submodule ℤ ℂ := Submodule.span ℤ {1, τ}

theorem mem_periodLattice {τ z : ℂ} : z ∈ periodLattice τ ↔ ∃ m n : ℤ, z = m + n * τ := by
  rw [periodLattice, Submodule.mem_span_pair]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp [zsmul_eq_mul]⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp [zsmul_eq_mul]⟩

/-- The period `y ↦ y₁₄ − y₁₂τ`, as a `ℤ`-linear map. -/
def periodL (τ : ℂ) : L6 →ₗ[ℤ] ℂ where
  toFun := periodPrin τ
  map_add' x y := by simp only [periodPrin, Pi.add_apply, Int.cast_add]; ring
  map_smul' m x := by simp only [periodPrin, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
    RingHom.id_apply, zsmul_eq_mul]; ring

variable {b c : ℤ} {τ : ℂ}

theorem periodPrin_mem (y : L6) : periodPrin τ y ∈ periodLattice τ :=
  mem_periodLattice.mpr ⟨y (inl 2), -y (inl 0), by simp [periodPrin]; ring⟩

/-- **`T(E_τ × E_τ) ≅ ℤ + ℤτ`** by the period. -/
noncomputable def trIsometry (hτ : τ.im ≠ 0) (b c : ℤ) : trPrin b c ≃ₗ[ℤ] periodLattice τ :=
  LinearEquiv.ofBijective
    (((periodL τ).domRestrict (trPrin b c)).codRestrict (periodLattice τ)
      (fun y ↦ periodPrin_mem y.1))
    ⟨fun y y' he ↦ Subtype.ext (periodPrin_injOn hτ y.2 y'.2 (congrArg Subtype.val he)),
     fun z ↦ by
      obtain ⟨m, n, hz⟩ := mem_periodLattice.mp z.2
      obtain ⟨y, hy, hp⟩ := periodPrin_surj (b := b) (c := c) (τ := τ) m n
      exact ⟨⟨y, hy⟩, Subtype.ext (hp.trans hz.symm)⟩⟩

theorem trIsometry_apply (hτ : τ.im ≠ 0) (y : trPrin b c) :
    (trIsometry hτ b c y : ℂ) = periodPrin τ y.1 := rfl

/-- **The isometry: `y² = 2|e(y)|²`.** -/
theorem inter_trIsometry (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) (y : trPrin b c) :
    (inter y.1 y.1 : ℝ) = 2 * Complex.normSq (trIsometry hτ b c y) := by
  rw [trIsometry_apply]
  exact inter_self_eq_two_normSq hτ h y.2

/-! ### The square corner `i` -/

theorem I_root : I ^ 2 + ((0 : ℤ) : ℂ) * I + ((1 : ℤ) : ℂ) = 0 := by simp

theorem I_im_ne_zero : I.im ≠ 0 := by simp

/-- `NS(E_i × E_i)`: the general description is S42's. -/
theorem nsPrin_i : nsPrin 0 1 = hodgeClasses hodgeI 1 := by
  ext x
  rw [mem_nsPrin, mem_hodgeClasses_omegaI]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-- The graph of `τ = i` is S43's `classGraphI`. -/
theorem classGraphTau_i : classGraphTau 0 1 = classGraphI := by
  rw [classGraphTau_eq, classGraphI_eq]
  simp

theorem algPrin_i : algPrin 0 1 = algEiEi := by
  rw [algPrin, classGraphTau_i, algEiEi]

/-- S43's theorem again, from the general one. -/
theorem integralHodgeConjectureFor_EiEi' : IntegralHodgeConjectureFor hodgeI 1 algEiEi := by
  rw [IntegralHodgeConjectureFor, ← algPrin_i, span_fourCurves, nsPrin_i]

theorem gram_fourCurves_i :
    gram ![classEx0, class0xE, classDiag, classGraphI] =
      !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 2; 1, 1, 2, 0] := by
  rw [← classGraphTau_i]
  exact gram_fourCurves_principal.trans (by norm_num)

theorem det_gram_fourCurves_i : (gram ![classEx0, class0xE, classDiag, classGraphI]).det = -4 := by
  rw [← classGraphTau_i]
  exact det_gram_fourCurves_principal.trans (by norm_num)

/-- **`T(E_i × E_i) = ⟨2⟩²`**: `e₁₄ − e₂₃` and `e₁₂ − e₃₄`. -/
theorem gram_tr_i : gram ![tr1 0, tr2 1] = !![2, 0; 0, 2] :=
  gram_trBasis.trans (by norm_num)

theorem tr1_i : tr1 0 = Sum.elim ![0, 0, 1] ![0, 0, -1] := by simp [tr1]
theorem tr2_i : tr2 1 = Sum.elim ![1, 0, 0] ![-1, 0, 0] := rfl

/-- `T` is S48's `trLattice 1`. -/
theorem trPrin_i_eq : (trPrin 0 1).toAddSubgroup = trLattice 1 := by
  ext y
  simp only [Submodule.mem_toAddSubgroup, mem_trPrin, mem_trLattice]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, h1, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h3, h4, by linarith, by linarith⟩

/-- `NS` is S48's `nsLattice 1`. -/
theorem nsPrin_i_eq : (nsPrin 0 1).toAddSubgroup = nsLattice 1 := by
  ext y
  simp only [Submodule.mem_toAddSubgroup, mem_nsPrin, mem_nsLattice]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- **`T(E_i × E_i) ≅ ℤ[i]`**: `y ↦ y₁₄ − y₁₂ i`. -/
def trGaussianEquiv : trPrin 0 1 ≃ₗ[ℤ] GaussianInt :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun y ↦ ⟨y.1 (inl 2), -y.1 (inl 0)⟩
      invFun := fun z ↦ ⟨z.re • tr1 0 + (-z.im) • tr2 1,
        Submodule.add_mem _ (Submodule.smul_mem _ _ tr1_mem) (Submodule.smul_mem _ _ tr2_mem)⟩
      left_inv := fun y ↦ by
        apply Subtype.ext
        conv_rhs => rw [(mem_trPrin_iff y.1).mp y.2]
        simp
      right_inv := fun z ↦ by
        ext <;> simp [tr1, tr2]
      map_add' := fun y y' ↦ by
        ext <;> simp [add_comm] }

theorem trGaussianEquiv_apply (y : trPrin 0 1) :
    trGaussianEquiv y = ⟨y.1 (inl 2), -y.1 (inl 0)⟩ := rfl

/-- **`y² = 2 N(e(y))`**: `T(E_i × E_i)` is `ℤ[i]` with twice the norm. -/
theorem inter_trGaussianEquiv (y : trPrin 0 1) :
    inter y.1 y.1 = 2 * Zsqrtd.norm (trGaussianEquiv y) := by
  rw [trGaussianEquiv_apply, Zsqrtd.norm_def]
  have hy := (mem_trPrin_iff y.1).mp y.2
  rw [hy, inter_self_trBasis]
  simp [tr1, tr2]
  ring

/-- The Gaussian integer of `y` is its period. -/
theorem toComplex_trGaussianEquiv (y : trPrin 0 1) :
    GaussianInt.toComplex (trGaussianEquiv y) = periodPrin I y.1 := by
  rw [trGaussianEquiv_apply, GaussianInt.toComplex_def']
  simp [periodPrin]
  ring

/-- `ℤ²/2ℤ² ≅ ℤ/2 × ℤ/2`. -/
def modTwo : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 × ZMod 2 :=
  LinearMap.prod ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ LinearMap.proj 0)
    ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ LinearMap.proj 1)

theorem modTwo_apply (v : Fin 2 → ℤ) : modTwo v = ((v 0 : ZMod 2), (v 1 : ZMod 2)) := rfl

theorem modTwo_surjective : Function.Surjective modTwo := by
  rintro ⟨u, w⟩
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective w
  exact ⟨![m, n], rfl⟩

theorem ker_modTwo : LinearMap.ker modTwo = LinearMap.range (Matrix.toLin' (trGram 0 1)) := by
  ext v
  rw [LinearMap.mem_ker, modTwo_apply, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd, LinearMap.mem_range]
  push_cast
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨![m, n], ?_⟩
    ext i
    fin_cases i <;> simp [trGram, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm, hn]
  · rintro ⟨w, rfl⟩
    refine ⟨⟨w 0, ?_⟩, ⟨w 1, ?_⟩⟩ <;>
      simp [trGram, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **`T^∨/T ≅ ℤ/2 × ℤ/2`** at `i`. -/
noncomputable def discT_i_equiv : discT 0 1 ≃ₗ[ℤ] ZMod 2 × ZMod 2 :=
  (Submodule.quotEquivOfEq _ _ ker_modTwo.symm).trans
    (modTwo.quotKerEquivOfSurjective modTwo_surjective)

/-- **`NS^∨/NS ≅ ℤ/2 × ℤ/2`** at `i`: the discriminant groups match. -/
noncomputable def discNS_i_equiv : discNS 0 1 ≃ₗ[ℤ] ZMod 2 × ZMod 2 :=
  (discEquivPrin 0 1).trans discT_i_equiv

/-- **The glue at `i`: `Λ²ℤ⁴/(NS ⊕ T) ≅ ℤ/2 × ℤ/2`.** -/
noncomputable def glue_i_equiv : (L6 ⧸ (nsPrin 0 1 ⊔ trPrin 0 1)) ≃ₗ[ℤ] ZMod 2 × ZMod 2 :=
  (glueEquivPrin 0 1).trans discT_i_equiv

/-- **`[Λ²ℤ⁴ : NS ⊕ T] = 4 = |det NS|`** at `i` (S48's `index_one`). -/
theorem index_glue_i : (nsPrin 0 1 ⊔ trPrin 0 1).toAddSubgroup.index = 4 :=
  (index_glue_principal (by norm_num)).trans (by norm_num)

theorem index_glue_i_eq_S48 :
    (nsPrin 0 1 ⊔ trPrin 0 1).toAddSubgroup.index = (nsLattice 1 ⊔ trLattice 1).index := by
  rw [Submodule.sup_toAddSubgroup, nsPrin_i_eq, trPrin_i_eq]

/-! ### The hexagonal corner `ρ` -/

theorem rho_root : rho ^ 2 + ((1 : ℤ) : ℂ) * rho + ((1 : ℤ) : ℂ) = 0 := by
  linear_combination rho_sq

/-- `NS(E_ρ × E_ρ)`: the general description is Zeta12's `NSRho`. -/
theorem nsPrin_rho : nsPrin 1 1 = NSRho := by
  ext x
  rw [mem_nsPrin, mem_NSRho]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

/-- The graph of `τ = ρ` is Zeta12's `classGraphRho`. -/
theorem classGraphTau_rho : classGraphTau 1 1 = classGraphRho := by
  rw [classGraphTau, classGraphRho]
  congr 1

/-- **`Γ_ρ = −e₁₂ + e₁₃ − e₃₄ + e₂₄ − e₂₃`**, in S42's coordinates. -/
theorem classGraphRho_eq : classGraphRho = Sum.elim ![-1, 1, 0] ![-1, 1, -1] := by
  rw [← classGraphTau_rho, classGraphTau_eq]

/-- The span of the four curves on `E_ρ × E_ρ`. -/
def algRhoRho : Submodule ℤ L6 := Submodule.span ℤ {classEx0, class0xE, classDiag, classGraphRho}

theorem algPrin_rho : algPrin 1 1 = algRhoRho := by
  rw [algPrin, classGraphTau_rho, algRhoRho]

/-- **The integral Hodge conjecture for `E_ρ × E_ρ`, with the four curves**: `E × 0`, `0 × E`, the
diagonal and the graph of `ρ` span the Hodge classes over `ℤ`. -/
theorem integralHodgeConjectureFor_ERhoERho :
    IntegralHodgeConjectureFor (hodgeProd rho rho rho_im_ne_zero rho_im_ne_zero) 1 algRhoRho := by
  rw [← algPrin_rho]
  exact integralHodgeConjectureFor_principal rho_im_ne_zero rho_root

theorem algRhoRho_eq_NSRho : algRhoRho = NSRho := integralHodgeConjectureFor_ERhoERho

/-- **The Gram matrix of the four curves at `ρ`.** -/
theorem gram_fourCurves_rho :
    gram ![classEx0, class0xE, classDiag, classGraphRho] =
      !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 3; 1, 1, 3, 0] := by
  rw [← classGraphTau_rho]
  exact gram_fourCurves_principal.trans (by norm_num)

/-- **Its determinant is `−3`.** -/
theorem det_gram_fourCurves_rho :
    (gram ![classEx0, class0xE, classDiag, classGraphRho]).det = -3 := by
  rw [← classGraphTau_rho]
  exact det_gram_fourCurves_principal.trans (by norm_num)

/-- **`Δ·Γ_ρ = deg(1 − ρ) = 3`.** -/
theorem inter_classDiag_classGraphRho : inter classDiag classGraphRho = 3 := by
  rw [← classGraphTau_rho, inter_classDiag_classGraphTau]
  simp [degree, tauHom]

/-- **`T(E_ρ × E_ρ) = A₂`**: `e₁₄ − e₂₃ − e₃₄` and `e₁₂ − e₃₄`. -/
theorem gram_tr_rho : gram ![tr1 1, tr2 1] = !![2, 1; 1, 2] :=
  gram_trBasis.trans (by norm_num)

/-- **`T(E_ρ × E_ρ) ≅ (ℤ[ρ], 2·N)`.** -/
theorem inter_trIsometry_rho (y : trPrin 1 1) :
    (inter y.1 y.1 : ℝ) = 2 * Complex.normSq (trIsometry rho_im_ne_zero 1 1 y) :=
  inter_trIsometry rho_im_ne_zero rho_root y

/-- `ℤ²/A₂ℤ² ≅ ℤ/3` by `v ↦ v₀ + v₁`. -/
def modThree : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 3 where
  toFun v := ((v 0 + v 1 : ℤ) : ZMod 3)
  map_add' v w := by simp only [Pi.add_apply]; push_cast; ring
  map_smul' m v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, zsmul_eq_mul]; push_cast; ring

theorem modThree_apply (v : Fin 2 → ℤ) : modThree v = ((v 0 + v 1 : ℤ) : ZMod 3) := rfl

theorem modThree_surjective : Function.Surjective modThree := by
  intro u
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective u
  exact ⟨![m, 0], by simp [modThree_apply]⟩

theorem ker_modThree : LinearMap.ker modThree = LinearMap.range (Matrix.toLin' (trGram 1 1)) := by
  ext v
  rw [LinearMap.mem_ker, modThree_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, LinearMap.mem_range]
  push_cast
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨![v 0 - k, v 1 - k], ?_⟩
    ext i
    fin_cases i <;> simp [trGram, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  · rintro ⟨w, rfl⟩
    exact ⟨w 0 + w 1, by simp [trGram, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩

/-- **`T^∨/T ≅ ℤ/3`** at `ρ`. -/
noncomputable def discT_rho_equiv : discT 1 1 ≃ₗ[ℤ] ZMod 3 :=
  (Submodule.quotEquivOfEq _ _ ker_modThree.symm).trans
    (modThree.quotKerEquivOfSurjective modThree_surjective)

/-- **`NS^∨/NS ≅ ℤ/3`** at `ρ`: the discriminant groups match. -/
noncomputable def discNS_rho_equiv : discNS 1 1 ≃ₗ[ℤ] ZMod 3 :=
  (discEquivPrin 1 1).trans discT_rho_equiv

/-- **The glue at `ρ`: `Λ²ℤ⁴/(NS ⊕ T) ≅ ℤ/3`.** -/
noncomputable def glue_rho_equiv : (L6 ⧸ (nsPrin 1 1 ⊔ trPrin 1 1)) ≃ₗ[ℤ] ZMod 3 :=
  (glueEquivPrin 1 1).trans discT_rho_equiv

/-- **`[Λ²ℤ⁴ : NS ⊕ T] = 3 = |det NS|`** at `ρ`. -/
theorem index_glue_rho : (nsPrin 1 1 ⊔ trPrin 1 1).toAddSubgroup.index = 3 :=
  (index_glue_principal (by norm_num)).trans (by norm_num)

/-! ### Both corners -/

/-- **The four curves sit on the corners.** At `i`: Gram determinant `−4`, `T = ⟨2⟩²`, glue
`ℤ/2 × ℤ/2`. At `ρ`: Gram determinant `−3`, `T = A₂`, glue `ℤ/3`. In both cases the four curves span
the Hodge classes over `ℤ`. -/
theorem fourCurves_at_corners :
    IntegralHodgeConjectureFor hodgeI 1 algEiEi ∧
      (gram ![classEx0, class0xE, classDiag, classGraphI]).det = -4 ∧
      gram ![tr1 0, tr2 1] = !![2, 0; 0, 2] ∧
      (nsPrin 0 1 ⊔ trPrin 0 1).toAddSubgroup.index = 4 ∧
      Nonempty (discNS 0 1 ≃ₗ[ℤ] discT 0 1) ∧ Nonempty (discT 0 1 ≃ₗ[ℤ] ZMod 2 × ZMod 2) ∧
      IntegralHodgeConjectureFor (hodgeProd rho rho rho_im_ne_zero rho_im_ne_zero) 1 algRhoRho ∧
      (gram ![classEx0, class0xE, classDiag, classGraphRho]).det = -3 ∧
      gram ![tr1 1, tr2 1] = !![2, 1; 1, 2] ∧
      (nsPrin 1 1 ⊔ trPrin 1 1).toAddSubgroup.index = 3 ∧
      Nonempty (discNS 1 1 ≃ₗ[ℤ] discT 1 1) ∧ Nonempty (discT 1 1 ≃ₗ[ℤ] ZMod 3) :=
  ⟨integralHodgeConjectureFor_EiEi', det_gram_fourCurves_i, gram_tr_i, index_glue_i,
    ⟨discEquivPrin 0 1⟩, ⟨discT_i_equiv⟩, integralHodgeConjectureFor_ERhoERho,
    det_gram_fourCurves_rho, gram_tr_rho, index_glue_rho, ⟨discEquivPrin 1 1⟩, ⟨discT_rho_equiv⟩⟩

end TauTrack.Corners.FourCurves
