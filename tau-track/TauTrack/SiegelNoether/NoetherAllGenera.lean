module

public import TauTrack.SiegelNoether.NoetherGenusTwo
public import TauTrack.SiegelNoether.NoetherOrbifold
public import TauTrack.Siegel.Equivariance
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Noether in all genera: universal Casimirs, cone-point charges, and the Cartan flat on `ℍ_n`

Unifying `NoetherOrbifold` (genus `1`, `SL(2, ℝ)` on `ℍ` and its orbifold `SL(2, ℤ)\ℍ`) and
`NoetherGenusTwo` (genus `2`, `Sp(4, ℝ)` on `ℍ₂` and the June diagonal) across arbitrary genus `n`
(`{n : Type*} [Fintype n] [DecidableEq n]`), using the symplectic equivariance of complex
structures from `TauTrack.Siegel.Equivariance`.

## Main results

1. **Universal odd-Casimir vanishing and time reversal (`Abstract`)**:
   * `isUnit_det_of_sq_eq_neg_one`, `conj_charge_self`: any `J` with `J² = -1` is invertible with
     `J⁻¹ = -J`, and along any `IsCSGeodesic J V` its own complex structure conjugates the Noether
     charge to its negative: `J(t) μ(t) J(t)⁻¹ = -μ(t)`.
   * `trace_charge_odd_pow_eq_zero`, `trace_velocity_eq_zero`, `trace_charge_eq_zero`: **every odd
     Casimir `tr(μ^{2k+1})` vanishes identically** for every geodesic in every dimension, and both
     the velocity `V(t)` and the charge `μ(t)` are traceless.
   * `isCSGeodesic_timeReversal`, `charge_timeReversal`: time reversal `t ↦ -t` sends a geodesic to
     a geodesic with opposite velocity and negated charge.

2. **`Sp(2n, ℝ)` equivariance on geodesics and modular orbifold Casimirs (`Equivariance`)**:
   * `signConj`, `signConj_mem_symplecticGroup`, `signConj_inv`, `complexStructureOf_act_eq_conj`:
     the outer involution `M ↦ ε M ε` (`ε = diag(1, -1)`) preserves `Sp(2n, ℝ)`, has inverse
     `Siegel.periodAction M`, and satisfies `J_{M · Z} = (ε M ε) J_Z (ε M ε)⁻¹`.
   * `isCSGeodesic_act`, `charge_act_eq`, `casimir_act_invariant`: `Sp(2n, ℝ)` carries geodesics to
     geodesics, transforms the Noether charge by the adjoint action of `signConj M`, and leaves
     **all Casimirs `tr(μ^k)` strictly invariant** — making them well-defined invariants of the
     Siegel modular orbifold `Sp(2n, ℤ)\ℍ_n` in every genus.

3. **Elliptic cone-point rotational charges and modular inversion bounce (`ConePoints`)**:
   * `coneAngularMomentum`, `coneAngularMomentum_invariant_of_fix`, `coneAngularMomentum_const`,
     `coneAngularMomentum_self_eq_zero`: for any basepoint `Z₀ ∈ ℍ_n`, `tr(J_{Z₀} μ)` is conserved
     along geodesics, invariant under the stabilizer `Stab_{Sp(2n, ℝ)}(Z₀)`, and vanishes at the
     particle's own instantaneous position `Z(t)`.
   * `coneAngularMomentum_I_eq_block_trace`, `coneAngularMomentum_fin1_I`,
     `coneAngularMomentum_fin1_rho`: at the principal cone point `i · 1_n` (fixed by modular
     inversion `Matrix.J n ℝ`), `tr(J_{i·1} μ) = tr(-μ₂₁ + μ₁₂)`. In genus `1` (`Fin 1`), this
     recovers `NoetherOrbifold`'s `J_i = N + X` at `i` and `(2 / √3) J_ρ = (2 / √3)(N + A + X)` at
     `ρ = -1/2 + i √3/2`.
   * `act_J_geodesic_through_I`: **all-genera cone-point bounce / time-reversal**: for *any*
     geodesic `Z(t)` on `ℍ_n` passing through `Z(0) = i · 1_n`, modular inversion acts as exact
     time reversal: `Matrix.J n ℝ · Z(t) = Z(-t)` for all `t ∈ ℝ`.

4. **The all-genera Cartan flat and full Casimir spectrum (`CartanFlat`)**:
   * `xiFlatN`, `yFlatN`, `isCSGeodesic_flatN`, `flatN_eq`, `charge_flatN`: the maximal flat
     `Z(t) = i · diag(e^{t a_i})` on `ℍ_n` for arbitrary rate tuple `a : n → ℝ`, extending
     `NoetherGenusTwo.xiFlat` and `NoetherGenusTwo.yFlat` (`xiFlatN_fin2`, `yFlatN_fin2`).
   * `trace_charge_flatN_even`, `trace_charge_flatN_odd`, `trace_charge_flatN_sq_nonneg`,
     `trace_charge_flatN_sq_eq_zero_iff`, `charpoly_charge_flatN_sq`: the even Casimirs are the
     power sums `2 ∑_i a_i^{2k}`, the odd Casimirs vanish, the energy `tr(μ²)` is positive definite
     in `a`, and `charpoly(μ²) = (∏_i (X - a_i²))²` encodes all `n` independent rate squares with
     multiplicity `2`.
-/

@[expose] public section

open Matrix NormedSpace
open TauTrack.SiegelNoether.NoetherGenusTwo (IsCSGeodesic charge)

namespace TauTrack.SiegelNoether.NoetherAllGenera

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## Section 1: Universal Odd-Casimir Vanishing & Time-Reversal Conjugation -/

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A² = -1`, then `-A` is a right inverse of `A`: `A (-A) = 1`. -/
theorem mul_neg_eq_one_of_sq_eq_neg_one {A : Matrix ι ι ℝ} (hA : A * A = -1) :
    A * (-A) = 1 := by
  rw [Matrix.mul_neg, hA, neg_neg]

/-- If `A² = -1`, then `A⁻¹ = -A`. -/
theorem inv_eq_neg_of_sq_eq_neg_one {A : Matrix ι ι ℝ} (hA : A * A = -1) :
    A⁻¹ = -A :=
  Matrix.inv_eq_right_inv (mul_neg_eq_one_of_sq_eq_neg_one hA)

/-- If `A² = -1`, then `A` has invertible determinant (with `A * (-A) = 1` and `A⁻¹ = -A`). -/
theorem isUnit_det_of_sq_eq_neg_one {A : Matrix ι ι ℝ} (hA : A * A = -1) :
    IsUnit A.det :=
  isUnit_det_of_right_inverse (mul_neg_eq_one_of_sq_eq_neg_one hA)

/-- Along any geodesic of complex structures, `J(t)` conjugates the Noether charge `μ(t)` to
`-μ(t)`. -/
theorem conj_charge_self {J V : ℝ → Matrix ι ι ℝ} (h : IsCSGeodesic J V) (t : ℝ) :
    J t * charge J V t * (J t)⁻¹ = -charge J V t := by
  rw [inv_eq_neg_of_sq_eq_neg_one (h.sq t), charge, Matrix.mul_neg]
  have halg : J t * (J t * V t) * J t = (J t * J t) * (V t * J t) := by
    simp only [Matrix.mul_assoc]
  rw [halg, h.sq t, h.anticomm t, neg_one_mul, neg_neg]

/-- **Universal odd-Casimir vanishing**: along any geodesic of complex structures in any dimension,
every odd power `μ(t)^{2k+1}` of the Noether charge has trace zero. -/
theorem trace_charge_odd_pow_eq_zero {J V : ℝ → Matrix ι ι ℝ} (h : IsCSGeodesic J V)
    (k : ℕ) (t : ℝ) :
    (charge J V t ^ (2 * k + 1)).trace = 0 := by
  have hconj := NoetherGenusTwo.trace_conj_pow
    (isUnit_det_of_sq_eq_neg_one (h.sq t)) (charge J V t) (2 * k + 1)
  rw [conj_charge_self h t, Odd.neg_pow ⟨k, rfl⟩, Matrix.trace_neg] at hconj
  linarith

/-- Along any geodesic of complex structures, `J(t)` conjugates the velocity `V(t)` to `-V(t)`. -/
theorem conj_velocity_self {J V : ℝ → Matrix ι ι ℝ} (h : IsCSGeodesic J V) (t : ℝ) :
    J t * V t * (J t)⁻¹ = -V t := by
  rw [inv_eq_neg_of_sq_eq_neg_one (h.sq t), Matrix.mul_neg, Matrix.mul_assoc, h.anticomm t,
    Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, h.sq t, neg_one_mul]

/-- The velocity `V(t)` of a geodesic of complex structures is traceless. -/
theorem trace_velocity_eq_zero {J V : ℝ → Matrix ι ι ℝ} (h : IsCSGeodesic J V) (t : ℝ) :
    (V t).trace = 0 := by
  have hconj := NoetherGenusTwo.trace_conj_pow
    (isUnit_det_of_sq_eq_neg_one (h.sq t)) (V t) 1
  rw [pow_one, pow_one, conj_velocity_self h t, Matrix.trace_neg] at hconj
  linarith

/-- The Noether charge `μ(t) = J(t) V(t)` of a geodesic of complex structures is traceless. -/
theorem trace_charge_eq_zero {J V : ℝ → Matrix ι ι ℝ} (h : IsCSGeodesic J V) (t : ℝ) :
    (charge J V t).trace = 0 := by
  simpa using trace_charge_odd_pow_eq_zero h 0 t

omit [Fintype ι] [DecidableEq ι] in
private theorem hasDerivAt_matrix_comp_neg {F : ℝ → Matrix ι ι ℝ} {F' : Matrix ι ι ℝ} {t : ℝ}
    (hF : HasDerivAt F F' (-t)) :
    HasDerivAt (fun s ↦ F (-s)) (-F') t := by
  have hd := (hF.hasFDerivAt.comp t (hasDerivAt_neg t).hasFDerivAt).hasDerivAt
  have heq : ((ContinuousLinearMap.toSpanSingleton ℝ F' ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ)) 1) = -F' := by simp
  rwa [heq] at hd

/-- Time reversal `t ↦ -t` sends a geodesic `(J, V)` to a geodesic `(t ↦ J(-t), t ↦ -V(-t))`. -/
theorem isCSGeodesic_timeReversal {J V : ℝ → Matrix ι ι ℝ} (h : IsCSGeodesic J V) :
    IsCSGeodesic (fun t ↦ J (-t)) (fun t ↦ -V (-t)) where
  sq t := h.sq (-t)
  hasDerivAt_J t := hasDerivAt_matrix_comp_neg (h.hasDerivAt_J (-t))
  hasDerivAt_V t := by
    have hd := (hasDerivAt_matrix_comp_neg (h.hasDerivAt_V (-t))).const_mul (-1 : Matrix ι ι ℝ)
    have hf : (fun s ↦ (-1 : Matrix ι ι ℝ) * V (-s)) = fun s ↦ -V (-s) := by
      funext s; simp
    have hd' : (-1 : Matrix ι ι ℝ) * -(J (-t) * V (-t) * V (-t)) =
        J (-t) * (-V (-t)) * (-V (-t)) := by simp
    rwa [hf, hd'] at hd

omit [DecidableEq ι] in
/-- Under time reversal `t ↦ -t`, the Noether charge changes sign: `μ_rev(t) = -μ(-t)`. -/
theorem charge_timeReversal (J V : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    charge (fun s ↦ J (-s)) (fun s ↦ -V (-s)) t = -charge J V (-t) := by
  simp [charge]

end Abstract

/-! ## Section 2: `Sp(2n, ℝ)` Equivariance on Geodesics & Modular Orbifold Casimirs -/

section Equivariance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation by `ε = diag(1, -1)`: `signConj M = ε M ε`, the representation through which
`Sp(2n, ℝ)` conjugates complex structures (`J_{M · Z} = signConj M · J_Z · (signConj M)⁻¹`). -/
def signConj (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Siegel.signMatrix n * M * Siegel.signMatrix n

@[simp]
theorem signConj_one : signConj (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 1 := by
  rw [signConj, Matrix.mul_one, Siegel.signMatrix_mul_self]

theorem signConj_mul (M N : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    signConj (M * N) = signConj M * signConj N := by
  calc signConj (M * N)
      = Siegel.signMatrix n * M * 1 * N * Siegel.signMatrix n := by
        simp only [signConj, Matrix.mul_one, Matrix.mul_assoc]
    _ = signConj M * signConj N := by
        rw [← Siegel.signMatrix_mul_self]
        simp only [signConj, Matrix.mul_assoc]

@[simp]
theorem signConj_signConj (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    signConj (signConj M) = M := by
  calc signConj (signConj M)
      = (Siegel.signMatrix n * Siegel.signMatrix n) * M *
          (Siegel.signMatrix n * Siegel.signMatrix n) := by
        simp only [signConj, Matrix.mul_assoc]
    _ = M := by
        rw [Siegel.signMatrix_mul_self, Matrix.one_mul, Matrix.mul_one]

omit [Fintype n] in
theorem transpose_signMatrix : (Siegel.signMatrix n)ᵀ = Siegel.signMatrix n := by
  simp [Siegel.signMatrix, fromBlocks_transpose]

theorem signMatrix_mul_J_mul_signMatrix :
    Siegel.signMatrix n * Matrix.J n ℝ * Siegel.signMatrix n = -Matrix.J n ℝ := by
  simp [Siegel.signMatrix, Matrix.J, fromBlocks_multiply, fromBlocks_neg]

/-- `signConj` is an outer involution of the real symplectic group `Sp(2n, ℝ)`. -/
theorem signConj_mem_symplecticGroup {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) :
    signConj M ∈ symplecticGroup n ℝ := by
  have h := SymplecticGroup.mem_iff.mp hM
  rw [SymplecticGroup.mem_iff, signConj, transpose_mul, transpose_mul, transpose_signMatrix]
  calc Siegel.signMatrix n * M * Siegel.signMatrix n * Matrix.J n ℝ *
        (Siegel.signMatrix n * (Mᵀ * Siegel.signMatrix n))
      = Siegel.signMatrix n * M *
          (Siegel.signMatrix n * Matrix.J n ℝ * Siegel.signMatrix n) *
          Mᵀ * Siegel.signMatrix n := by
        simp only [Matrix.mul_assoc]
    _ = -(Siegel.signMatrix n * (M * Matrix.J n ℝ * Mᵀ) * Siegel.signMatrix n) := by
        rw [signMatrix_mul_J_mul_signMatrix]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = Matrix.J n ℝ := by
        rw [h, signMatrix_mul_J_mul_signMatrix, neg_neg]

theorem signConj_mul_periodAction {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) :
    signConj M * Siegel.periodAction M = 1 :=
  mul_eq_one_comm.mp (Siegel.periodAction_mul_signConj hM)

theorem isUnit_det_signConj {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) :
    IsUnit (signConj M).det :=
  isUnit_det_of_right_inverse (signConj_mul_periodAction hM)

theorem signConj_inv {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) :
    (signConj M)⁻¹ = Siegel.periodAction M :=
  Matrix.inv_eq_right_inv (signConj_mul_periodAction hM)

/-- Equivariance of complex structures in `signConj` form:
`J_{M · Z} = signConj M · J_Z · (signConj M)⁻¹`. -/
theorem complexStructureOf_act_eq_conj {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) {Z : Matrix n n ℂ} (hZ : Siegel.IsSiegel Z) :
    Siegel.complexStructureOf (Siegel.act M Z) =
      signConj M * Siegel.complexStructureOf Z * (signConj M)⁻¹ := by
  rw [signConj_inv hM]
  exact Siegel.complexStructureOf_act hM hZ

/-- **Symplectic action on geodesics**: `Sp(2n, ℝ)` carries any geodesic `Z(t)` in `ℍ_n` to a
geodesic `M · Z(t)` with velocity conjugated by `signConj M`. -/
theorem isCSGeodesic_act {Z : ℝ → Matrix n n ℂ}
    {V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ) :
    IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Siegel.act M (Z t)))
      (fun t ↦ signConj M * V t * (signConj M)⁻¹) := by
  have hfun : (fun t ↦ Siegel.complexStructureOf (Siegel.act M (Z t))) =
      fun t ↦ signConj M * Siegel.complexStructureOf (Z t) * (signConj M)⁻¹ :=
    funext fun t ↦ complexStructureOf_act_eq_conj hM (hZ t)
  rw [hfun]
  exact hg.conj (isUnit_det_signConj hM)

/-- **Adjoint equivariance of the Noether charge**: under `Z ↦ M · Z`, the Noether moment map
transforms by `μ ↦ signConj M · μ · (signConj M)⁻¹`. -/
theorem charge_act_eq {Z : ℝ → Matrix n n ℂ}
    {V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hZ : ∀ t, Siegel.IsSiegel (Z t))
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ) (t : ℝ) :
    charge (fun s ↦ Siegel.complexStructureOf (Siegel.act M (Z s)))
      (fun s ↦ signConj M * V s * (signConj M)⁻¹) t =
      signConj M * charge (fun s ↦ Siegel.complexStructureOf (Z s)) V t * (signConj M)⁻¹ := by
  simp only [charge, complexStructureOf_act_eq_conj hM (hZ t), Matrix.mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (isUnit_det_signConj hM)]

/-- **Orbifold invariance of all Casimirs**: every power trace `tr(μ^k)` is both conserved in time
and invariant under the full `Sp(2n, ℝ)` action (hence descending to `Sp(2n, ℤ)\ℍ_n`). -/
theorem casimir_act_invariant {Z : ℝ → Matrix n n ℂ}
    {V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hg : IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V)
    {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : M ∈ symplecticGroup n ℝ) (k : ℕ) (t : ℝ) :
    (charge (fun s ↦ Siegel.complexStructureOf (Siegel.act M (Z s)))
      (fun s ↦ signConj M * V s * (signConj M)⁻¹) t ^ k).trace =
      (charge (fun s ↦ Siegel.complexStructureOf (Z s)) V 0 ^ k).trace := by
  rw [charge_act_eq hZ hM t, NoetherGenusTwo.trace_conj_pow (isUnit_det_signConj hM) _ k,
    hg.trace_charge_pow_const k t]

end Equivariance

/-! ## Section 3: Elliptic Cone-Point Rotational Charges & Modular Inversion Time-Reversal -/

section ConePoints

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Cone-point rotational Noether charge** (angular momentum about `Z₀ ∈ ℍ_n`):
pairing the Noether moment map `μ` with the harmonic-oscillator generator `J_{Z₀}` of `Z₀`. -/
noncomputable def coneAngularMomentum (Z₀ : Matrix n n ℂ)
    (μ : Matrix (n ⊕ n) (n ⊕ n) ℝ) : ℝ :=
  (Siegel.complexStructureOf Z₀ * μ).trace

/-- **Isotropy invariance at elliptic cone points**: if `M ∈ Sp(2n, ℝ)` fixes `Z₀ ∈ ℍ_n`, then the
rotational charge `coneAngularMomentum Z₀` is invariant under the adjoint action of `signConj M` on
*every* matrix `μ`, and therefore descends to the modular orbifold at the cone point `[Z₀]`. -/
theorem coneAngularMomentum_invariant_of_fix {M : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : M ∈ symplecticGroup n ℝ) {Z₀ : Matrix n n ℂ} (hZ₀ : Siegel.IsSiegel Z₀)
    (hfix : Siegel.act M Z₀ = Z₀) (μ : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    coneAngularMomentum Z₀ (signConj M * μ * (signConj M)⁻¹) = coneAngularMomentum Z₀ μ := by
  have hg := isUnit_det_signConj hM
  have hJ : signConj M * Siegel.complexStructureOf Z₀ * (signConj M)⁻¹ =
      Siegel.complexStructureOf Z₀ := by
    rw [← complexStructureOf_act_eq_conj hM hZ₀, hfix]
  calc coneAngularMomentum Z₀ (signConj M * μ * (signConj M)⁻¹)
      = ((signConj M * Siegel.complexStructureOf Z₀ * (signConj M)⁻¹) *
          (signConj M * μ * (signConj M)⁻¹)).trace := by
        rw [coneAngularMomentum, hJ]
    _ = (signConj M * (Siegel.complexStructureOf Z₀ * μ) * (signConj M)⁻¹).trace := by
        simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hg]
    _ = coneAngularMomentum Z₀ μ := by
        rw [coneAngularMomentum, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          nonsing_inv_mul _ hg, Matrix.one_mul]

/-- `coneAngularMomentum Z₀` is conserved along every geodesic. -/
theorem coneAngularMomentum_const (Z₀ : Matrix n n ℂ)
    {J V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (h : IsCSGeodesic J V) (t : ℝ) :
    coneAngularMomentum Z₀ (charge J V t) = coneAngularMomentum Z₀ (charge J V 0) := by
  rw [h.charge_const t]

/-- **Zero self-angular-momentum**: at the particle's own instantaneous position `Z(t)`, its
rotational charge `tr(J_{Z(t)} μ(t))` vanishes identically (`J (J V) = -V` and `tr V = 0`). -/
theorem coneAngularMomentum_self_eq_zero {Z : ℝ → Matrix n n ℂ}
    {V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (h : IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V) (t : ℝ) :
    (Siegel.complexStructureOf (Z t) *
      charge (fun s ↦ Siegel.complexStructureOf (Z s)) V t).trace = 0 := by
  rw [charge, ← Matrix.mul_assoc, h.sq t, neg_one_mul, Matrix.trace_neg,
    trace_velocity_eq_zero h t, neg_zero]

/-- For a purely imaginary matrix `i · Y` (`Y` real), `complexStructureOf` reduces to
`complexStructure 0 Y`. -/
theorem complexStructureOf_I_smul_cx (Y : Matrix n n ℝ) :
    Siegel.complexStructureOf (Complex.I • Siegel.cx Y) = Siegel.complexStructure 0 Y := by
  have hre : (Complex.I • Siegel.cx Y).map Complex.re = 0 := by
    ext i j
    simp [Siegel.cx]
  have him : (Complex.I • Siegel.cx Y).map Complex.im = Y := by
    ext i j
    simp [Siegel.cx]
  rw [Siegel.complexStructureOf, hre, him]

/-- At the principal elliptic cone point `i · 1_n ∈ ℍ_n`, `complexStructureOf` is `Matrix.J n ℝ`. -/
theorem complexStructureOf_I_smul_one :
    Siegel.complexStructureOf (Complex.I • (1 : Matrix n n ℂ)) = Matrix.J n ℝ := by
  rw [← Siegel.cx_one, complexStructureOf_I_smul_cx, Siegel.complexStructure_zero_one]

/-- `signConj` negates modular inversion `Matrix.J n ℝ`. -/
theorem signConj_J : signConj (Matrix.J n ℝ) = -Matrix.J n ℝ :=
  signMatrix_mul_J_mul_signMatrix

/-- Modular inversion `Matrix.J n ℝ` belongs to `Sp(2n, ℝ)`. -/
theorem J_mem_symplecticGroup : Matrix.J n ℝ ∈ symplecticGroup n ℝ := by
  rw [SymplecticGroup.mem_iff, J_transpose, Matrix.mul_neg, J_squared, neg_one_mul, neg_neg]

/-- Modular inversion `Matrix.J n ℝ` fixes the principal elliptic point `i · 1_n`. -/
theorem act_J_I_smul_one :
    Siegel.act (Matrix.J n ℝ) (Complex.I • (1 : Matrix n n ℂ)) =
      Complex.I • (1 : Matrix n n ℂ) := by
  have hinv : (Complex.I • (1 : Matrix n n ℂ))⁻¹ = (-Complex.I) • (1 : Matrix n n ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    simp
  have hnum : Siegel.num (Matrix.J n ℝ) (Complex.I • (1 : Matrix n n ℂ)) = -1 := by
    simp [Siegel.num, Matrix.J, Siegel.cx_neg]
  have hden : Siegel.den (Matrix.J n ℝ) (Complex.I • (1 : Matrix n n ℂ)) =
      Complex.I • (1 : Matrix n n ℂ) := by
    simp [Siegel.den, Matrix.J]
  rw [Siegel.act, hnum, hden, hinv, Matrix.mul_smul, neg_one_mul, smul_neg, neg_smul, neg_neg]

/-- At `Z₀ = i · 1_n`, the cone angular momentum is the block trace `tr(-μ₂₁ + μ₁₂)`. -/
theorem coneAngularMomentum_I_eq_block_trace (μ : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    coneAngularMomentum (Complex.I • (1 : Matrix n n ℂ)) μ =
      (-μ.toBlocks₂₁ + μ.toBlocks₁₂).trace := by
  rw [coneAngularMomentum, complexStructureOf_I_smul_one]
  conv_lhs => rw [← fromBlocks_toBlocks μ]
  rw [Matrix.J, fromBlocks_multiply]
  simp only [Matrix.zero_mul, neg_one_mul, Matrix.one_mul, zero_add, add_zero,
    trace_fromBlocks, Matrix.trace_add, Matrix.trace_neg]

/-- **Genus-1 bridge at `i`**: for the `sl(2, ℝ)` moment-map matrix `μ = (A X; -N -A)`,
`coneAngularMomentum (i · 1)` recovers `NoetherOrbifold`'s rotational charge `J_i = N + X`. -/
theorem coneAngularMomentum_fin1_I (N A X : ℝ) :
    coneAngularMomentum (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fromBlocks (Matrix.of ![![A]]) (Matrix.of ![![X]])
        (Matrix.of ![![-N]]) (Matrix.of ![![-A]])) = N + X := by
  rw [coneAngularMomentum_I_eq_block_trace]
  simp [Matrix.trace]

/-- **Genus-1 bridge at `ρ = -1/2 + i √3/2`**: for `μ = (A X; -N -A)`, `coneAngularMomentum ρ`
equals `(2 / √3) (N + A + X)`, i.e., `2 / √3` times `NoetherOrbifold`'s `J_ρ = N + A + X`. -/
theorem coneAngularMomentum_fin1_rho (N A X : ℝ) :
    coneAngularMomentum
      (Matrix.of ![![(-1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2)]])
      (fromBlocks (Matrix.of ![![A]]) (Matrix.of ![![X]])
        (Matrix.of ![![-N]]) (Matrix.of ![![-A]])) =
      (2 / Real.sqrt 3) * (N + A + X) := by
  let Z₀ : Matrix (Fin 1) (Fin 1) ℂ :=
    Matrix.of ![![(-1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2)]]
  have hsqrt : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hre : Z₀.map Complex.re = Matrix.of ![![(-1 / 2 : ℝ)]] := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Z₀]
  have him : Z₀.map Complex.im = Matrix.of ![![Real.sqrt 3 / 2]] := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Z₀]
  have hinv : (Matrix.of ![![Real.sqrt 3 / 2]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
      Matrix.of ![![2 / Real.sqrt 3]] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.one_apply_eq]
    field_simp
  change (Siegel.complexStructureOf Z₀ * _).trace = _
  rw [Siegel.complexStructureOf, hre, him, Siegel.complexStructure, hinv, fromBlocks_multiply,
    trace_fromBlocks]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Fin.isValue, Matrix.add_apply,
    Matrix.mul_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- `NoetherOrbifold` instantiation of `coneAngularMomentum_fin1_I` in real phase-space coordinates
`(x, y, u, v)`. -/
theorem coneAngularMomentum_fin1_I_orbifold (x y u v : ℝ) :
    coneAngularMomentum (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fromBlocks (Matrix.of ![![NoetherOrbifold.chargeA x y u v]])
        (Matrix.of ![![NoetherOrbifold.chargeX x y u v]])
        (Matrix.of ![![-NoetherOrbifold.chargeN x y u v]])
        (Matrix.of ![![-NoetherOrbifold.chargeA x y u v]])) =
      NoetherOrbifold.chargeN x y u v + NoetherOrbifold.chargeX x y u v :=
  coneAngularMomentum_fin1_I _ _ _

/-- `NoetherOrbifold` instantiation of `coneAngularMomentum_fin1_rho` in real phase-space
coordinates `(x, y, u, v)`. -/
theorem coneAngularMomentum_fin1_rho_orbifold (x y u v : ℝ) :
    coneAngularMomentum
      (Matrix.of ![![(-1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2)]])
      (fromBlocks (Matrix.of ![![NoetherOrbifold.chargeA x y u v]])
        (Matrix.of ![![NoetherOrbifold.chargeX x y u v]])
        (Matrix.of ![![-NoetherOrbifold.chargeN x y u v]])
        (Matrix.of ![![-NoetherOrbifold.chargeA x y u v]])) =
      (2 / Real.sqrt 3) *
        (NoetherOrbifold.chargeN x y u v + NoetherOrbifold.chargeA x y u v +
          NoetherOrbifold.chargeX x y u v) :=
  coneAngularMomentum_fin1_rho _ _ _

/-- `Siegel.complexStructureOf` is injective on the Siegel upper half-space `ℍ_n`. -/
theorem complexStructureOf_injective {Z Z' : Matrix n n ℂ}
    (hZ : Siegel.IsSiegel Z) (hZ' : Siegel.IsSiegel Z')
    (h : Siegel.complexStructureOf Z = Siegel.complexStructureOf Z') :
    Z = Z' := by
  have hY : IsUnit (Z.map Complex.im).det := hZ.2.det_pos.ne'.isUnit
  have hY' : IsUnit (Z'.map Complex.im).det := hZ'.2.det_pos.ne'.isUnit
  obtain ⟨hre, him⟩ := NoetherGenusTwo.complexStructure_injective hY hY' h
  rw [← Siegel.cx_re_add_im Z, ← Siegel.cx_re_add_im Z', hre, him]

/-- Along any geodesic `Z(t)` on `ℍ_n` passing through `Z(0) = i · 1_n`, modular inversion
`Matrix.J n ℝ` acts on `J_{Z(t)}` as exact time reversal `t ↦ -t`. -/
theorem complexStructureOf_act_J_geodesic_through_I {Z : ℝ → Matrix n n ℂ}
    {V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hZ0 : Z 0 = Complex.I • (1 : Matrix n n ℂ))
    (hg : IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V) (t : ℝ) :
    Siegel.complexStructureOf (Siegel.act (Matrix.J n ℝ) (Z t)) =
      Siegel.complexStructureOf (Z (-t)) := by
  set μ₀ : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    charge (fun s ↦ Siegel.complexStructureOf (Z s)) V 0
  have hJ0 : Siegel.complexStructureOf (Z 0) = Matrix.J n ℝ := by
    rw [hZ0, complexStructureOf_I_smul_one]
  have hnegJ_inv : (-Matrix.J n ℝ)⁻¹ = Matrix.J n ℝ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul, J_squared, neg_neg]
  have hJu : IsUnit (Matrix.J n ℝ) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_J n ℝ)
  have hconj_μ : Matrix.J n ℝ * (t • -μ₀) * (Matrix.J n ℝ)⁻¹ = (-t) • -μ₀ := by
    have hc := conj_charge_self hg 0
    change Siegel.complexStructureOf (Z 0) * μ₀ * (Siegel.complexStructureOf (Z 0))⁻¹ = -μ₀ at hc
    rw [hJ0] at hc
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, hc, neg_neg,
      neg_smul, smul_neg, neg_neg]
  have hexp : Matrix.J n ℝ * NormedSpace.exp (t • -μ₀) * (Matrix.J n ℝ)⁻¹ =
      NormedSpace.exp ((-t) • -μ₀) := by
    rw [← Matrix.exp_conj (Matrix.J n ℝ) (t • -μ₀) hJu, hconj_μ]
  rw [complexStructureOf_act_eq_conj J_mem_symplecticGroup (hZ t), signConj_J, hnegJ_inv,
    hg.eq_mul_exp t, hg.eq_mul_exp (-t), hJ0]
  calc -Matrix.J n ℝ * (Matrix.J n ℝ * NormedSpace.exp (t • -μ₀)) * Matrix.J n ℝ
      = Matrix.J n ℝ * (Matrix.J n ℝ * NormedSpace.exp (t • -μ₀) * (-Matrix.J n ℝ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = Matrix.J n ℝ * (Matrix.J n ℝ * NormedSpace.exp (t • -μ₀) * (Matrix.J n ℝ)⁻¹) := by
        rw [J_inv]
    _ = Matrix.J n ℝ * NormedSpace.exp ((-t) • -μ₀) := by
        rw [hexp]

/-- **All-genera cone-point bounce / time-reversal theorem**: for every geodesic `Z(t)` in `ℍ_n`
with `Z(0) = i · 1_n`, modular inversion reverses time along the trajectory:
`Matrix.J n ℝ · Z(t) = Z(-t)` (so on the modular orbifold `Sp(2n, ℤ)\ℍ_n`, the geodesic bounces
back along its incoming path upon hitting the cone point `[i · 1_n]`). -/
theorem act_J_geodesic_through_I {Z : ℝ → Matrix n n ℂ}
    {V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hZ : ∀ t, Siegel.IsSiegel (Z t))
    (hZ0 : Z 0 = Complex.I • (1 : Matrix n n ℂ))
    (hg : IsCSGeodesic (fun t ↦ Siegel.complexStructureOf (Z t)) V) (t : ℝ) :
    Siegel.act (Matrix.J n ℝ) (Z t) = Z (-t) :=
  complexStructureOf_injective
    (Siegel.isSiegel_act J_mem_symplecticGroup (hZ t))
    (hZ (-t))
    (complexStructureOf_act_J_geodesic_through_I hZ hZ0 hg t)

end ConePoints

/-! ## Section 4: The All-Genera Cartan Flat & Full Casimir Spectrum -/

section CartanFlat

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Cartan flat generator `ξ(a) = diag(-a, a)` in `sp(2n, ℝ)` for rate tuple `a : n → ℝ`. -/
def xiFlatN (a : n → ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  diagonal (Sum.elim (-a) a)

/-- The Cartan flat imaginary-part curve `Y(t) = diag(e^{t a_i})` on `ℍ_n`. -/
noncomputable def yFlatN (a : n → ℝ) (t : ℝ) : Matrix n n ℝ :=
  diagonal fun i ↦ Real.exp (t * a i)

/-- Compatibility with `NoetherGenusTwo.xiFlat` in genus `2`. -/
theorem xiFlatN_fin2 (a b : ℝ) : xiFlatN ![a, b] = NoetherGenusTwo.xiFlat a b := rfl

/-- Compatibility with `NoetherGenusTwo.yFlat` in genus `2`. -/
theorem yFlatN_fin2 (a b t : ℝ) : yFlatN ![a, b] t = NoetherGenusTwo.yFlat a b t := rfl

/-- `xiFlatN a` anticommutes with the base complex structure `Matrix.J n ℝ`. -/
theorem xiFlatN_anticomm (a : n → ℝ) :
    xiFlatN a * Matrix.J n ℝ = -(Matrix.J n ℝ * xiFlatN a) := by
  rw [xiFlatN, ← fromBlocks_diagonal, Matrix.J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_neg]
  simp [diagonal_neg]

/-- **The all-genera Cartan flat** `t ↦ J₀ exp(t ξ(a))` is a geodesic of complex structures. -/
theorem isCSGeodesic_flatN (a : n → ℝ) :
    IsCSGeodesic (fun t ↦ Matrix.J n ℝ * NormedSpace.exp (t • xiFlatN a))
      (fun t ↦ Matrix.J n ℝ * NormedSpace.exp (t • xiFlatN a) * xiFlatN a) :=
  NoetherGenusTwo.isCSGeodesic_mul_exp (J_squared n ℝ) (xiFlatN_anticomm a)

omit [Fintype n] in
/-- `yFlatN a t = diag(e^{t a_i})` is positive definite for all `a` and `t`. -/
theorem yFlatN_posDef (a : n → ℝ) (t : ℝ) : (yFlatN a t).PosDef := by
  rw [yFlatN, posDef_diagonal_iff]
  intro i
  exact Real.exp_pos (t * a i)

/-- `Z(t) = i · diag(e^{t a_i})` lies in the Siegel upper half-space `ℍ_n` for all `a` and `t`. -/
theorem isSiegel_I_smul_yFlatN (a : n → ℝ) (t : ℝ) :
    Siegel.IsSiegel (Complex.I • Siegel.cx (yFlatN a t)) := by
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_smul, ← Siegel.cx_transpose, yFlatN, diagonal_transpose]
  · have him : (Complex.I • Siegel.cx (yFlatN a t)).map Complex.im = yFlatN a t := by
      ext i j
      simp [Siegel.cx]
    rw [him]
    exact yFlatN_posDef a t

theorem yFlatN_mul (a : n → ℝ) (t : ℝ) :
    yFlatN a t * (diagonal fun i ↦ Real.exp (-(t * a i))) = 1 := by
  rw [yFlatN, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem yFlatN_inv (a : n → ℝ) (t : ℝ) :
    (yFlatN a t)⁻¹ = diagonal fun i ↦ Real.exp (-(t * a i)) :=
  Matrix.inv_eq_right_inv (yFlatN_mul a t)

/-- **Siegel coordinates of the Cartan flat**: `J₀ exp(t ξ(a))` is the complex structure of
`Z(t) = i · diag(e^{t a_i})`. -/
theorem flatN_eq (a : n → ℝ) (t : ℝ) :
    Matrix.J n ℝ * NormedSpace.exp (t • xiFlatN a) =
      Siegel.complexStructure 0 (yFlatN a t) := by
  have hv : NormedSpace.exp (t • Sum.elim (-a) a) =
      Sum.elim (fun i ↦ Real.exp (-(t * a i))) (fun i ↦ Real.exp (t * a i)) := by
    funext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    rcases i with i | i <;> simp [mul_neg]
  have he : NormedSpace.exp (t • xiFlatN a) =
      diagonal (NormedSpace.exp (t • Sum.elim (-a) a)) := by
    rw [xiFlatN, ← diagonal_smul, Matrix.exp_diagonal]
  rw [he, hv, ← fromBlocks_diagonal, Siegel.complexStructure, yFlatN_inv, Matrix.J,
    fromBlocks_multiply]
  simp [yFlatN]

/-- The conserved Noether charge of the Cartan flat is `-xiFlatN a = diag(a, -a)`. -/
theorem charge_flatN (a : n → ℝ) (t : ℝ) :
    charge (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a))
      (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a) * xiFlatN a) t =
      -xiFlatN a :=
  NoetherGenusTwo.charge_mul_exp (J_squared n ℝ) (xiFlatN_anticomm a) t

/-- **All-genera even Casimir spectrum**: for every `k : ℕ`, the `2k`-th Casimir of the Cartan flat
is twice the `2k`-th power sum of the rate vector `a`. -/
theorem trace_charge_flatN_even (a : n → ℝ) (k : ℕ) (t : ℝ) :
    (charge (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a))
      (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a) * xiFlatN a) t ^
      (2 * k)).trace = 2 * ∑ i : n, (a i) ^ (2 * k) := by
  have hev : Even (2 * k) := ⟨k, two_mul k⟩
  rw [charge_flatN, hev.neg_pow, xiFlatN, diagonal_pow, trace_diagonal, Fintype.sum_sum_type]
  simp only [Pi.pow_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, hev.neg_pow]
  rw [← two_mul]

/-- **All-genera odd Casimir spectrum**: every odd Casimir of the Cartan flat vanishes. -/
theorem trace_charge_flatN_odd (a : n → ℝ) (k : ℕ) (t : ℝ) :
    (charge (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a))
      (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a) * xiFlatN a) t ^
      (2 * k + 1)).trace = 0 :=
  trace_charge_odd_pow_eq_zero (isCSGeodesic_flatN a) k t

/-- The quadratic Casimir (kinetic energy) `tr(μ²)` of the Cartan flat is non-negative. -/
theorem trace_charge_flatN_sq_nonneg (a : n → ℝ) (t : ℝ) :
    0 ≤ (charge (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a))
      (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a) * xiFlatN a) t ^ 2).trace := by
  have h2 := trace_charge_flatN_even a 1 t
  simp only [Nat.mul_one] at h2
  rw [h2]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))

/-- The quadratic Casimir `tr(μ²)` of the Cartan flat vanishes if and only if all rates vanish. -/
theorem trace_charge_flatN_sq_eq_zero_iff (a : n → ℝ) (t : ℝ) :
    (charge (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a))
      (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a) * xiFlatN a) t ^ 2).trace = 0 ↔
      a = 0 := by
  have h2 := trace_charge_flatN_even a 1 t
  simp only [Nat.mul_one] at h2
  rw [h2, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (a i))]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, funext_iff, Pi.zero_apply]

/-- **Characteristic polynomial of `μ²` on the Cartan flat**: `charpoly(μ²) = (∏_i (X - a_i²))²`,
showing that the `n` independent Casimir invariants `tr(μ^{2k})` (`1 ≤ k ≤ n`) determine the full
multiset of squared rates `{a_i²}` with double multiplicity. -/
theorem charpoly_charge_flatN_sq (a : n → ℝ) (t : ℝ) :
    (charge (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a))
      (fun s ↦ Matrix.J n ℝ * NormedSpace.exp (s • xiFlatN a) * xiFlatN a) t ^ 2).charpoly =
      (∏ i : n, (Polynomial.X - Polynomial.C (a i ^ 2))) ^ 2 := by
  have hsq : (-xiFlatN a) ^ 2 = diagonal (Sum.elim (fun i ↦ a i ^ 2) (fun i ↦ a i ^ 2)) := by
    rw [neg_sq, xiFlatN, diagonal_pow]
    congr 1
    funext x
    rcases x with i | i <;> simp
  rw [charge_flatN, hsq, Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← sq]

end CartanFlat

end TauTrack.SiegelNoether.NoetherAllGenera
