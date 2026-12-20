module

public import TauTrack.Corners.Embeddings.Saturation
public import TauTrack.MassFormula.ClassList
import all TauTrack.Corners.Embeddings.Saturation
import all TauTrack.MassFormula.ResidueAlgebra

/-!
# Gross's ternary lattice `S(O)` equals `⊕ ℤ τ₁` for every quaternion gluing

Let `Q : QuatGlue q c₁ c₃` be a quaternion gluing at an odd prime `q` with `Q.n = 1` and
`latt Q.b = O.toAddSubgroup`, where `O ⊆ ℍ[ℚ, c₁, 0, c₃]` is an order (`IntOrder O`).

Gross's ternary lattice of `O` is
`S(O) = {2 x − trd(x) : x ∈ O} = (ℤ + 2 O) ∩ B⁰`.

* `QuatGlue.re_tau1_zero`: every `Q.τ₁ j` has trace zero (from `Q.det_ι_ne_zero`).
* `QuatGlue.qpolar_tau1`: `qpolar (Q.τ₁ i) (Q.τ₁ j) = Q.S₁ i j`.
* `QuatGlue.mem_span_tau1_iff_exists_two_mul_sub_trd`: **`S(O) = ⊕ ℤ (Q.τ₁ j)`**.
  The inclusion `S(O) ⊆ ⊕ ℤ τ₁` follows from `2x − trd(x) = uL x 1` and `Q.left`; equality follows
  from the Gram determinant `[ℤ · 1 ⊕ ℤ³ τ₁ : 2 O] = 2 = [ℤ · 1 + 2 O : 2 O]` via
  `MassFormula.relIndex_sq_mul_det`.
* `optEmbEquivTernSetOfFund` / `natCard_optEmb_eq_ncard_ternSet`: **for every negative fundamental
  discriminant `D`, `OptEmb O D ≃ ternSet Q.S₁ (-D)`**, hence
  `Nat.card (OptEmb O D) = (ternSet Q.S₁ (-D)).ncard`.
* `ClassList.intOrder`, `ClassList.ncard_norm_eq_r2`, and `ClassList.natCard_optEmb_eq_ncard_ternSet`:
  the uniform instantiations on any `MassFormula.ClassList p c₁ c₃ h`.

Classical (recalled): B. Gross, *Heights and the special values of L-series* (1987), §1;
J. Voight, *Quaternion Algebras*, §22.1. No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.Siegel.LatticeCholesky
open TauTrack.GrossZagier
open TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.TernarySplit.ThetaBrandt
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauCeti.QuadraticOrder

variable {c₁ c₃ : ℚ}

/-! ## Basic properties of `Q.τ₁` -/

section TauOne

variable {q : ℕ} (Q : QuatGlue q c₁ c₃)

/-- `y₀ τ₁ 0 + y₁ τ₁ 1 + y₂ τ₁ 2` for `y : Fin 3 → ℤ`. -/
def ofTau1 (y : Fin 3 → ℤ) : ℍ[ℚ, c₁, 0, c₃] :=
  (y 0 : ℚ) • Q.τ₁ 0 + (y 1 : ℚ) • Q.τ₁ 1 + (y 2 : ℚ) • Q.τ₁ 2

/-- `UL Q.b w = Q.n • ∑ (ιQ *ᵥ w)_r • τ₁ r` for rational `w : Fin 6 → ℚ`. -/
theorem UL_eq_rat (w : Fin 6 → ℚ) :
    UL Q.b w = Q.n • (((Q.ι.map (Int.cast : ℤ → ℚ) *ᵥ w) 0) • Q.τ₁ 0 +
      ((Q.ι.map (Int.cast : ℤ → ℚ) *ᵥ w) 1) • Q.τ₁ 1 +
      ((Q.ι.map (Int.cast : ℤ → ℚ) *ᵥ w) 2) • Q.τ₁ 2) := by
  simp only [UL, Q.left, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_six]
  module

/-- Every `UL Q.b w` has trace zero. -/
theorem re_UL (w : Fin 6 → ℚ) : (UL Q.b w).re = 0 := by
  simp only [UL, Fin.sum_univ_six, QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul,
    re_uL, smul_zero, add_zero]

/-- **Every basis vector `Q.τ₁ j` of Gross's lattice has trace zero.** -/
theorem re_tau1_zero (j : Fin 3) : (Q.τ₁ j).re = 0 := by
  set M : Matrix (Fin 6) (Fin 6) ℚ := Q.ι.map (Int.cast : ℤ → ℚ)
  have hdet : M.det ≠ 0 := by
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr Q.det_ι_ne_zero
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let j6 : Fin 6 := Fin.castAdd 3 j
  let w : Fin 6 → ℚ := M⁻¹ *ᵥ Pi.single j6 1
  have hMw : M *ᵥ w = Pi.single j6 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  have hUL := UL_eq_rat Q w
  rw [hMw] at hUL
  have hτ : UL Q.b w = Q.n • Q.τ₁ j := by
    rw [hUL]
    fin_cases j <;> simp [j6]
  have hre := congrArg QuaternionAlgebra.re hτ
  rw [re_UL, QuaternionAlgebra.re_smul, smul_eq_mul] at hre
  exact (mul_eq_zero.mp hre.symm).resolve_left Q.hn

/-- **The polar form of `qnrd` on `Q.τ₁` is `Q.S₁`.** -/
theorem qpolar_tau1 (i j : Fin 3) : qpolar (Q.τ₁ i) (Q.τ₁ j) = (Q.S₁ i j : ℚ) := by
  have hdiag0 : qnrd (Q.τ₁ 0) = (Q.S₁ 0 0 : ℚ) := by
    have h := Q.norm₁ 1 0 0
    simpa [TauTrack.Siegel.LatticeCholesky.tf] using h.symm
  have hdiag1 : qnrd (Q.τ₁ 1) = (Q.S₁ 1 1 : ℚ) := by
    have h := Q.norm₁ 0 1 0
    simpa [TauTrack.Siegel.LatticeCholesky.tf] using h.symm
  have hdiag2 : qnrd (Q.τ₁ 2) = (Q.S₁ 2 2 : ℚ) := by
    have h := Q.norm₁ 0 0 1
    simpa [TauTrack.Siegel.LatticeCholesky.tf] using h.symm
  have h01 : qpolar (Q.τ₁ 0) (Q.τ₁ 1) = (Q.S₁ 0 1 : ℚ) := by
    have h := Q.norm₁ 1 1 0
    have hs : Q.S₁ 1 0 = Q.S₁ 0 1 := Q.symm₁.apply 0 1
    simp only [TauTrack.Siegel.LatticeCholesky.tf, Int.cast_one, Int.cast_zero, one_smul,
      zero_smul, add_zero, mul_one, mul_zero, hs] at h
    rw [qnrd_add, hdiag0, hdiag1] at h
    push_cast at h
    linarith
  have h02 : qpolar (Q.τ₁ 0) (Q.τ₁ 2) = (Q.S₁ 0 2 : ℚ) := by
    have h := Q.norm₁ 1 0 1
    have hs : Q.S₁ 2 0 = Q.S₁ 0 2 := Q.symm₁.apply 0 2
    simp only [TauTrack.Siegel.LatticeCholesky.tf, Int.cast_one, Int.cast_zero, one_smul,
      zero_smul, add_zero, mul_one, mul_zero, hs] at h
    rw [qnrd_add, hdiag0, hdiag2] at h
    push_cast at h
    linarith
  have h12 : qpolar (Q.τ₁ 1) (Q.τ₁ 2) = (Q.S₁ 1 2 : ℚ) := by
    have h := Q.norm₁ 0 1 1
    have hs : Q.S₁ 2 1 = Q.S₁ 1 2 := Q.symm₁.apply 1 2
    simp only [TauTrack.Siegel.LatticeCholesky.tf, Int.cast_one, Int.cast_zero, one_smul,
      zero_smul, zero_add, mul_one, mul_zero, hs] at h
    rw [qnrd_add, hdiag1, hdiag2] at h
    push_cast at h
    linarith
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact (qpolar_self _).trans hdiag0
  · exact h01
  · exact h02
  · change qpolar (Q.τ₁ 1) (Q.τ₁ 0) = (Q.S₁ 1 0 : ℚ)
    rw [qpolar_comm, h01, ← Q.symm₁.apply 0 1]
  · exact (qpolar_self _).trans hdiag1
  · exact h12
  · change qpolar (Q.τ₁ 2) (Q.τ₁ 0) = (Q.S₁ 2 0 : ℚ)
    rw [qpolar_comm, h02, ← Q.symm₁.apply 0 2]
  · change qpolar (Q.τ₁ 2) (Q.τ₁ 1) = (Q.S₁ 2 1 : ℚ)
    rw [qpolar_comm, h12, ← Q.symm₁.apply 1 2]
  · exact (qpolar_self _).trans hdiag2

/-- The 4-vector `![1, Q.τ₁ 0, Q.τ₁ 1, Q.τ₁ 2]` spanning `ℤ · 1 ⊕ ⊕ ℤ Q.τ₁`. -/
def grossBasis : Fin 4 → ℍ[ℚ, c₁, 0, c₃] :=
  ![1, Q.τ₁ 0, Q.τ₁ 1, Q.τ₁ 2]

/-- **`det gramOf (grossBasis Q) = 4 q²`.** -/
theorem det_gramOf_grossBasis : (gramOf (grossBasis Q)).det = 4 * (q : ℚ) ^ 2 := by
  have h1τ : ∀ k : Fin 3, qpolar (1 : ℍ[ℚ, c₁, 0, c₃]) (Q.τ₁ k) = 0 := fun k ↦ by
    simp [qpolar, re_tau1_zero]
  have hτ1 : ∀ k : Fin 3, qpolar (Q.τ₁ k) (1 : ℍ[ℚ, c₁, 0, c₃]) = 0 := fun k ↦ by
    rw [qpolar_comm]; exact h1τ k
  have h00 : gramOf (grossBasis Q) 0 0 = 1 := by simp [gramOf, grossBasis, qpolar_self, qnrd]
  have h0s : ∀ k : Fin 3, gramOf (grossBasis Q) 0 k.succ = 0 := fun k ↦ by
    fin_cases k <;> simp [gramOf, grossBasis, h1τ]
  have hs0 : ∀ k : Fin 3, gramOf (grossBasis Q) k.succ 0 = 0 := fun k ↦ by
    fin_cases k <;> simp [gramOf, grossBasis, hτ1]
  have hsub : (gramOf (grossBasis Q)).submatrix Fin.succ Fin.succ =
      Q.S₁.map (Int.cast : ℤ → ℚ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gramOf, grossBasis, qpolar_tau1]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h00, Fin.val_zero, pow_zero, one_mul, one_mul]
  have hrest : ∑ i : Fin 3, (-1 : ℚ) ^ (i.succ : ℕ) * gramOf (grossBasis Q) 0 i.succ *
      ((gramOf (grossBasis Q)).submatrix Fin.succ i.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [h0s i, mul_zero, zero_mul]
  rw [hrest, add_zero]
  have h0above : (Fin.succAbove (0 : Fin 4)) = Fin.succ := by
    ext k; simp [Fin.succAbove]
  rw [h0above, hsub, ← Int.cast_det, Q.det₁]
  push_cast
  ring

/-- `ofCoord (grossBasis Q)` is injective (from `det gramOf (grossBasis Q) ≠ 0`). -/
theorem ofCoord_grossBasis_injective : Function.Injective (ofCoord (grossBasis Q)) := by
  intro x y hxy
  have hsub : ofCoord (grossBasis Q) (x - y) = 0 := by
    have hdiff : ofCoord (grossBasis Q) (x - y) =
        ofCoord (grossBasis Q) x - ofCoord (grossBasis Q) y := by
      simp only [ofCoord, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
    rw [hdiff, hxy, sub_self]
  have hzero : ∀ i : Fin 4, ((x - y) i : ℚ) = 0 := by
    have hmul : gramOf (grossBasis Q) *ᵥ (fun i ↦ ((x - y) i : ℚ)) = 0 := by
      ext j
      have h0 : qpolar (ofCoord (grossBasis Q) (x - y)) (grossBasis Q j) = 0 := by
        rw [hsub]; simp [qpolar]
      have hlin : qpolar (ofCoord (grossBasis Q) (x - y)) (grossBasis Q j) =
          (gramOf (grossBasis Q) *ᵥ (fun i ↦ ((x - y) i : ℚ))) j := by
        simp only [ofCoord, Matrix.mulVec, dotProduct, gramOf, Matrix.of_apply,
          qpolar_eq, Fin.sum_univ_four, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
          QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_smul,
          QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
          smul_eq_mul]
        ring
      rw [← hlin, h0]; rfl
    have hdet : (gramOf (grossBasis Q)).det ≠ 0 := by
      rw [det_gramOf_grossBasis]
      have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Q.hq.ne_zero
      positivity
    have hinv := congrArg ((gramOf (grossBasis Q))⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact fun i ↦ congrFun hinv i
  funext i
  have hi : ((x i - y i : ℤ) : ℚ) = 0 := by simpa using hzero i
  have hi' : x i - y i = 0 := by exact_mod_cast hi
  omega

/-- `ofTau1 Q` is injective. -/
theorem ofTau1_injective : Function.Injective (ofTau1 Q) := by
  intro y₁ y₂ h
  have h1 : ofCoord (grossBasis Q) ![0, y₁ 0, y₁ 1, y₁ 2] =
      ofCoord (grossBasis Q) ![0, y₂ 0, y₂ 1, y₂ 2] := by
    simpa [ofCoord, grossBasis, ofTau1, Fin.sum_univ_four] using h
  have h2 := ofCoord_grossBasis_injective Q h1
  funext i
  fin_cases i
  · exact congrFun h2 1
  · exact congrFun h2 2
  · exact congrFun h2 3

end TauOne

/-! ## Equality of Gross's lattice `S(O)` and `⊕ ℤ (Q.τ₁ j)` -/

section GrossLatticeEq

variable {q : ℕ} {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- For any `x ∈ O`, `2 x − trd(x) = uL x 1` lies in `⊕ ℤ (Q.τ₁ j)`. -/
theorem exists_ofTau1_eq_two_mul_sub_trd (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hO : IntOrder O) (x : O) :
    ∃ y : Fin 3 → ℤ,
      ofTau1 Q y = (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ x : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  have hxL : (x : ℍ[ℚ, c₁, 0, c₃]) ∈ latt Q.b := hQ ▸ x.2
  have h1L : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ latt Q.b := hQ ▸ O.one_mem
  obtain ⟨v, hv⟩ := hxL
  obtain ⟨w, hw⟩ := h1L
  let p : Fin 6 → ℤ := pluckerVec v w
  have hpQ : toQ p = pluckerVec (fun i ↦ (v i : ℚ)) (fun i ↦ (w i : ℚ)) := by
    funext k
    fin_cases k <;> simp [p, toQ, pluckerVec]
  have huL : uL (x : ℍ[ℚ, c₁, 0, c₃]) 1 =
      (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ x : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
    have htr : (trdZ x : ℚ) = 2 * (x : ℍ[ℚ, c₁, 0, c₃]).re := hO.trdZ_cast x
    rw [htr]
    ext
    · simp only [uL, star_one, mul_one, one_mul, QuaternionAlgebra.re_sub, QuaternionAlgebra.re_star,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.re_coe, smul_eq_mul]
      ring
    · simp only [uL, star_one, mul_one, one_mul, QuaternionAlgebra.imI_sub,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imI_coe,
        smul_eq_mul, sub_zero]
      ring
    · simp only [uL, star_one, mul_one, one_mul, QuaternionAlgebra.imJ_sub,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imJ_coe,
        smul_eq_mul, sub_zero]
      ring
    · simp only [uL, star_one, mul_one, one_mul, QuaternionAlgebra.imK_sub,
        QuaternionAlgebra.imK_star, QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_coe,
        smul_eq_mul, sub_zero]
      ring
  have hUL : UL Q.b (toQ p) = uL (x : ℍ[ℚ, c₁, 0, c₃]) 1 := by
    rw [hpQ, UL_pluckerVec]
    have hxv : combo Q.b (fun i ↦ (v i : ℚ)) = (x : ℍ[ℚ, c₁, 0, c₃]) := by
      simpa [combo, ofCoord] using hv
    have h1w : combo Q.b (fun i ↦ (w i : ℚ)) = 1 := by
      simpa [combo, ofCoord] using hw
    rw [hxv, h1w]
  refine ⟨fun r ↦ (Q.ι *ᵥ p) (Fin.castAdd 3 r), ?_⟩
  have hq := Q.UL_eq p
  rw [hn, one_smul, hUL, huL] at hq
  simpa [ofTau1, Fin.castAdd] using hq.symm

/-- **Main lattice identity**: for any `Q : QuatGlue q c₁ c₃` with `Q.n = 1` and `latt Q.b = O`,
`ℤ · 1 ⊕ ⊕ ℤ Q.τ₁ = ℤ · 1 ⊔ 2 • O`. -/
theorem latt_grossBasis_eq_zmultiples_sup_two_mul (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hO : IntOrder O) :
    latt (grossBasis Q) =
      AddSubgroup.zmultiples (1 : ℍ[ℚ, c₁, 0, c₃]) ⊔
        (latt Q.b).map (AddMonoidHom.mulRight (2 : ℍ[ℚ, c₁, 0, c₃])) := by
  set L2 : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
    (latt Q.b).map (AddMonoidHom.mulRight (2 : ℍ[ℚ, c₁, 0, c₃]))
  set H : AddSubgroup ℍ[ℚ, c₁, 0, c₃] := AddSubgroup.zmultiples (1 : ℍ[ℚ, c₁, 0, c₃]) ⊔ L2
  -- Step 1: `L2 ≤ latt (grossBasis Q)` and `1 ∈ latt (grossBasis Q)`, hence `H ≤ latt (grossBasis Q)`.
  have hmul2 : ∀ x : ℍ[ℚ, c₁, 0, c₃], x * (2 : ℍ[ℚ, c₁, 0, c₃]) = (2 : ℚ) • x := fun x ↦ by
    rw [show (2 : ℍ[ℚ, c₁, 0, c₃]) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one,
      ← two_smul ℚ x]
  have h1_mem : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ latt (grossBasis Q) := basis_mem_latt (grossBasis Q) 0
  have hL2_le : L2 ≤ latt (grossBasis Q) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxO : x ∈ O := by change x ∈ O.toAddSubgroup; rwa [← hQ]
    obtain ⟨y, hy⟩ := exists_ofTau1_eq_two_mul_sub_trd Q hn hQ hO ⟨x, hxO⟩
    refine ⟨![trdZ ⟨x, hxO⟩, y 0, y 1, y 2], ?_⟩
    have hsum : ofCoord (grossBasis Q) ![trdZ ⟨x, hxO⟩, y 0, y 1, y 2] =
        ((trdZ ⟨x, hxO⟩ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + ofTau1 Q y := by
      simp only [ofCoord, grossBasis, ofTau1, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      ext
      · simp; ring
      · simp
      · simp
      · simp
    change _ = x * (2 : ℍ[ℚ, c₁, 0, c₃])
    rw [hsum, hy, hmul2 x]
    abel
  have hH_le : H ≤ latt (grossBasis Q) :=
    sup_le ((AddSubgroup.zmultiples_le).mpr h1_mem) hL2_le
  -- Step 2: `[latt (grossBasis Q) : L2] = 2` via `relIndex_sq_mul_det`.
  have hL2_eq : L2 = latt (fun r ↦ Q.b r * (2 : ℍ[ℚ, c₁, 0, c₃])) :=
    (latt_mul_right Q.b 2).symm
  have hidx_L2 : L2.relIndex (latt (grossBasis Q)) = 2 := by
    have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Q.hq.ne_zero
    have hdet2 : (gramOf (fun r ↦ Q.b r * (2 : ℍ[ℚ, c₁, 0, c₃]))).det = 16 * (q : ℚ) ^ 2 := by
      rw [det_gramOf_mul_right, det_gramOf_glue, hn]
      have hqnrd2 : qnrd (2 : ℍ[ℚ, c₁, 0, c₃]) = 4 := by
        rw [show (2 : ℍ[ℚ, c₁, 0, c₃]) = (2 : ℚ) • (1 : ℍ[ℚ, c₁, 0, c₃]) by
          rw [two_smul, one_add_one_eq_two], qnrd_smul]
        simp [qnrd]; norm_num
      rw [hqnrd2]
      ring
    have hsq := relIndex_sq_mul_det (ofCoord_grossBasis_injective Q)
      (hL2_eq ▸ hL2_le) (by rw [hdet2]; positivity)
    rw [← hL2_eq, det_gramOf_grossBasis, hdet2] at hsq
    have h4 : (((L2.relIndex (latt (grossBasis Q)) : ℕ) : ℚ)) ^ 2 = (2 : ℚ) ^ 2 := by
      have h4q : (4 : ℚ) * (q : ℚ) ^ 2 ≠ 0 := by positivity
      apply mul_right_cancel₀ h4q
      linarith
    have h2q : ((L2.relIndex (latt (grossBasis Q)) : ℕ) : ℚ) = 2 :=
      (pow_left_inj₀ (Nat.cast_nonneg _) (by norm_num) two_ne_zero).mp h4
    exact_mod_cast h2q
  -- Step 3: `L2 < H ≤ latt (grossBasis Q)` and `[latt (grossBasis Q) : L2] = 2` forces `H = latt (grossBasis Q)`.
  have h1_not_L2 : (1 : ℍ[ℚ, c₁, 0, c₃]) ∉ L2 := by
    rintro ⟨x, hx, hx2⟩
    have hxO : x ∈ O := by change x ∈ O.toAddSubgroup; rwa [← hQ]
    have hhalf : x = ((1 / 2 : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      have h1 : (2 : ℚ) • x = 1 := (hmul2 x).symm.trans hx2
      have h2 := congrArg ((2 : ℚ)⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul] at h2
      rw [h2]; ext <;> simp
    rw [hhalf] at hxO
    obtain ⟨a, ha⟩ := (rat_mem_intOrder_iff hO (1 / 2)).mp hxO
    have h2a : (2 : ℤ) * a = 1 := by
      have : ((2 * a : ℤ) : ℚ) = 1 := by push_cast; linarith
      exact_mod_cast this
    omega
  have hL2_ne_H : L2 ≠ H := fun heq ↦
    h1_not_L2 (heq ▸ AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples (1 : ℍ[ℚ, c₁, 0, c₃])))
  have hmul := AddSubgroup.relIndex_mul_relIndex L2 H (latt (grossBasis Q)) le_sup_right hH_le
  rw [hidx_L2] at hmul
  have hidx_ne_one : L2.relIndex H ≠ 1 := by
    intro h1
    have hle := (AddSubgroup.relIndex_eq_one.mp h1)
    exact hL2_ne_H (le_antisymm le_sup_right hle)
  have hH_idx : H.relIndex (latt (grossBasis Q)) = 1 := by
    have hdvd : H.relIndex (latt (grossBasis Q)) ∣ 2 := ⟨L2.relIndex H, by linarith⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact h1
    · rw [h2] at hmul
      exact absurd (by omega : L2.relIndex H = 1) hidx_ne_one
  exact (le_antisymm hH_le (AddSubgroup.relIndex_eq_one.mp hH_idx)).symm

/-- **Gross's ternary lattice equals `⊕ ℤ Q.τ₁`**: for any `Q : QuatGlue q c₁ c₃` with `Q.n = 1`
and `latt Q.b = O`, every `ofTau1 Q y` is `2 x − trdZ x` for some `x ∈ O`, and conversely. -/
theorem mem_range_ofTau1_iff (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hO : IntOrder O) (δ : ℍ[ℚ, c₁, 0, c₃]) :
    (∃ y : Fin 3 → ℤ, ofTau1 Q y = δ) ↔
      ∃ x : O, (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ x : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = δ := by
  constructor
  · rintro ⟨y, rfl⟩
    have hmem : ofTau1 Q y ∈ latt (grossBasis Q) := by
      refine ⟨![0, y 0, y 1, y 2], ?_⟩
      simp [ofCoord, grossBasis, ofTau1, Fin.sum_univ_four]
    rw [latt_grossBasis_eq_zmultiples_sup_two_mul Q hn hQ hO, AddSubgroup.mem_sup] at hmem
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨x, hx, rfl⟩, heq⟩ := hmem
    have hxO : x ∈ O := by change x ∈ O.toAddSubgroup; rwa [← hQ]
    refine ⟨⟨x, hxO⟩, ?_⟩
    have h2x : x * (2 : ℍ[ℚ, c₁, 0, c₃]) = (2 : ℚ) • x := by
      rw [show (2 : ℍ[ℚ, c₁, 0, c₃]) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one,
        ← two_smul ℚ x]
    have ha1 : (a • (1 : ℍ[ℚ, c₁, 0, c₃])) = ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      ext <;> simp
    change ((a : ℤ) • (1 : ℍ[ℚ, c₁, 0, c₃])) + x * (2 : ℍ[ℚ, c₁, 0, c₃]) = ofTau1 Q y at heq
    rw [h2x, ha1] at heq
    have hre_tau : (ofTau1 Q y).re = 0 := by
      simp [ofTau1, re_tau1_zero]
    have hre := congrArg QuaternionAlgebra.re heq
    rw [hre_tau, QuaternionAlgebra.re_add, QuaternionAlgebra.re_coe,
      QuaternionAlgebra.re_smul, smul_eq_mul] at hre
    have htr : (trdZ ⟨x, hxO⟩ : ℚ) = 2 * x.re := hO.trdZ_cast ⟨x, hxO⟩
    have ha_eq : (a : ℚ) = -(trdZ ⟨x, hxO⟩ : ℚ) := by linarith
    rw [← heq, ha_eq]
    ext
    · simp; ring
    · simp
    · simp
    · simp
  · rintro ⟨x, rfl⟩
    exact exists_ofTau1_eq_two_mul_sub_trd Q hn hQ hO x

end GrossLatticeEq

/-! ## Bijection `OptEmb O D ≃ ternSet Q.S₁ (-D)` for fundamental `D < 0` -/

section FundamentalBijection

variable {q : ℕ} {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- **Bijection between `{x : O // trdZ x = d ∧ nrdZ x = (d² − d)/4}` and `ternSet Q.S₁ (-d)`**
for any negative discriminant `d` (`d % 4 = 0 ∨ d % 4 = 1`). -/
noncomputable def rootsEquivTernSet (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hO : IntOrder O)
    {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) :
    {x : O // trdZ x = d ∧ nrdZ x = (d ^ 2 - d) / 4} ≃ ternSet Q.S₁ (-d) := by
  have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, d = 4 * k ∨ d = 4 * k + 1 := ⟨d / 4, by omega⟩
    rcases hk with rfl | rfl
    · exact ⟨4 * k ^ 2 - k, by ring⟩
    · exact ⟨4 * k ^ 2 + k, by ring⟩
  let toFun : {x : O // trdZ x = d ∧ nrdZ x = (d ^ 2 - d) / 4} → ternSet Q.S₁ (-d) := fun x ↦
    have hex := exists_ofTau1_eq_two_mul_sub_trd Q hn hQ hO x.1
    let y := hex.choose
    have hy : ofTau1 Q y = (2 : ℚ) • (x.1 : ℍ[ℚ, c₁, 0, c₃]) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) :=
      hex.choose_spec.trans (by rw [x.2.1])
    have hnorm : tf Q.S₁ (y 0) (y 1) (y 2) = -d := by
      have hq : ((tf Q.S₁ (y 0) (y 1) (y 2) : ℤ) : ℚ) = ((-d : ℤ) : ℚ) := by
        rw [Q.norm₁, show (y 0 : ℚ) • Q.τ₁ 0 + (y 1 : ℚ) • Q.τ₁ 1 + (y 2 : ℚ) • Q.τ₁ 2 =
            ofTau1 Q y from rfl, hy]
        have h1 := nrd_two_mul_sub_trd (x.1 : ℍ[ℚ, c₁, 0, c₃])
        have htr : 2 * (x.1 : ℍ[ℚ, c₁, 0, c₃]).re = (d : ℚ) := by
          rw [← hO.trdZ_cast x.1, x.2.1]
        have hnr : qnrd (x.1 : ℍ[ℚ, c₁, 0, c₃]) = (((d ^ 2 - d) / 4 : ℤ) : ℚ) := by
          rw [← hO.nrdZ_cast x.1, x.2.2]
        rw [htr] at h1
        rw [← nrd_eq_qnrd, h1, nrd_eq_qnrd, hnr]
        have h4q : ((4 * ((d ^ 2 - d) / 4) : ℤ) : ℚ) = ((d ^ 2 - d : ℤ) : ℚ) := by
          exact_mod_cast Int.mul_ediv_cancel' hd4
        push_cast at h4q ⊢
        linarith
      exact_mod_cast hq
    ⟨(y 0, y 1, y 2), hnorm⟩
  let invFun : ternSet Q.S₁ (-d) → {x : O // trdZ x = d ∧ nrdZ x = (d ^ 2 - d) / 4} := fun t ↦
    let y : Fin 3 → ℤ := ![t.1.1, t.1.2.1, t.1.2.2]
    have hex := (mem_range_ofTau1_iff Q hn hQ hO (ofTau1 Q y)).mp ⟨y, rfl⟩
    let x₀ := hex.choose
    have hx₀ : (2 : ℚ) • (x₀ : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ x₀ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
        ofTau1 Q y := hex.choose_spec
    have hx₀_disc : elemDisc x₀ = d := by
      have hq : ((elemDisc x₀ : ℤ) : ℚ) = (d : ℚ) := by
        have h1 := nrd_two_mul_sub_trd (x₀ : ℍ[ℚ, c₁, 0, c₃])
        rw [← hO.trdZ_cast x₀] at h1
        have h2 : qnrd (ofTau1 Q y) = (-d : ℚ) := by
          have hnorm : (tf Q.S₁ (y 0) (y 1) (y 2) : ℚ) = qnrd (ofTau1 Q y) := Q.norm₁ _ _ _
          rw [← hnorm]
          have ht : tf Q.S₁ (y 0) (y 1) (y 2) = -d := t.2
          exact_mod_cast ht
        rw [← hx₀, ← nrd_eq_qnrd, h1, nrd_eq_qnrd, ← hO.nrdZ_cast x₀] at h2
        simp only [elemDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
        linarith
      exact_mod_cast hq
    have h2dvd : (2 : ℤ) ∣ d - trdZ x₀ := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, trdZ x₀ = 2 * k ∨ trdZ x₀ = 2 * k + 1 := ⟨trdZ x₀ / 2, by omega⟩
      have hdisc : trdZ x₀ ^ 2 - 4 * nrdZ x₀ = d := hx₀_disc
      rcases hk with h | h <;> rw [h] at hdisc ⊢
      · exact ⟨2 * k ^ 2 - k - 2 * nrdZ x₀, by linarith⟩
      · exact ⟨2 * k ^ 2 + k - 2 * nrdZ x₀, by linarith⟩
    let k : ℤ := (d - trdZ x₀) / 2
    let x : O := x₀ + (k : O)
    have htr : trdZ x = d := by
      rw [trdZ_add_intCast hO, Int.mul_ediv_cancel' h2dvd]; ring
    have hnr : nrdZ x = (d ^ 2 - d) / 4 := by
      have hdisc : elemDisc x = d := by rw [elemDisc_add_intCast hO, hx₀_disc]
      have h1 : d ^ 2 - 4 * nrdZ x = d := by
        calc d ^ 2 - 4 * nrdZ x = trdZ x ^ 2 - 4 * nrdZ x := by rw [htr]
          _ = elemDisc x := rfl
          _ = d := hdisc
      have h2 : 4 * nrdZ x = 4 * ((d ^ 2 - d) / 4) := by
        rw [Int.mul_ediv_cancel' hd4]; linarith
      omega
    ⟨x, htr, hnr⟩
  have hinv_delta : ∀ t : ternSet Q.S₁ (-d),
      (2 : ℚ) • ((invFun t).1 : ℍ[ℚ, c₁, 0, c₃]) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
        ofTau1 Q ![t.1.1, t.1.2.1, t.1.2.2] := by
    intro t
    dsimp only [invFun]
    set y : Fin 3 → ℤ := ![t.1.1, t.1.2.1, t.1.2.2]
    set hex := (mem_range_ofTau1_iff Q hn hQ hO (ofTau1 Q y)).mp ⟨y, rfl⟩
    set x₀ := hex.choose
    have hx₀ := hex.choose_spec
    have h2k : (2 : ℚ) * (((d - trdZ x₀) / 2 : ℤ) : ℚ) = (d : ℚ) - (trdZ x₀ : ℚ) := by
      have h2dvd : (2 : ℤ) ∣ d - trdZ x₀ := by
        have hx₀_disc : elemDisc x₀ = d := by
          have hq : ((elemDisc x₀ : ℤ) : ℚ) = (d : ℚ) := by
            have h1 := nrd_two_mul_sub_trd (x₀ : ℍ[ℚ, c₁, 0, c₃])
            rw [← hO.trdZ_cast x₀] at h1
            have h2 : qnrd (ofTau1 Q y) = (-d : ℚ) := by
              have hnorm : (tf Q.S₁ (y 0) (y 1) (y 2) : ℚ) = qnrd (ofTau1 Q y) := Q.norm₁ _ _ _
              rw [← hnorm]; exact_mod_cast (show tf Q.S₁ (y 0) (y 1) (y 2) = -d from t.2)
            rw [← hx₀, ← nrd_eq_qnrd, h1, nrd_eq_qnrd, ← hO.nrdZ_cast x₀] at h2
            simp only [elemDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
            linarith
          exact_mod_cast hq
        obtain ⟨k, hk⟩ : ∃ k : ℤ, trdZ x₀ = 2 * k ∨ trdZ x₀ = 2 * k + 1 := ⟨trdZ x₀ / 2, by omega⟩
        have hdisc : trdZ x₀ ^ 2 - 4 * nrdZ x₀ = d := hx₀_disc
        rcases hk with h | h <;> rw [h] at hdisc ⊢
        · exact ⟨2 * k ^ 2 - k - 2 * nrdZ x₀, by linarith⟩
        · exact ⟨2 * k ^ 2 + k - 2 * nrdZ x₀, by linarith⟩
      exact_mod_cast Int.mul_ediv_cancel' h2dvd
    have hk_coe : ((((d - trdZ x₀) / 2 : ℤ) : O) : ℍ[ℚ, c₁, 0, c₃]) =
        ((((d - trdZ x₀) / 2 : ℤ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [MassFormula.Residue.coe_intCast]
    rw [Subring.coe_add, hk_coe, smul_add, ← hx₀]
    ext
    · simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul,
        QuaternionAlgebra.re_coe, smul_eq_mul]
      linarith
    · simp only [QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imI_coe, smul_eq_mul, mul_zero, add_zero, sub_zero]; rfl
    · simp only [QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul,
        QuaternionAlgebra.imJ_coe, smul_eq_mul, mul_zero, add_zero, sub_zero]; rfl
    · simp only [QuaternionAlgebra.imK_sub, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul,
        QuaternionAlgebra.imK_coe, smul_eq_mul, mul_zero, add_zero, sub_zero]; rfl
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    have h1 := hinv_delta (toFun x)
    have h2 : ofTau1 Q ![(toFun x).1.1, (toFun x).1.2.1, (toFun x).1.2.2] =
        (2 : ℚ) • (x.1 : ℍ[ℚ, c₁, 0, c₃]) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      dsimp only [toFun]
      have hx_spec := (exists_ofTau1_eq_two_mul_sub_trd Q hn hQ hO x.1).choose_spec.trans
        (show (2 : ℚ) • (x.1 : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ x.1 : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (2 : ℚ) • (x.1 : ℍ[ℚ, c₁, 0, c₃]) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) by rw [x.2.1])
      simpa [ofTau1] using hx_spec
    have h3 : (2 : ℚ) • ((invFun (toFun x)).1 : ℍ[ℚ, c₁, 0, c₃]) =
        (2 : ℚ) • (x.1 : ℍ[ℚ, c₁, 0, c₃]) := sub_left_inj.mp (h1.trans h2)
    have h4 := congrArg ((2 : ℚ)⁻¹ • ·) h3
    simpa [smul_smul] using h4
  · intro t
    apply Subtype.ext
    have h1 : ofTau1 Q ![(toFun (invFun t)).1.1, (toFun (invFun t)).1.2.1,
        (toFun (invFun t)).1.2.2] = ofTau1 Q ![t.1.1, t.1.2.1, t.1.2.2] := by
      have hspec := (exists_ofTau1_eq_two_mul_sub_trd Q hn hQ hO (invFun t).1).choose_spec.trans
        (show (2 : ℚ) • ((invFun t).1 : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ (invFun t).1 : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (2 : ℚ) • ((invFun t).1 : ℍ[ℚ, c₁, 0, c₃]) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) by rw [(invFun t).2.1])
      calc ofTau1 Q ![(toFun (invFun t)).1.1, (toFun (invFun t)).1.2.1, (toFun (invFun t)).1.2.2]
          = ofTau1 Q (exists_ofTau1_eq_two_mul_sub_trd Q hn hQ hO (invFun t).1).choose := by
            simp [toFun, ofTau1]
        _ = (2 : ℚ) • ((invFun t).1 : ℍ[ℚ, c₁, 0, c₃]) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := hspec
        _ = ofTau1 Q ![t.1.1, t.1.2.1, t.1.2.2] := hinv_delta t
    have h2 := ofTau1_injective Q h1
    rcases t with ⟨⟨a, b, c⟩, _⟩
    exact Prod.ext (congrFun h2 0) (Prod.ext (congrFun h2 1) (congrFun h2 2))

/-- **Bijection `OptEmb O D ≃ ternSet Q.S₁ (-D)` for every negative fundamental discriminant `D`.** -/
noncomputable def optEmbEquivTernSetOfFund (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hO : IntOrder O)
    {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) :
    OptEmb O D hD_fund.emod_four_eq_zero_or_one ≃ ternSet Q.S₁ (-D) :=
  (optEmbEquivRootsOfFund hO hD_neg hD_fund).trans
    (rootsEquivTernSet Q hn hQ hO hD_fund.emod_four_eq_zero_or_one)

/-- **Cardinality identity for fundamental `D < 0`**:
`Nat.card (OptEmb O D) = (ternSet Q.S₁ (-D)).ncard`. -/
theorem natCard_optEmb_eq_ncard_ternSet (Q : QuatGlue q c₁ c₃) (hn : Q.n = 1)
    (hQ : latt Q.b = O.toAddSubgroup) (hO : IntOrder O)
    {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) :
    Nat.card (OptEmb O D hD_fund.emod_four_eq_zero_or_one) = (ternSet Q.S₁ (-D)).ncard := by
  rw [Nat.card_congr (optEmbEquivTernSetOfFund Q hn hQ hO hD_neg hD_fund), Nat.card_coe_set_eq]

end FundamentalBijection

/-! ## Uniform bridges on `MassFormula.ClassList` -/

section ClassListBridges

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- Every order `C.O i` in a `ClassList` is an `IntOrder`. -/
theorem classList_intOrder (i : Fin h) : IntOrder (C.O i) :=
  intOrder_of_glue (C.glue i i) (C.n_glue_diag i) (C.latt_glue_diag i) (C.star_mem i)

/-- Every norm shell `{x : C.O i | nrdZ x = m}` is finite. -/
theorem classList_finite_norm_shell (i : Fin h) (m : ℕ) :
    {x : C.O i | nrdZ x = (m : ℤ)}.Finite := by
  have hfin := finite_shell_glue (C.glue i i) (m : ℚ)
  let e : C.O i ≃ latt (C.glue i i).b :=
    { toFun := fun x ↦ ⟨x.1, by rw [C.latt_glue_diag i]; exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by change x.1 ∈ (C.O i).toAddSubgroup; rw [← C.latt_glue_diag i]; exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine (hfin.preimage e.injective.injOn).subset ?_
  intro x hx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
  have hnr := (classList_intOrder C i).nrdZ_cast x
  rw [← nrd_eq_qnrd, hx] at hnr
  exact hnr.symm

/-- **The representation number `r2 (C.glue i i).L m` counts elements of `C.O i` of norm `m`.** -/
theorem classList_ncard_norm_eq_r2 (i : Fin h) (m : ℕ) :
    {x : C.O i | nrdZ x = (m : ℤ)}.ncard = r2 (C.glue i i).L m := by
  rw [r2, (C.glue i i).rep_eq_ncard m, C.n_glue_diag i, mul_one]
  let e : {x : C.O i // nrdZ x = (m : ℤ)} ≃
      {x : latt (C.glue i i).b // nrd (x : ℍ[ℚ, c₁, 0, c₃]) = (m : ℚ)} :=
    { toFun := fun x ↦ ⟨⟨x.1.1, by rw [C.latt_glue_diag i]; exact x.1.2⟩, by
        have hnr := (classList_intOrder C i).nrdZ_cast x.1
        rw [← nrd_eq_qnrd, x.2] at hnr
        exact hnr.symm⟩
      invFun := fun x ↦ ⟨⟨x.1.1, by change x.1.1 ∈ (C.O i).toAddSubgroup; rw [← C.latt_glue_diag i]; exact x.1.2⟩, by
        have hnr := (classList_intOrder C i).nrdZ_cast
          ⟨x.1.1, by change x.1.1 ∈ (C.O i).toAddSubgroup; rw [← C.latt_glue_diag i]; exact x.1.2⟩
        rw [← nrd_eq_qnrd, x.2] at hnr
        exact_mod_cast hnr⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

/-- **Optimal embeddings into `C.O i` match Gross's ternary lattice count `ternSet (C.glue i i).S₁ (-D)`**
for every negative fundamental discriminant `D`. -/
theorem classList_natCard_optEmb_eq_ncard_ternSet (i : Fin h)
    {D : ℤ} (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) :
    Nat.card (OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one) =
      (ternSet (C.glue i i).S₁ (-D)).ncard :=
  natCard_optEmb_eq_ncard_ternSet (C.glue i i) (C.n_glue_diag i) (C.latt_glue_diag i)
    (classList_intOrder C i) hD_neg hD_fund

end ClassListBridges

end TauTrack.Corners.Embeddings
