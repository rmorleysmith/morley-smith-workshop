/-
PARKED 4 Dec 2026 (owner: no deeper into the Leech lattice). Not built: this file lies outside the
TauTrack globs. Part 1 was never checked; parts 2–5 are drafts. Plan and status: docs/CS-FRAMES.md §11.21.
-/

import TauTrack.Hub.LeechGolay
import TauTrack.Hub.K12ThetaConst
import TauTrack.Hub.ThetaLanden

/-!
# The Gaussian Leech theta constants

DOCS
-/

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.LeechTheta

open Complex Matrix TauCeti.BinaryGolay
open TauTrack.Hub.LeechFrame TauTrack.Hub.LeechGolay TauTrack.Hub.ThetaPoisson
open TauTrack.Hub.ThetaLanden (halfTheta halfTerm summable_gauss summable_norm_halfTerm
  halfTheta_one_one halfTheta_one_zero_eq theta_three_pow_four halfTheta_zero_one_pos
  norm_negOnePow_mul)
open TauTrack.Hub.K12ThetaConst (castR castR_mul castR_transpose castR_zsmul castR_add castR_one
  castR_dot_mulVec poissonConst_inv_ne_zero)
open TauTrack.Hub.K12Theta (dotProduct_mulVec_eq_of_add_transpose negOnePow_finsetSum)
open scoped Real ComplexConjugate

/-! ## Parity -/

theorem negOnePow_eq_of_cast {a b : ℤ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    a.negOnePow = b.negOnePow := by
  rw [Int.negOnePow_eq_iff, Int.even_iff_two_dvd]
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub b a 2).mp h.symm
  exact_mod_cast this

/-- A quadratic form mod `2` is the linear form of its diagonal, given a certificate
`U + Uᵀ = (2B + diag d) + (2B + diag d)ᵀ`. -/
theorem quad_cast_zmod {n : Type*} [Fintype n] [DecidableEq n] {U B : Matrix n n ℤ} {d : n → ℤ}
    (h : U + Uᵀ = ((2 : ℤ) • B + diagonal d) + ((2 : ℤ) • B + diagonal d)ᵀ) (l : n → ℤ) :
    ((l ⬝ᵥ (U *ᵥ l) : ℤ) : ZMod 2) = ((d ⬝ᵥ l : ℤ) : ZMod 2) := by
  rw [dotProduct_mulVec_eq_of_add_transpose h]
  simp only [add_mulVec, dotProduct_add, smul_mulVec_assoc, dotProduct_smul, mulVec_diagonal,
    smul_eq_mul, Int.cast_add, Int.cast_mul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, zero_add]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := ZMod.pow_card (p := 2) (l i : ZMod 2)
  rw [sq] at this
  rw [← mul_assoc, mul_comm ((l i : ℤ) : ZMod 2), mul_assoc, this]

theorem dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ)
    (x : n → ℤ) (y : m → ℤ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose]

/-! ## The signed theta sum -/

/-- The sign `λ'·λ'' + m'·λ'' + m''·λ'`. -/
def leechSign (m l : Fin 12 ⊕ Fin 12 → ℤ) : ℤ := l ⬝ᵥ (leechJ *ᵥ l) + m ⬝ᵥ (leechSwap *ᵥ l)

/-- The term `(−1)^{λ'·λ'' + m'·λ'' + m''·λ'} e^{−(π/2) λᵀ G λ}`. -/
noncomputable def leechTerm (m l : Fin 12 ⊕ Fin 12 → ℤ) : ℝ :=
  (((leechSign m l).negOnePow : ℤ) : ℝ) *
    Real.exp (-(π / 2) * ((l ⬝ᵥ (leechFrame *ᵥ l) : ℤ) : ℝ))

/-- **The signed theta sum of the Gaussian Leech frame** at the characteristic `m`. -/
noncomputable def leechSum (m : Fin 12 ⊕ Fin 12 → ℤ) : ℝ := ∑' l, leechTerm m l

/-! ## Summability -/

theorem leechR_dot_self (l : Fin 12 ⊕ Fin 12 → ℤ) :
    (leechR *ᵥ l) ⬝ᵥ (leechR *ᵥ l) = 8 * (l ⬝ᵥ (leechFrame *ᵥ l)) := by
  rw [dotProduct_mulVec_left, mulVec_mulVec, leechR_gram, smul_mulVec_assoc, dotProduct_smul,
    smul_eq_mul]

theorem leechR_mulVec_injective : Function.Injective (leechR *ᵥ ·) := by
  intro a b h
  have h' := congrArg (leechM8 *ᵥ ·) h
  simp only [mulVec_mulVec, leechM8_mul_R, smul_mulVec_assoc, one_mulVec] at h'
  exact smul_right_injective _ (by norm_num : (8 : ℤ) ≠ 0) h'

theorem summable_leechGauss :
    Summable fun l : Fin 12 ⊕ Fin 12 → ℤ =>
      Real.exp (-(π / 2) * ((l ⬝ᵥ (leechFrame *ᵥ l) : ℤ) : ℝ)) := by
  have hG := TauCeti.summable_norm_prod_of_summable_norm
    (f := fun (_ : Fin 24) (n : ℤ) => Real.exp (-π * (1 / 16) * ((n : ℝ) + 0) ^ 2))
    (fun _ => (summable_gauss (by norm_num) 0).congr fun n =>
      (Real.norm_of_nonneg (Real.exp_pos _).le).symm)
  refine ((hG.of_norm).comp_injective leechR_mulVec_injective).congr fun l => ?_
  simp only [Function.comp_apply, add_zero, ← Real.exp_sum]
  congr 1
  have h := congrArg (fun z : ℤ => (z : ℝ)) (leechR_dot_self l)
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at h
  rw [← Finset.mul_sum]
  simp only [sq]
  rw [h]
  ring

theorem summable_leechTerm (m : Fin 12 ⊕ Fin 12 → ℤ) : Summable (leechTerm m) :=
  (summable_leechGauss.congr fun l => by
    rw [leechTerm, norm_negOnePow_mul, Real.norm_of_nonneg (Real.exp_pos _).le]).of_norm

/-! ## The involution -/

theorem leechSwap_transpose : leechSwapᵀ = leechSwap := by decide +kernel

theorem leechSign_T_cast (m w : Fin 12 ⊕ Fin 12 → ℤ)
    (hw : leechDU + leechTᵀ *ᵥ (leechSwap *ᵥ m) - leechSwap *ᵥ m - leechRow = (2 : ℤ) • w)
    (l : Fin 12 ⊕ Fin 12 → ℤ) :
    ((leechSign m (leechT *ᵥ l) : ℤ) : ZMod 2) = ((leechRow ⬝ᵥ l + leechSign m l : ℤ) : ZMod 2) := by
  have hq := quad_cast_zmod leechT_cert l
  have hid : leechSign m (leechT *ᵥ l) = leechSign m l +
      l ⬝ᵥ ((leechTᵀ * leechJ * leechT - leechJ) *ᵥ l) +
      (leechTᵀ *ᵥ (leechSwap *ᵥ m) - leechSwap *ᵥ m) ⬝ᵥ l := by
    simp only [leechSign, sub_mulVec, dotProduct_sub, sub_dotProduct, ← mulVec_mulVec]
    rw [dotProduct_mulVec_left leechT l, dotProduct_comm m, dotProduct_mulVec_left leechSwap (leechT *ᵥ l),
      dotProduct_mulVec_left leechT l, leechSwap_transpose, dotProduct_comm (leechSwap *ᵥ m) l,
      dotProduct_comm (leechTᵀ *ᵥ (leechSwap *ᵥ m)) l, dotProduct_comm m (leechSwap *ᵥ l),
      dotProduct_mulVec_left leechSwap l m, leechSwap_transpose, dotProduct_comm (leechSwap *ᵥ m) l]
    ring
  have hlin : leechTᵀ *ᵥ (leechSwap *ᵥ m) - leechSwap *ᵥ m = (2 : ℤ) • w - leechDU + leechRow := by
    rw [← hw]; abel
  rw [hid, hlin]
  push_cast
  rw [hq]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, Int.cast_add,
    Int.cast_sub, Int.cast_mul]
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
  rw [h2]
  ring

theorem leechTerm_T (m w : Fin 12 ⊕ Fin 12 → ℤ)
    (hw : leechDU + leechTᵀ *ᵥ (leechSwap *ᵥ m) - leechSwap *ᵥ m - leechRow = (2 : ℤ) • w)
    (l : Fin 12 ⊕ Fin 12 → ℤ) :
    leechTerm m (leechT *ᵥ l) = (((leechRow ⬝ᵥ l).negOnePow : ℤ) : ℝ) * leechTerm m l := by
  have hG : (leechT *ᵥ l) ⬝ᵥ (leechFrame *ᵥ (leechT *ᵥ l)) = l ⬝ᵥ (leechFrame *ᵥ l) := by
    rw [dotProduct_mulVec_left, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, leechT_gram]
  rw [leechTerm, leechTerm, hG, negOnePow_eq_of_cast (leechSign_T_cast m w hw l), Int.negOnePow_add]
  push_cast
  ring

/-- `λ ↦ T λ` as an equivalence. -/
def leechTEquiv : (Fin 12 ⊕ Fin 12 → ℤ) ≃ (Fin 12 ⊕ Fin 12 → ℤ) where
  toFun l := leechT *ᵥ l
  invFun l := leechT *ᵥ l
  left_inv l := by simp only [mulVec_mulVec, leechT_mul_self, one_mulVec]
  right_inv l := by simp only [mulVec_mulVec, leechT_mul_self, one_mulVec]

/-- **The odd half vanishes**: only `λ` with `r·λ` even contribute. -/
theorem leechSum_eq_even (m w : Fin 12 ⊕ Fin 12 → ℤ)
    (hw : leechDU + leechTᵀ *ᵥ (leechSwap *ᵥ m) - leechSwap *ᵥ m - leechRow = (2 : ℤ) • w) :
    leechSum m = ∑' l, if Even (leechRow ⬝ᵥ l) then leechTerm m l else 0 := by
  have hs := summable_leechTerm m
  have hs' : Summable fun l => (((leechRow ⬝ᵥ l).negOnePow : ℤ) : ℝ) * leechTerm m l :=
    (hs.norm.congr fun l => (norm_negOnePow_mul _ _).symm).of_norm
  have h1 : leechSum m = ∑' l, (((leechRow ⬝ᵥ l).negOnePow : ℤ) : ℝ) * leechTerm m l := by
    rw [leechSum, ← leechTEquiv.tsum_eq]
    exact tsum_congr fun l => leechTerm_T m w hw l
  have h2 : 2 * leechSum m = ∑' l, 2 * (if Even (leechRow ⬝ᵥ l) then leechTerm m l else 0) := by
    calc 2 * leechSum m = leechSum m + leechSum m := two_mul _
      _ = ∑' l, (leechTerm m l + (((leechRow ⬝ᵥ l).negOnePow : ℤ) : ℝ) * leechTerm m l) := by
          rw [hs.tsum_add hs', ← h1, leechSum]
      _ = _ := tsum_congr fun l => by
          by_cases he : Even (leechRow ⬝ᵥ l)
          · rw [if_pos he, Int.negOnePow_even _ he]; push_cast; ring
          · rw [if_neg he, Int.negOnePow_odd _ (Int.not_even_iff_odd.mp he)]; push_cast; ring
  rw [tsum_mul_left] at h2
  linarith

/-! ## Golay coordinates -/

/-- `y/2` for `y = R λ`. -/
def leechHalf (l : Fin 12 ⊕ Fin 12 → ℤ) : Fin 24 → ℤ := fun i => (leechR *ᵥ l) i / 2

/-- The Golay word `y/2 mod 2`. -/
def leechWord (l : Fin 12 ⊕ Fin 12 → ℤ) : Fin 24 → ZMod 2 := fun i => ((leechHalf l i : ℤ) : ZMod 2)

/-- The message of the Golay word: its first twelve coordinates. -/
def leechMsg (l : Fin 12 ⊕ Fin 12 → ℤ) : Fin 12 → ZMod 2 := fun i => leechWord l (Fin.castAdd 12 i)

theorem cast_eq_of_emod {a b : ℤ} (h : (a - b) % 2 = 0) : (a : ZMod 2) = (b : ZMod 2) := by
  rw [ZMod.intCast_eq_intCast_iff']
  push_cast
  omega

theorem leechR_mulVec_cast (l : Fin 12 ⊕ Fin 12 → ℤ) (i : Fin 24) :
    (((leechR *ᵥ l) i : ℤ) : ZMod 2) = ((leechRow ⬝ᵥ l : ℤ) : ZMod 2) := by
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [cast_eq_of_emod (leechR_row i b)]

theorem leechR_mulVec_eq (l : Fin 12 ⊕ Fin 12 → ℤ) (he : Even (leechRow ⬝ᵥ l)) (i : Fin 24) :
    (leechR *ᵥ l) i = 2 * leechHalf l i := by
  have h : (((leechR *ᵥ l) i : ℤ) : ZMod 2) = 0 := by
    rw [leechR_mulVec_cast, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast he.two_dvd)]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  rw [leechHalf, Int.mul_ediv_cancel' (by exact_mod_cast this)]

theorem generator_eq_map : generator = leechGenZ.map (Int.cast : ℤ → ZMod 2) := by
  ext i j
  simp [leechGenZ, ZMod.natCast_val]

theorem leechWord_mem (l : Fin 12 ⊕ Fin 12 → ℤ) (he : Even (leechRow ⬝ᵥ l)) : leechWord l ∈ code := by
  rw [← checkedBy_generator, Matrix.mem_checkedBy_iff]
  funext i
  have hmap := (Int.castRingHom (ZMod 2)).map_mulVec leechGenZ (leechHalf l) i
  simp only [eq_intCast, Int.cast_id] at hmap
  rw [Pi.zero_apply, generator_eq_map]
  change (leechGenZ.map (Int.castRingHom (ZMod 2)) *ᵥ (Int.castRingHom (ZMod 2) ∘ leechHalf l)) i = 0
  rw [← (Int.castRingHom (ZMod 2)).map_mulVec, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h4 : (4 : ℤ) ∣ ((leechGenZ * leechR) *ᵥ l) i :=
    Finset.dvd_sum fun b _ => Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero (leechGenZ_mul_R i b)) _
  have h2 : ((leechGenZ * leechR) *ᵥ l) i = 2 * (leechGenZ *ᵥ leechHalf l) i := by
    rw [← mulVec_mulVec]
    have : leechR *ᵥ l = (2 : ℤ) • leechHalf l := funext fun j => by
      rw [leechR_mulVec_eq l he j, Pi.smul_apply, smul_eq_mul]
    rw [this, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [h2] at h4
  push_cast
  omega

theorem leechWord_eq (l : Fin 12 ⊕ Fin 12 → ℤ) (he : Even (leechRow ⬝ᵥ l)) :
    leechWord l = leechMsg l ᵥ* generator := by
  obtain ⟨a, ha⟩ := mem_code_iff.mp (leechWord_mem l he)
  have hmsg : a = leechMsg l := funext fun i => by rw [leechMsg, ← ha, Fin.append_left]
  rw [vecMul_generator, ← hmsg, ha]

end TauTrack.Hub.LeechTheta

-- ===== draft part 2 =====

/-! ## The lift of a codeword and an even vector -/

/-- `λ = M₈ (2ĉ + 4v) / 8`, the frame vector with Golay coordinates `y = 2ĉ + 4v`. -/
def leechLam (c : Fin 24 → ZMod 2) (v : Fin 24 → ℤ) : Fin 12 ⊕ Fin 12 → ℤ :=
  fun b => (leechM8 *ᵥ ((2 : ℤ) • golayLift c + (4 : ℤ) • v)) b / 8

theorem golayLift_cast (c : Fin 24 → ZMod 2) (j : Fin 24) :
    ((golayLift c j : ℤ) : ZMod 2) = c j := by
  simp [golayLift]

theorem sum_golayLift (c : Fin 24 → ZMod 2) : ∑ j, golayLift c j = (hammingNorm c : ℤ) := by
  rw [hammingNorm, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [golayLift]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c j) with h | h <;> rw [h] <;> decide

theorem mem_code_vecMul (a : Fin 12 → ZMod 2) : a ᵥ* generator ∈ code :=
  mem_code_iff.mpr ⟨a, (vecMul_generator a).symm⟩

theorem four_dvd_sum_golayLift (a : Fin 12 → ZMod 2) :
    (4 : ℤ) ∣ ∑ j, golayLift (a ᵥ* generator) j := by
  rw [sum_golayLift]
  exact_mod_cast isDoublyEven_code _ (mem_code_vecMul a)

theorem generator_mulVec_code (a : Fin 12 → ZMod 2) : generator *ᵥ (a ᵥ* generator) = 0 := by
  rw [← vecMul_transpose, vecMul_vecMul, generator_mul_transpose_eq_zero, vecMul_zero]

theorem cast_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (x : n → ℤ) (i : m) :
    (((A *ᵥ x) i : ℤ) : ZMod 2) = (A.map (Int.cast : ℤ → ZMod 2) *ᵥ fun j => (x j : ZMod 2)) i := by
  simp [mulVec, dotProduct]

theorem castLift_eq (c : Fin 24 → ZMod 2) : (fun j => ((golayLift c j : ℤ) : ZMod 2)) = c :=
  funext (golayLift_cast c)

theorem leechX_mulVec_even (a : Fin 12 → ZMod 2) (b : Fin 12 ⊕ Fin 12) :
    (2 : ℤ) ∣ (leechX *ᵥ golayLift (a ᵥ* generator)) b := by
  have h : (((leechX *ᵥ golayLift (a ᵥ* generator)) b : ℤ) : ZMod 2) = 0 := by
    rw [cast_mulVec, leechX_mod_two, castLift_eq, ← mulVec_mulVec, generator_mulVec_code, mulVec_zero]
    rfl
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h

theorem leechM8_mulVec_apply (y : Fin 24 → ℤ) (b : Fin 12 ⊕ Fin 12) :
    (leechM8 *ᵥ y) b = leechMv b * ∑ j, y j + 2 * (leechX *ᵥ y) b := by
  rw [leechM8_eq]
  simp [add_mulVec, mulVec, dotProduct, Finset.mul_sum]

theorem leechM8_dvd (a : Fin 12 → ZMod 2) (v : Fin 24 → ℤ) (hv : Even (∑ j, v j))
    (b : Fin 12 ⊕ Fin 12) :
    (8 : ℤ) ∣ (leechM8 *ᵥ ((2 : ℤ) • golayLift (a ᵥ* generator) + (4 : ℤ) • v)) b := by
  rw [leechM8_mulVec_apply, mulVec_add, mulVec_smul, mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨k, hk⟩ := hv
  obtain ⟨q, hq⟩ := four_dvd_sum_golayLift a
  obtain ⟨t, ht⟩ := leechX_mulVec_even a b
  rw [hk, hq, ht]
  exact ⟨leechMv b * (q + k) + t + (leechX *ᵥ v) b, by ring⟩

theorem leechR_lam (a : Fin 12 → ZMod 2) (v : Fin 24 → ℤ) (hv : Even (∑ j, v j)) :
    leechR *ᵥ leechLam (a ᵥ* generator) v = (2 : ℤ) • golayLift (a ᵥ* generator) + (4 : ℤ) • v := by
  have h8 : (8 : ℤ) • leechLam (a ᵥ* generator) v =
      leechM8 *ᵥ ((2 : ℤ) • golayLift (a ᵥ* generator) + (4 : ℤ) • v) := funext fun b => by
    rw [Pi.smul_apply, smul_eq_mul, leechLam, Int.mul_ediv_cancel' (leechM8_dvd a v hv b)]
  refine smul_right_injective _ (by norm_num : (8 : ℤ) ≠ 0) ?_
  change (8 : ℤ) • (leechR *ᵥ leechLam (a ᵥ* generator) v) = (8 : ℤ) • _
  rw [← mulVec_smul, h8, mulVec_mulVec, leechR_mul_M8, smul_mulVec_assoc, one_mulVec]

theorem leechLam_inj (a : Fin 12 → ZMod 2) {v₁ v₂ : Fin 24 → ℤ} (h₁ : Even (∑ j, v₁ j))
    (h₂ : Even (∑ j, v₂ j)) (h : leechLam (a ᵥ* generator) v₁ = leechLam (a ᵥ* generator) v₂) :
    v₁ = v₂ := by
  have h' := congrArg (leechR *ᵥ ·) h
  simp only [leechR_lam a _ h₁, leechR_lam a _ h₂] at h'
  funext j
  have := congrFun h' j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  omega

theorem leechWord_cast (l : Fin 12 ⊕ Fin 12 → ℤ) (j : Fin 24) :
    golayLift (leechWord l) j = leechHalf l j % 2 := by
  simp only [golayLift, leechWord]
  exact ZMod.val_intCast _

theorem leechR_colSum_mulVec (l : Fin 12 ⊕ Fin 12 → ℤ) :
    (8 : ℤ) ∣ ∑ i, (leechR *ᵥ l) i - 4 * (leechRow ⬝ᵥ l) := by
  have : ∑ i, (leechR *ᵥ l) i - 4 * (leechRow ⬝ᵥ l) = ∑ b, (∑ i, leechR i b - 4 * leechRow b) * l b := by
    simp only [mulVec, dotProduct, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [this]
  exact Finset.dvd_sum fun b _ => Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero (leechR_colSum b)) _

/-- Every `λ` with `r·λ` even is `λ(c, v)` for its Golay word `c` and an even `v`. -/
theorem leechLam_half (l : Fin 12 ⊕ Fin 12 → ℤ) (he : Even (leechRow ⬝ᵥ l)) :
    Even (∑ j, leechHalf l j / 2) ∧
      leechLam (leechMsg l ᵥ* generator) (fun j => leechHalf l j / 2) = l := by
  have hw := leechWord_eq l he
  have hy : (2 : ℤ) • golayLift (leechMsg l ᵥ* generator) + (4 : ℤ) • (fun j => leechHalf l j / 2) =
      leechR *ᵥ l := funext fun j => by
    rw [← hw]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, leechWord_cast, leechR_mulVec_eq l he j]
    omega
  refine ⟨?_, ?_⟩
  · have h8 := leechR_colSum_mulVec l
    have h4 := four_dvd_sum_golayLift (leechMsg l)
    have hs := congrArg (fun y : Fin 24 → ℤ => ∑ j, y j) hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      at hs
    obtain ⟨k, hk⟩ := he
    rw [hk] at h8
    rw [Int.even_iff_two_dvd]
    omega
  · funext b
    rw [leechLam, hy, mulVec_mulVec, leechM8_mul_R, smul_mulVec_assoc, one_mulVec, Pi.smul_apply,
      smul_eq_mul, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- The Golay data of `λ(c, v)`. -/
theorem leechLam_even_msg (a : Fin 12 → ZMod 2) (v : Fin 24 → ℤ) (hv : Even (∑ j, v j)) :
    Even (leechRow ⬝ᵥ leechLam (a ᵥ* generator) v) ∧ leechMsg (leechLam (a ᵥ* generator) v) = a := by
  have hR := leechR_lam a v hv
  have hrow : leechRow ⬝ᵥ leechLam (a ᵥ* generator) v = (leechR *ᵥ leechLam (a ᵥ* generator) v) 0 := by
    simp only [dotProduct, mulVec, leechRow_eq]
  have hhalf : ∀ j, leechHalf (leechLam (a ᵥ* generator) v) j =
      golayLift (a ᵥ* generator) j + 2 * v j := fun j => by
    rw [leechHalf, hR]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega
  refine ⟨?_, ?_⟩
  · rw [hrow, hR]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨golayLift (a ᵥ* generator) 0 + 2 * v 0, by ring⟩
  · funext i
    rw [leechMsg, leechWord, hhalf]
    push_cast
    rw [golayLift_cast, vecMul_generator, Fin.append_left]
    simp

-- ===== draft part 3 =====

/-! ## The sign and the Gaussian in Golay coordinates -/

theorem leechSign_sixtyFour (m : Fin 12 ⊕ Fin 12 → ℤ) (h : Fin 24 → ℤ)
    (hh : leechM8ᵀ *ᵥ (leechSwap *ᵥ m) = (2 : ℤ) • h) (l : Fin 12 ⊕ Fin 12 → ℤ) :
    64 * leechSign m l =
      (leechR *ᵥ l) ⬝ᵥ (leechN *ᵥ (leechR *ᵥ l)) + 16 * (h ⬝ᵥ (leechR *ᵥ l)) := by
  have h1 : (leechR *ᵥ l) ⬝ᵥ (leechN *ᵥ (leechR *ᵥ l)) = 64 * (l ⬝ᵥ (leechJ *ᵥ l)) := by
    rw [dotProduct_mulVec_left, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, leechN_cert,
      smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  have h2 : 2 * (h ⬝ᵥ (leechR *ᵥ l)) = 8 * (m ⬝ᵥ (leechSwap *ᵥ l)) := by
    have e1 : ((2 : ℤ) • h) ⬝ᵥ (leechR *ᵥ l) = 2 * (h ⬝ᵥ (leechR *ᵥ l)) := by
      rw [smul_dotProduct, smul_eq_mul]
    rw [← e1, ← hh, dotProduct_mulVec_left, transpose_transpose, mulVec_mulVec, leechM8_mul_R,
      smul_mulVec_assoc, one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_left,
      leechSwap_transpose, dotProduct_comm (leechSwap *ᵥ m), dotProduct_mulVec_left, leechSwap_transpose,
      dotProduct_comm]
  rw [leechSign, h1]
  linarith

theorem golaySign_eq (h : Fin 24 → ℤ) (c : Fin 24 → ZMod 2) :
    golaySign h c = ((golayE h c / 16).negOnePow : ℤ) := by
  rw [golaySign]
  split_ifs with hp
  · rw [Int.negOnePow_even _ (Int.even_iff.mpr hp)]; rfl
  · rw [Int.negOnePow_odd _ (Int.odd_iff.mpr (by omega))]; rfl

theorem leechShift_mulVec (c : Fin 24 → ZMod 2) (j : Fin 24) : (leechShift *ᵥ c) j = c (j + 12) := by
  simp [leechShift, mulVec, dotProduct]

/-- **The sign at `λ(c, v)`**: `(−1)^{e(c)/16} (−1)^{Σ k_j v_j}` with `k = shift(c) + u`. -/
theorem leechSign_lam (m : Fin 12 ⊕ Fin 12 → ℤ) (h : Fin 24 → ℤ) (u : Fin 24 → ZMod 2)
    (hh : leechM8ᵀ *ᵥ (leechSwap *ᵥ m) = (2 : ℤ) • h)
    (hu : u = fun j => ((leechM j j + h j : ℤ) : ZMod 2))
    (a : Fin 12 → ZMod 2) (v : Fin 24 → ℤ) (hv : Even (∑ j, v j)) :
    (leechSign m (leechLam (a ᵥ* generator) v)).negOnePow =
      (golayE h (a ᵥ* generator) / 16).negOnePow *
        (∑ j, ((golayK u 0 (a ᵥ* generator) j).val : ℤ) * v j).negOnePow := by
  set c := a ᵥ* generator with hc
  set ĉ := golayLift c
  have h64 := leechSign_sixtyFour m h hh (leechLam c v)
  rw [leechR_lam a v hv] at h64
  have hN1 : ĉ ⬝ᵥ (leechN *ᵥ v) + v ⬝ᵥ (leechN *ᵥ ĉ) = 8 * (ĉ ⬝ᵥ (leechM *ᵥ v)) := by
    rw [dotProduct_comm v, dotProduct_mulVec_left, ← dotProduct_add, ← add_mulVec,
      leechN_add_transpose, smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
  have hN2 : v ⬝ᵥ (leechN *ᵥ v) = 4 * (v ⬝ᵥ (leechM *ᵥ v)) := by
    have : v ⬝ᵥ (leechN *ᵥ v) + v ⬝ᵥ (leechN *ᵥ v) = 8 * (v ⬝ᵥ (leechM *ᵥ v)) := by
      nth_rewrite 2 [dotProduct_comm]
      rw [dotProduct_mulVec_left, ← dotProduct_add, ← add_mulVec, leechN_add_transpose,
        smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    linarith
  set X := ĉ ⬝ᵥ (leechM *ᵥ v) + v ⬝ᵥ (leechM *ᵥ v) + h ⬝ᵥ v with hX
  have hE : 64 * leechSign m (leechLam c v) = 4 * golayE h c + 64 * X := by
    rw [h64, golayE]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    linear_combination 32 * hN1 + 64 * hN2
  have h16 : golayE h c = 16 * (leechSign m (leechLam c v) - X) := by linarith
  have hdiv : golayE h c / 16 = leechSign m (leechLam c v) - X := by
    rw [h16, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv, show leechSign m (leechLam c v) = (leechSign m (leechLam c v) - X) + X by ring,
    Int.negOnePow_add, Int.sub_add_cancel]
  congr 1
  apply negOnePow_eq_of_cast
  have hq := quad_cast_zmod leechM_split v
  have hMc : ∀ j, ((leechM *ᵥ ĉ) j : ZMod 2) = c (j + 12) := fun j => by
    rw [cast_mulVec, leechM_mod_two, castLift_eq, add_mulVec, ← mulVec_mulVec, hc,
      generator_mulVec_code, mulVec_zero, add_zero, leechShift_mulVec]
  have hcM : ĉ ⬝ᵥ (leechM *ᵥ v) = (leechM *ᵥ ĉ) ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, leechM_transpose]
  rw [hX, hcM]
  push_cast
  rw [hq]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hMc, golayK, hu, add_zero, ZMod.natCast_val, ZMod.cast_id', id]
  push_cast
  ring

/-- **The term at `λ(c, v)`** is a product over the twenty-four Golay coordinates. -/
theorem leechTerm_lam (m : Fin 12 ⊕ Fin 12 → ℤ) (h : Fin 24 → ℤ) (u : Fin 24 → ZMod 2)
    (hh : leechM8ᵀ *ᵥ (leechSwap *ᵥ m) = (2 : ℤ) • h)
    (hu : u = fun j => ((leechM j j + h j : ℤ) : ZMod 2))
    (a : Fin 12 → ZMod 2) (v : Fin 24 → ℤ) (hv : Even (∑ j, v j)) :
    leechTerm m (leechLam (a ᵥ* generator) v) =
      (golaySign h (a ᵥ* generator) : ℝ) *
        ∏ j, halfTerm 1 ((a ᵥ* generator) j).val (golayK u 0 (a ᵥ* generator) j).val (v j) := by
  have hG : 8 * (leechLam (a ᵥ* generator) v ⬝ᵥ (leechFrame *ᵥ leechLam (a ᵥ* generator) v)) =
      ∑ j, (2 * golayLift (a ᵥ* generator) j + 4 * v j) ^ 2 := by
    rw [← leechR_dot_self, leechR_lam a v hv]
    simp [dotProduct, sq]
  rw [leechTerm, leechSign_lam m h u hh hu a v hv, golaySign_eq]
  simp only [halfTerm, Finset.prod_mul_distrib, ← Real.exp_sum]
  rw [← negOnePow_finsetSum]
  push_cast
  rw [mul_assoc]
  congr 2
  have hG' := congrArg (fun z : ℤ => (z : ℝ)) hG
  push_cast at hG'
  rw [Finset.mul_sum] at *
  have : ((leechLam (a ᵥ* generator) v ⬝ᵥ (leechFrame *ᵥ leechLam (a ᵥ* generator) v) : ℤ) : ℝ) =
      (∑ j, (2 * (golayLift (a ᵥ* generator) j : ℝ) + 4 * v j) ^ 2) / 8 := by
    rw [← hG']; ring
  rw [this, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [golayLift]
  push_cast
  ring

-- ===== draft part 4 =====

/-! ## The even sum over `v` as a product of genus-one thetas -/

theorem halfTerm_succ (c : ℕ) (k : ZMod 2) (n : ℤ) :
    halfTerm 1 c (k + 1).val n = ((n.negOnePow : ℤ) : ℝ) * halfTerm 1 c k.val n := by
  rw [halfTerm, halfTerm, ← mul_assoc]
  congr 1
  rw [negOnePow_eq_of_cast (b := n + (k.val : ℤ) * n), Int.negOnePow_add]
  · push_cast; ring
  · push_cast
    rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id', ZMod.cast_id', id, id]
    ring

theorem ite_even_prod (c k : Fin 24 → ZMod 2) (v : Fin 24 → ℤ) :
    (if Even (∑ j, v j) then ∏ j, halfTerm 1 (c j).val (k j).val (v j) else 0) =
      (∏ j, halfTerm 1 (c j).val (k j).val (v j) +
        ∏ j, halfTerm 1 (c j).val (k j + 1).val (v j)) / 2 := by
  simp only [halfTerm_succ, Finset.prod_mul_distrib]
  have hp : ∏ j, (((v j).negOnePow : ℤ) : ℝ) = (((∑ j, v j).negOnePow : ℤ) : ℝ) := by
    rw [negOnePow_finsetSum]; push_cast; rfl
  rw [hp]
  split_ifs with he
  · rw [Int.negOnePow_even _ he]; push_cast; ring
  · rw [Int.negOnePow_odd _ (Int.not_even_iff_odd.mp he)]; push_cast; ring

theorem summable_prod_halfTerm (c k : Fin 24 → ZMod 2) :
    Summable fun v : Fin 24 → ℤ => ∏ j, halfTerm 1 (c j).val (k j).val (v j) :=
  (TauCeti.summable_norm_prod_of_summable_norm
    (f := fun j n => halfTerm 1 (c j).val (k j).val n)
    fun j => summable_norm_halfTerm one_pos _ _).of_norm

theorem tsum_prod_halfTerm (c k : Fin 24 → ZMod 2) :
    ∑' v : Fin 24 → ℤ, ∏ j, halfTerm 1 (c j).val (k j).val (v j) =
      ∏ j, halfTheta 1 (c j).val (k j).val :=
  (TauCeti.prod_tsum_of_summable_norm (f := fun j n => halfTerm 1 (c j).val (k j).val n)
    fun j => summable_norm_halfTerm one_pos _ _).symm

/-- **The sum over even `v`** for a fixed Golay word. -/
theorem tsum_lam (m : Fin 12 ⊕ Fin 12 → ℤ) (h : Fin 24 → ℤ) (u : Fin 24 → ZMod 2)
    (hh : leechM8ᵀ *ᵥ (leechSwap *ᵥ m) = (2 : ℤ) • h)
    (hu : u = fun j => ((leechM j j + h j : ℤ) : ZMod 2)) (a : Fin 12 → ZMod 2) :
    ∑' v : Fin 24 → ℤ,
        (if Even (∑ j, v j) then leechTerm m (leechLam (a ᵥ* generator) v) else 0) =
      (golaySign h (a ᵥ* generator) : ℝ) / 2 *
        (∏ j, halfTheta 1 ((a ᵥ* generator) j).val (golayK u 0 (a ᵥ* generator) j).val +
          ∏ j, halfTheta 1 ((a ᵥ* generator) j).val (golayK u 1 (a ᵥ* generator) j).val) := by
  set c := a ᵥ* generator
  have hk1 : golayK u 1 c = fun j => golayK u 0 c j + 1 := funext fun j => by
    simp only [golayK, add_zero]
  have hpt : ∀ v : Fin 24 → ℤ,
      (if Even (∑ j, v j) then leechTerm m (leechLam c v) else 0) =
        (golaySign h c : ℝ) / 2 * (∏ j, halfTerm 1 (c j).val (golayK u 0 c j).val (v j) +
          ∏ j, halfTerm 1 (c j).val (golayK u 1 c j).val (v j)) := fun v => by
    rw [hk1, ← ite_even_prod]
    split_ifs with hv
    · rw [leechTerm_lam m h u hh hu a v hv]; ring
    · ring
  rw [tsum_congr hpt, tsum_mul_left, (summable_prod_halfTerm _ _).tsum_add
    (summable_prod_halfTerm _ _), tsum_prod_halfTerm, tsum_prod_halfTerm]

/-! ## The genus-one values and the product over the coordinates -/

theorem halfTheta_one_val (x y : ZMod 2) :
    halfTheta 1 x.val y.val =
      if x = 0 ∧ y = 0 then halfTheta 1 0 0 else if x = 1 ∧ y = 1 then 0 else halfTheta 1 0 1 := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x with rfl | rfl <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) y with rfl | rfl <;>
    simp [ZMod.val_one, halfTheta_one_one, halfTheta_one_zero_eq]

theorem prod_halfTheta (c k : Fin 24 → ZMod 2) :
    ∏ j, halfTheta 1 (c j).val (k j).val =
      if ∀ j, c j = 0 ∨ k j = 0 then
        halfTheta 1 0 0 ^ (Finset.univ.filter fun j => c j = 0 ∧ k j = 0).card *
          halfTheta 1 0 1 ^ (24 - (Finset.univ.filter fun j => c j = 0 ∧ k j = 0).card)
      else 0 := by
  simp only [halfTheta_one_val]
  split_ifs with hall
  · have hj : ∀ j, ¬(c j = 1 ∧ k j = 1) := fun j ⟨h1, h2⟩ => by
      rcases hall j with h | h <;> simp_all
    simp only [hj, if_false, Finset.prod_ite, Finset.prod_const]
    congr 2
    rw [← Finset.card_compl, Finset.compl_filter]
  · push_neg at hall
    obtain ⟨j, hc, hk⟩ := hall
    have h1 : c j = 1 := by revert hc; generalize c j = x; decide +revert
    have h2 : k j = 1 := by revert hk; generalize k j = x; decide +revert
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h1, h2])

/-- A surviving word contributes `±2^{n/4} θ₄(i)²⁴`. -/
theorem sign_mul_prod (u : Fin 24 → ZMod 2) (h : Fin 24 → ℤ) (ε : ZMod 2) (c : Fin 24 → ZMod 2)
    (hbad : golayAlive u ε c = true → golayNA u ε c % 4 = 0) :
    (golaySign h c : ℝ) * ∏ j, halfTheta 1 (c j).val (golayK u ε c j).val =
      (golayContrib u h ε c : ℝ) * halfTheta 1 0 1 ^ 24 := by
  rw [prod_halfTheta, golayContrib]
  by_cases halive : ∀ j, c j = 0 ∨ golayK u ε c j = 0
  · have ha : golayAlive u ε c = true := decide_eq_true halive
    have h4 := hbad ha
    rw [if_pos halive, if_pos ⟨ha, h4⟩]
    have hle : golayNA u ε c ≤ 24 := (Finset.card_le_univ _).trans (by simp)
    change (golaySign h c : ℝ) * (halfTheta 1 0 0 ^ golayNA u ε c * halfTheta 1 0 1 ^ (24 - golayNA u ε c)) = _
    obtain ⟨q, hq⟩ : 4 ∣ golayNA u ε c := Nat.dvd_of_mod_eq_zero h4
    have hA : halfTheta 1 0 0 ^ golayNA u ε c = 2 ^ q * halfTheta 1 0 1 ^ golayNA u ε c := by
      rw [hq, pow_mul, theta_three_pow_four, mul_pow, ← pow_mul]
    rw [hA, hq, Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast
    rw [← hq]
    have : halfTheta 1 0 1 ^ golayNA u ε c * halfTheta 1 0 1 ^ (24 - golayNA u ε c) =
        halfTheta 1 0 1 ^ 24 := by rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [← this]
    ring
  · have ha : ¬(golayAlive u ε c = true ∧ golayNA u ε c % 4 = 0) := fun h' =>
      halive (of_decide_eq_true h'.1)
    rw [if_neg halive, if_neg ha]
    simp

/-! ## Assembly -/

theorem tsum_msg_eq (m : Fin 12 ⊕ Fin 12 → ℤ) (a : Fin 12 → ZMod 2) :
    ∑' l, (if Even (leechRow ⬝ᵥ l) ∧ leechMsg l = a then leechTerm m l else 0) =
      ∑' v : Fin 24 → ℤ,
        (if Even (∑ j, v j) then leechTerm m (leechLam (a ᵥ* generator) v) else 0) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun v => leechLam (a ᵥ* generator) v.1) ?_ ?_ ?_
  · rintro ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ h
    have e₁ : Even (∑ j, v₁ j) := by by_contra hc; exact h₁ (if_neg hc)
    have e₂ : Even (∑ j, v₂ j) := by by_contra hc; exact h₂ (if_neg hc)
    exact Subtype.ext (leechLam_inj a e₁ e₂ h)
  · intro l hl
    have hc : Even (leechRow ⬝ᵥ l) ∧ leechMsg l = a := by by_contra hc; exact hl (if_neg hc)
    obtain ⟨hev, hlam⟩ := leechLam_half l hc.1
    rw [hc.2] at hlam
    refine ⟨⟨fun j => leechHalf l j / 2, ?_⟩, hlam⟩
    rw [Function.mem_support, if_pos hev, hlam]
    rw [Function.mem_support, if_pos hc] at hl
    exact hl
  · rintro ⟨v, hv⟩
    have e : Even (∑ j, v j) := by by_contra hc; exact hv (if_neg hc)
    dsimp only
    rw [if_pos e, if_pos (leechLam_even_msg a v e)]

/-- **The signed theta sum by the Golay code.** -/
theorem leechSum_golay (m w : Fin 12 ⊕ Fin 12 → ℤ) (h : Fin 24 → ℤ) (u : Fin 24 → ZMod 2)
    (hh : leechM8ᵀ *ᵥ (leechSwap *ᵥ m) = (2 : ℤ) • h)
    (hu : u = fun j => ((leechM j j + h j : ℤ) : ZMod 2))
    (hw : leechDU + leechTᵀ *ᵥ (leechSwap *ᵥ m) - leechSwap *ᵥ m - leechRow = (2 : ℤ) • w)
    (hbad : ∀ (a : Fin 12 → ZMod 2) (ε : ZMod 2), golayAlive u ε (a ᵥ* generator) = true →
      golayNA u ε (a ᵥ* generator) % 4 = 0) :
    leechSum m = halfTheta 1 0 1 ^ 24 / 2 *
      ∑ a : Fin 12 → ZMod 2,
        ((golayContrib u h 0 (a ᵥ* generator) + golayContrib u h 1 (a ᵥ* generator) : ℤ) : ℝ) := by
  rw [leechSum_eq_even m w hw]
  have hsplit : ∀ l, (if Even (leechRow ⬝ᵥ l) then leechTerm m l else 0) =
      ∑ a : Fin 12 → ZMod 2, if Even (leechRow ⬝ᵥ l) ∧ leechMsg l = a then leechTerm m l else 0 := by
    intro l
    by_cases he : Even (leechRow ⬝ᵥ l)
    · simp only [he, true_and, if_true]
      rw [Finset.sum_ite_eq]; simp
    · simp [he]
  rw [tsum_congr hsplit, Summable.tsum_finsetSum fun a _ =>
    (summable_leechTerm m).norm.of_norm_bounded fun l => by split_ifs <;> simp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_msg_eq, tsum_lam m h u hh hu a]
  have e0 := sign_mul_prod u h 0 _ (hbad a 0)
  have e1 := sign_mul_prod u h 1 _ (hbad a 1)
  push_cast
  linear_combination (1 / 2 : ℝ) * e0 + (1 / 2 : ℝ) * e1

-- ===== draft part 5 =====

/-! ## The four characteristics -/

theorem golayBad_zero (a : Fin 12 → ZMod 2) : (golayOut (a ᵥ* generator)).2.2.2.2 = 0 := by
  have h := congrArg (fun x : ℤ × ℤ × ℤ × ℤ × ℕ => x.2.2.2.2) golayOut_sum
  simp only [Prod.snd_sum] at h
  exact (Finset.sum_eq_zero_iff.mp h) a (Finset.mem_univ a)

theorem alive_dvd_of_bad {u : Fin 24 → ZMod 2} {ε : ZMod 2} {c : Fin 24 → ZMod 2}
    (h : golayBad u ε c = 0) : golayAlive u ε c = true → golayNA u ε c % 4 = 0 := by
  intro ha
  by_contra hn
  simp [golayBad, ha, hn] at h

theorem zmod_two_cases (ε : ZMod 2) : ε = 0 ∨ ε = 1 := by
  revert ε; decide

theorem hbad_of {u : Fin 24 → ZMod 2}
    (h0 : ∀ a : Fin 12 → ZMod 2, golayBad u 0 (a ᵥ* generator) = 0)
    (h1 : ∀ a : Fin 12 → ZMod 2, golayBad u 1 (a ᵥ* generator) = 0)
    (a : Fin 12 → ZMod 2) (ε : ZMod 2) :
    golayAlive u ε (a ᵥ* generator) = true → golayNA u ε (a ᵥ* generator) % 4 = 0 := by
  rcases zmod_two_cases ε with rfl | rfl
  · exact alive_dvd_of_bad (h0 a)
  · exact alive_dvd_of_bad (h1 a)

theorem leechSum_four : leechSum leechCharFour = 64 * halfTheta 1 0 1 ^ 24 := by
  have hb := golayBad_zero
  simp only [golayOut, Nat.add_eq_zero_iff] at hb
  rw [leechSum_golay leechCharFour leechWFour leechHhFour leechUbFour leechHhFour_cert
    leechUbFour_cert leechWFour_cert (hbad_of (fun a => (hb a).1.1.1.1.1.1.1)
      (fun a => (hb a).1.1.1.1.1.1.2)), ← Int.cast_sum]
  have h := congrArg Prod.fst golayOut_sum
  simp only [Prod.fst_sum, golayOut] at h
  rw [h]
  norm_num
  ring

theorem leechSum_two : leechSum leechCharTwo = 32 * halfTheta 1 0 1 ^ 24 := by
  have hb := golayBad_zero
  simp only [golayOut, Nat.add_eq_zero_iff] at hb
  rw [leechSum_golay leechCharTwo leechWTwo leechHhTwo leechUbTwo leechHhTwo_cert
    leechUbTwo_cert leechWTwo_cert (hbad_of (fun a => (hb a).1.1.1.1.1.2)
      (fun a => (hb a).1.1.1.1.2)), ← Int.cast_sum]
  have h := congrArg (fun x : ℤ × ℤ × ℤ × ℤ × ℕ => x.2.1) golayOut_sum
  simp only [Prod.snd_sum, Prod.fst_sum, golayOut] at h
  rw [h]
  norm_num
  ring

theorem leechSum_one : leechSum leechCharOne = 16 * halfTheta 1 0 1 ^ 24 := by
  have hb := golayBad_zero
  simp only [golayOut, Nat.add_eq_zero_iff] at hb
  rw [leechSum_golay leechCharOne leechWOne leechHhOne leechUbOne leechHhOne_cert
    leechUbOne_cert leechWOne_cert (hbad_of (fun a => (hb a).1.1.1.2)
      (fun a => (hb a).1.1.2)), ← Int.cast_sum]
  have h := congrArg (fun x : ℤ × ℤ × ℤ × ℤ × ℕ => x.2.2.1) golayOut_sum
  simp only [Prod.snd_sum, Prod.fst_sum, golayOut] at h
  rw [h]
  norm_num
  ring

theorem leechSum_zero : leechSum leechCharZero = 0 := by
  have hb := golayBad_zero
  simp only [golayOut, Nat.add_eq_zero_iff] at hb
  rw [leechSum_golay leechCharZero leechWZero leechHhZero leechUbZero leechHhZero_cert
    leechUbZero_cert leechWZero_cert (hbad_of (fun a => (hb a).1.2)
      (fun a => (hb a).2)), ← Int.cast_sum]
  have h := congrArg (fun x : ℤ × ℤ × ℤ × ℤ × ℕ => x.2.2.2.1) golayOut_sum
  simp only [Prod.snd_sum, Prod.fst_sum, golayOut] at h
  rw [h]
  norm_num

/-! ## The period point and the theta constants -/

/-- `Y = D⁻¹`. -/
noncomputable def leechPeriodY : Matrix (Fin 12) (Fin 12) ℝ := (1 / 2 : ℝ) • castR leechDinv2

/-- `X = −D⁻¹ Bᵀ`. -/
noncomputable def leechPeriodX : Matrix (Fin 12) (Fin 12) ℝ :=
  (-(1 / 2) : ℝ) • castR (leechDinv2 * leechBᵀ)

/-- **The period point of the Gaussian Leech frame**, `Z = X + iY`. -/
noncomputable def leechPeriod : Matrix (Fin 12) (Fin 12) ℂ := periodOf leechPeriodX leechPeriodY

theorem leechPeriodX_transpose : leechPeriodXᵀ = leechPeriodX := by
  rw [leechPeriodX, transpose_smul, ← castR_transpose, leechDinv2Bt_transpose]

theorem leechPeriodY_posDef : leechPeriodY.PosDef := by
  have hpsd : (castR leechDinv2).PosSemidef := by
    have h : castR leechDinv2 =
        (1 / 16 : ℝ) • ((castR (leechRpp * leechDinv2))ᴴ * castR (leechRpp * leechDinv2)) := by
      rw [conjTranspose_eq_transpose_of_trivial, ← castR_transpose, ← castR_mul, ← leechDinv2_gram,
        castR_zsmul, smul_smul]
      norm_num
    rw [h]
    exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  have hunit : IsUnit (castR leechDinv2) := by
    have h : castR leechDinv2 * ((1 / 2 : ℝ) • castR leechD) = 1 := by
      rw [Matrix.mul_smul, ← castR_mul, leechDinv2_mul_D, castR_zsmul, castR_one, smul_smul]
      norm_num
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse h)
  exact ((hpsd.posDef_iff_isUnit).mpr hunit).smul (by norm_num)

theorem leech_poissonForm (l : Fin 12 ⊕ Fin 12 → ℤ) :
    poissonForm leechPeriodX leechPeriodY leechPeriodY⁻¹ l = ((l ⬝ᵥ (leechFrame *ᵥ l) : ℤ) : ℝ) := by
  have hD : (castR leechD)ᵀ = castR leechD := by rw [← castR_transpose, leechD_transpose]
  have hYD : leechPeriodY * ((1 : ℝ)⁻¹ • castR leechD) = 1 := by
    rw [inv_one, one_smul, leechPeriodY, Matrix.smul_mul, ← castR_mul, leechDinv2_mul_D, castR_zsmul,
      castR_one, smul_smul]
    norm_num
  have hDX : castR leechD * leechPeriodX = -(castR leechB)ᵀ := by
    rw [leechPeriodX, Matrix.mul_smul, ← castR_mul, leechD_mul_Dinv2_Bt, castR_zsmul,
      castR_transpose, smul_smul]
    norm_num
  have hA : (1 : ℝ) • leechPeriodY + leechPeriodXᵀ * castR leechD * leechPeriodX = castR leechA := by
    rw [leechPeriodX_transpose, leechPeriodY, leechPeriodX]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← castR_mul, ← castR_mul]
    have h := congrArg castR leechA_cert
    rw [castR_zsmul, castR_add, castR_zsmul] at h
    rw [eq_sub_of_add_eq' h.symm]
    push_cast
    module
  rw [poissonForm_frame one_ne_zero hD hYD hDX hA l, inv_one, one_mul, leechFrame,
    ← castR_dot_mulVec]
  simp only [castR, fromBlocks_map, transpose_map]

theorem leechSign_eq_poissonSign (m l : Fin 12 ⊕ Fin 12 → ℤ) :
    leechSign m l = poissonSign (fun i => m (.inl i)) (fun i => m (.inr i)) l := by
  simp [leechSign, poissonSign, leechJ, leechSwap, fromBlocks_mulVec, dotProduct,
    Fintype.sum_sum_type]
  ring

/-- `|θ[m](Z)|²` at the Gaussian Leech period point is the signed frame sum. -/
theorem leech_thetaNull_mul_conj (m : Fin 12 ⊕ Fin 12 → ℤ) :
    thetaNullChar leechPeriod (fun i => m (.inl i)) (fun i => m (.inr i)) *
        conj (thetaNullChar leechPeriod (fun i => m (.inl i)) (fun i => m (.inr i))) =
      (((√2) ^ 12 * √leechPeriodY.det : ℝ) : ℂ)⁻¹ * (leechSum m : ℂ) := by
  rw [leechPeriod, thetaNullChar_mul_conj leechPeriodX_transpose leechPeriodY_posDef,
    Fintype.card_fin, leechSum, Complex.ofReal_tsum]
  refine congrArg _ (tsum_congr fun l => ?_)
  rw [leechTerm, leechSign_eq_poissonSign, leech_poissonForm]
  push_cast
  ring_nf

/-- The theta constant `θ[m](Z)` at the Gaussian Leech period point, `m = (m', m'')`. -/
noncomputable def leechThetaNull (m : Fin 12 ⊕ Fin 12 → ℤ) : ℂ :=
  thetaNullChar leechPeriod (fun i => m (.inl i)) (fun i => m (.inr i))

theorem leech_normSq_thetaNull (m : Fin 12 ⊕ Fin 12 → ℤ) :
    normSq (leechThetaNull m) = leechSum m / ((√2) ^ 12 * √leechPeriodY.det) := by
  have h := leech_thetaNull_mul_conj m
  rw [← leechThetaNull, mul_conj] at h
  apply ofReal_injective
  rw [h]
  push_cast
  ring

/-- **The Gaussian Leech theta constants.** At the period point of Beauville's Gaussian Leech
twelvefold, `|θ[m]|²` at the characteristics `(0, e₉)`, `(0, e₁₁)`, `(e₄, e₁₀)`, `(0, e₀ + e₉)` are in
the ratio `4 : 2 : 1 : 0`, with `|θ[(e₄, e₁₀)]|² = 16 θ₄(i)²⁴ / (2⁶ (det Y)^{1/2}) ≠ 0`. -/
theorem leech_thetaNull_ratios :
    normSq (leechThetaNull leechCharFour) = 2 * normSq (leechThetaNull leechCharTwo) ∧
      normSq (leechThetaNull leechCharTwo) = 2 * normSq (leechThetaNull leechCharOne) ∧
      normSq (leechThetaNull leechCharZero) = 0 ∧
      normSq (leechThetaNull leechCharOne) =
        16 * halfTheta 1 0 1 ^ 24 / ((√2) ^ 12 * √leechPeriodY.det) ∧
      normSq (leechThetaNull leechCharOne) ≠ 0 := by
  simp only [leech_normSq_thetaNull, leechSum_four, leechSum_two, leechSum_one, leechSum_zero]
  have hC : 0 < (√2) ^ 12 * √leechPeriodY.det :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr leechPeriodY_posDef.det_pos)
  have hB := halfTheta_zero_one_pos
  refine ⟨by ring, by ring, by simp, rfl, by positivity⟩
