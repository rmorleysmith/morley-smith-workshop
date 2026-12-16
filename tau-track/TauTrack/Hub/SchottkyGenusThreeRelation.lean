import TauTrack.Hub.SchottkyGenusThreeTheta

/-!
# The three-term theta relation of genus three

With `θ[a; b]` the thetanulls of `Hub/SchottkyGenusThreeTheta.lean`, on the Siegel upper half-space
of degree three (`riemann_three_term`)

  `θ[000;000] θ[000;010] θ[000;001] θ[000;011]`
  `   = θ[000;100] θ[000;110] θ[000;101] θ[000;111] + θ[100;000] θ[100;010] θ[100;001] θ[100;011]`,

`r₁ = r₂ + r₃`: each side is a product over a coset of the isotropic plane `{(0; s) : s ∈ ⟨e₂, e₃⟩}`.
This is a case of Riemann's theta formula; in degree one it is Jacobi's `θ₃⁴ = θ₄⁴ + θ₂⁴`.

**The proof, as lattice sums over `M ∈ ℤ^{4×3}`** (rows `j`, columns `a`). Write
`F(p) = Π_j exp(πi p_jᵀ Z p_j / 4)`; it depends only on the Gram matrix `pᵀp` (`F_congr`). Put
`c(M) = (−1)^{M₁₁ + M₃₁ + M₂₂ + M₃₂}` and let `σ_a(M)` be the parity of the sum of column `a`. Then

  `r₁ = Σ_M c(M) F(2M)`, `r₂ = Σ_M c(M) (−1)^{σ₀(M)} F(2M)`, `r₃ = Σ_M c(M) F(2M + 1⊗e₁)`.

1. *Row permutations.* `(01)(23)` multiplies `c` by `(−1)^{σ₁}` and `(02)(13)` by `(−1)^{σ₂}`, and
   they fix `F` and the `σ_a`: only the `M` with `σ₁ = σ₂ = 0` contribute (`double1`, `double2`).
2. *A row sign.* On the odd side `M₀ ↦ −M₀ − e₁` fixes `c` and `F(2M + 1⊗e₁)` and flips `σ₀`
   (`tsum_eps_odd`).
   So `4 (r₁ − r₂) = 8 Σ_{σ(M) = (1,0,0)} c(M) F(2M)` and `4 r₃ = 8 Σ_{σ(M) = (0,0,0)} c(M) F(2M + 1⊗e₁)`.
3. *The Hadamard matrix.* With `H = [[1,1,1,1],[1,1,−1,−1],[1,−1,1,−1],[1,−1,−1,1]]` acting on the
   rows, `(HM)ᵀ(HM) = 4 MᵀM`, so `F(HM) = F(2M)` (`F_hd`); and `M ↦ (HM − 1⊗e₁)/2` is a bijection
   from `{σ(M) = (1,0,0)}` onto `{σ(M′) = (0,0,0)}` which preserves `c` (`psi`, `psiInv`).

Step 3 is the triality of `D₄`: `½H` exchanges the cosets `D₄ + (1,0,0,0)` and `D₄ + (½,½,½,½)`.

Script: `scripts/numerics/schottky_genus3_relation.py`, assertions A (the relation at a random
point of `ℍ₃`, with these signs) and C (the parity bookkeeping of `H`).

Classical: Riemann's theta formula. The arrangement of the proof (two row permutations, one row
sign, one Hadamard substitution) is ours. No novelty claimed.
-/

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SchottkyGenusThree

open Complex Matrix TauTrack.Hub.SchottkyGenusTwo TauTrack.Hub.CodeTheta
open scoped Real

/-! ## Signs of integers -/

/-- The sign `(−1)^k` of an integer. -/
noncomputable def sg (k : ℤ) : ℂ := bitSgn ((k : ℤ) : ZMod 2)

theorem sg_add (x y : ℤ) : sg (x + y) = sg x * sg y := by
  rw [sg, sg, sg, ← bitSgn_add]
  push_cast
  rfl

theorem sg_even {k : ℤ} (h : k % 2 = 0) : sg k = 1 := by
  have h0 : ((k : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).2 (Int.dvd_of_emod_eq_zero h)
  rw [sg, h0, bitSgn_zero]

theorem sg_odd {k : ℤ} (h : k % 2 = 1) : sg k = -1 := by
  have h1 : sg (k - 1) = 1 := sg_even (by omega)
  have h2 : sg k = sg (k - 1) * sg 1 := by rw [← sg_add]; congr 1; ring
  rw [h2, h1, one_mul, sg]
  push_cast
  exact bitSgn_one

theorem sg_congr {x y : ℤ} (h : (x - y) % 2 = 0) : sg x = sg y := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · rw [sg_even hy, sg_even (by omega)]
  · rw [sg_odd hy, sg_odd (by omega)]

theorem sg_congr_neg {x y : ℤ} (h : (x - y) % 2 = 1) : sg x = -sg y := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · rw [sg_even hy, sg_odd (by omega)]
  · rw [sg_odd hy, sg_even (by omega), neg_neg]

theorem norm_sg (k : ℤ) : ‖sg k‖ = 1 := norm_bitSgn _

theorem one_add_sg (k : ℤ) : 1 + sg k = if k % 2 = 0 then 2 else 0 := by
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [sg_even h, ite_eq_left h]; norm_num
  · rw [sg_odd h, ite_eq_right (by omega)]; norm_num

theorem one_sub_sg (k : ℤ) : 1 - sg k = if k % 2 = 1 then 2 else 0 := by
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · rw [sg_even h, ite_eq_right (by omega)]; norm_num
  · rw [sg_odd h, ite_eq_left h]; norm_num

/-! ## The fourfold term and its symmetries -/

section Fourfold

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The term of a product of four thetanulls: `F(p) = Π_j exp(πi p_jᵀ Z p_j / 4)`. -/
noncomputable def F (Z : Matrix n n ℂ) (p : Fin 4 → n → ℤ) : ℂ := ∏ j, qTerm Z (p j)

/-- `F(p)` through the Gram matrix `pᵀp`. -/
theorem F_eq_exp (Z : Matrix n n ℂ) (p : Fin 4 → n → ℤ) :
    F Z p = cexp (π * I * (∑ a, ∑ b, ((∑ j, p j a * p j b : ℤ) : ℂ) * Z b a) / 4) := by
  simp only [F, qTerm]
  rw [← Complex.exp_sum]
  refine congrArg cexp ?_
  have h : ∑ a, ∑ b, ((∑ j, p j a * p j b : ℤ) : ℂ) * Z b a =
      ∑ j, ∑ a, ∑ b, (p j a : ℂ) * (p j b : ℂ) * Z b a := by
    push_cast
    simp only [Finset.sum_mul]
    exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h]
  simp only [Finset.mul_sum, Finset.sum_div]

/-- `F` depends only on the Gram matrix. -/
theorem F_congr (Z : Matrix n n ℂ) {p p' : Fin 4 → n → ℤ}
    (h : ∀ a b, ∑ j, p j a * p j b = ∑ j, p' j a * p' j b) : F Z p = F Z p' := by
  rw [F_eq_exp, F_eq_exp]
  simp only [h]

/-- The Hadamard matrix of order four acting on the rows. -/
def hd (M : Fin 4 → n → ℤ) : Fin 4 → n → ℤ :=
  ![fun a => M 0 a + M 1 a + M 2 a + M 3 a, fun a => M 0 a + M 1 a - M 2 a - M 3 a,
    fun a => M 0 a - M 1 a + M 2 a - M 3 a, fun a => M 0 a - M 1 a - M 2 a + M 3 a]

/-- **`(HM)ᵀ(HM) = 4 MᵀM`**, on the terms. -/
theorem F_hd (Z : Matrix n n ℂ) (M : Fin 4 → n → ℤ) :
    F Z (hd M) = F Z fun j i => 2 * M j i := by
  refine F_congr Z fun a b => ?_
  simp only [Fin.sum_univ_four, hd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem qTerm_neg (Z : Matrix n n ℂ) (p : n → ℤ) : qTerm Z (fun i => -p i) = qTerm Z p := by
  rw [qTerm, qTerm]
  refine congrArg cexp ?_
  congr 2
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  ring

/-- The term of the product of four thetanulls with the same first characteristic `a`. -/
noncomputable def Fs (Z : Matrix n n ℂ) (a : n → ℤ) (M : Fin 4 → n → ℤ) : ℂ :=
  F Z fun j i => 2 * M j i + a i

theorem Fs_eq (Z : Matrix n n ℂ) (a : n → ℤ) (M : Fin 4 → n → ℤ) :
    Fs Z a M = qTerm Z (fun i => 2 * M 0 i + a i) * qTerm Z (fun i => 2 * M 1 i + a i) *
      qTerm Z (fun i => 2 * M 2 i + a i) * qTerm Z (fun i => 2 * M 3 i + a i) := by
  rw [Fs, F, Fin.prod_univ_four]

theorem summable_norm_Fs (Z : Matrix n n ℂ) (hZ : (Z.map Complex.im).PosDef) (a : n → ℤ) :
    Summable fun M : Fin 4 → n → ℤ => ‖Fs Z a M‖ :=
  TauCeti.summable_norm_prod_of_summable_norm
    (f := fun (_ : Fin 4) (m : n → ℤ) => qTerm Z fun i => 2 * m i + a i)
    fun _ => (summable_norm_qTerm Z hZ).comp_injective (affine_injective a)

/-- **A product of four thetanulls with the same first characteristic as one lattice sum.** -/
theorem prod_four_thetaChar (Z : Matrix n n ℂ) (hZ : (Z.map Complex.im).PosDef)
    (a b0 b1 b2 b3 : n → ℤ) :
    thetaChar Z a b0 * thetaChar Z a b1 * thetaChar Z a b2 * thetaChar Z a b3 =
      ∑' M : Fin 4 → n → ℤ, sg (∑ i, b0 i * M 0 i + ∑ i, b1 i * M 1 i + ∑ i, b2 i * M 2 i +
        ∑ i, b3 i * M 3 i) * Fs Z a M := by
  have h := TauCeti.prod_tsum_of_summable_norm
    (f := fun (j : Fin 4) (m : n → ℤ) =>
      bitSgn ((∑ i, (![b0, b1, b2, b3] j) i * m i : ℤ) : ZMod 2) *
        qTerm Z fun i => 2 * m i + a i)
    fun j => summable_norm_thetaChar_term Z hZ a _
  rw [Fin.prod_univ_four] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  rw [thetaChar, thetaChar, thetaChar, thetaChar, h]
  refine tsum_congr fun M => ?_
  rw [Fin.prod_univ_four, Fs_eq, sg_add, sg_add, sg_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sg]
  ring

end Fourfold

/-! ## Weighted sums over `ℤ^{4×3}` -/

/-- The index set of the fourfold sums of degree three. -/
abbrev Idx : Type := Fin 4 → Fin 3 → ℤ

/-- A bounded weight. -/
def Bdd (w : Idx → ℂ) : Prop := ∃ C : ℝ, ∀ M, ‖w M‖ ≤ C

theorem Bdd.const (c : ℂ) : Bdd fun _ => c := ⟨‖c‖, fun _ => le_rfl⟩

theorem Bdd.sg (f : Idx → ℤ) : Bdd fun M => sg (f M) := ⟨1, fun _ => (norm_sg _).le⟩

theorem Bdd.add {w w' : Idx → ℂ} (h : Bdd w) (h' : Bdd w') : Bdd fun M => w M + w' M := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  exact ⟨C + C', fun M => (norm_add_le _ _).trans (add_le_add (hC M) (hC' M))⟩

theorem Bdd.sub {w w' : Idx → ℂ} (h : Bdd w) (h' : Bdd w') : Bdd fun M => w M - w' M := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  exact ⟨C + C', fun M => (norm_sub_le _ _).trans (add_le_add (hC M) (hC' M))⟩

theorem Bdd.mul {w w' : Idx → ℂ} (h : Bdd w) (h' : Bdd w') : Bdd fun M => w M * w' M := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C * C', fun M => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC M) (hC' M) (norm_nonneg _) ((norm_nonneg _).trans (hC M))

section Sums

variable (Z : Matrix (Fin 3) (Fin 3) ℂ) (hZ : (Z.map Complex.im).PosDef) (a : Fin 3 → ℤ)

include hZ in
theorem summable_weight {w : Idx → ℂ} (hw : Bdd w) : Summable fun M => w M * Fs Z a M := by
  obtain ⟨C, hC⟩ := hw
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun M => ?_)
    ((summable_norm_Fs Z hZ a).mul_left C))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC M) (norm_nonneg _)

include hZ in
theorem tsum_weight_add {w w' : Idx → ℂ} (hw : Bdd w) (hw' : Bdd w') :
    ∑' M, (w M + w' M) * Fs Z a M = ∑' M, w M * Fs Z a M + ∑' M, w' M * Fs Z a M := by
  simp_rw [add_mul]
  exact (summable_weight Z hZ a hw).tsum_add (summable_weight Z hZ a hw')

include hZ in
theorem tsum_weight_sub {w w' : Idx → ℂ} (hw : Bdd w) (hw' : Bdd w') :
    ∑' M, (w M - w' M) * Fs Z a M = ∑' M, w M * Fs Z a M - ∑' M, w' M * Fs Z a M := by
  simp_rw [sub_mul]
  exact (summable_weight Z hZ a hw).tsum_sub (summable_weight Z hZ a hw')

/-- A symmetry of the term moves a weight to its transform. -/
theorem tsum_weight_equiv (φ : Idx ≃ Idx) (hφ : ∀ M, Fs Z a (φ M) = Fs Z a M) {w w' : Idx → ℂ}
    (h : ∀ M, w (φ M) = w' M) : ∑' M, w M * Fs Z a M = ∑' M, w' M * Fs Z a M := by
  rw [← φ.tsum_eq]
  exact tsum_congr fun M => by rw [h, hφ]

end Sums

/-! ## The weights and the three symmetries -/

/-- The sign `c(M) = (−1)^{M₁₁ + M₃₁ + M₂₂ + M₃₂}` of the product over the plane `⟨e₂, e₃⟩`. -/
noncomputable def cw (M : Idx) : ℂ := sg (M 1 1 + M 3 1 + M 2 2 + M 3 2)

/-- The sign of the sum of column `a`. -/
noncomputable def colSg (a : Fin 3) (M : Idx) : ℂ := sg (M 0 a + M 1 a + M 2 a + M 3 a)

/-- The row permutation `(01)(23)`. -/
def tau1 : Idx ≃ Idx :=
  Function.Involutive.toPerm (fun M => ![M 1, M 0, M 3, M 2]) fun M => by
    funext j; fin_cases j <;> rfl

/-- The row permutation `(02)(13)`. -/
def tau2 : Idx ≃ Idx :=
  Function.Involutive.toPerm (fun M => ![M 2, M 3, M 0, M 1]) fun M => by
    funext j; fin_cases j <;> rfl

/-- The sign change of row 0 on the odd side: `M₀ ↦ −M₀ − e₁`. -/
def nu : Idx ≃ Idx :=
  Function.Involutive.toPerm
    (fun M => ![fun i => -M 0 i - (![1, 0, 0] : Fin 3 → ℤ) i, M 1, M 2, M 3]) fun M => by
    funext j; fin_cases j
    · funext i
      simp
    · rfl
    · rfl
    · rfl

theorem tau1_apply (M : Idx) : tau1 M = ![M 1, M 0, M 3, M 2] := rfl

theorem tau2_apply (M : Idx) : tau2 M = ![M 2, M 3, M 0, M 1] := rfl

theorem nu_apply (M : Idx) :
    nu M = ![fun i => -M 0 i - (![1, 0, 0] : Fin 3 → ℤ) i, M 1, M 2, M 3] := rfl

section Symmetries

variable (Z : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3 → ℤ)

theorem Fs_tau1 (M : Idx) : Fs Z a (tau1 M) = Fs Z a M := by
  rw [Fs_eq, Fs_eq, tau1_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem Fs_tau2 (M : Idx) : Fs Z a (tau2 M) = Fs Z a M := by
  rw [Fs_eq, Fs_eq, tau2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem Fs_nu (M : Idx) : Fs Z ![1, 0, 0] (nu M) = Fs Z ![1, 0, 0] M := by
  rw [Fs_eq, Fs_eq, nu_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have h : (fun i => 2 * (-M 0 i - (![1, 0, 0] : Fin 3 → ℤ) i) + (![1, 0, 0] : Fin 3 → ℤ) i) =
      fun i => -(2 * M 0 i + (![1, 0, 0] : Fin 3 → ℤ) i) := by
    funext i; ring
  rw [h, qTerm_neg]

end Symmetries

theorem cw_tau1 (M : Idx) : cw (tau1 M) = cw M * colSg 1 M := by
  rw [cw, cw, colSg, ← sg_add, tau1_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact sg_congr (by omega)

theorem cw_tau2 (M : Idx) : cw (tau2 M) = cw M * colSg 2 M := by
  rw [cw, cw, colSg, ← sg_add, tau2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact sg_congr (by omega)

theorem colSg_tau1 (a : Fin 3) (M : Idx) : colSg a (tau1 M) = colSg a M := by
  rw [colSg, colSg, tau1_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact sg_congr (by omega)

theorem colSg_tau2 (a : Fin 3) (M : Idx) : colSg a (tau2 M) = colSg a M := by
  rw [colSg, colSg, tau2_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact sg_congr (by omega)

theorem cw_nu (M : Idx) : cw (nu M) = cw M := rfl

theorem colSg_zero_nu (M : Idx) : colSg 0 (nu M) = -colSg 0 M := by
  rw [colSg, colSg, nu_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact sg_congr_neg (by omega)

theorem colSg_one_nu (M : Idx) : colSg 1 (nu M) = colSg 1 M := by
  rw [colSg, colSg, nu_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact sg_congr (by omega)

theorem colSg_two_nu (M : Idx) : colSg 2 (nu M) = colSg 2 M := by
  rw [colSg, colSg, nu_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact sg_congr (by omega)

theorem bdd_cw : Bdd cw := Bdd.sg _

theorem bdd_colSg (a : Fin 3) : Bdd (colSg a) := Bdd.sg _

section Doubling

variable (Z : Matrix (Fin 3) (Fin 3) ℂ) (hZ : (Z.map Complex.im).PosDef) (a : Fin 3 → ℤ)

include hZ in
/-- **Only the `M` with even second column sum contribute**: the factor `1 + (−1)^{σ₁}` doubles. -/
theorem double1 {w : Idx → ℂ} (hw : Bdd w) (hinv : ∀ M, w (tau1 M) = w M) :
    ∑' M, cw M * (w M * (1 + colSg 1 M)) * Fs Z a M = 2 * ∑' M, cw M * w M * Fs Z a M := by
  have h1 : ∀ M, cw M * (w M * (1 + colSg 1 M)) = cw M * w M + cw M * w M * colSg 1 M :=
    fun M => by ring
  simp_rw [h1]
  have hs : ∑' M, cw M * w M * colSg 1 M * Fs Z a M = ∑' M, cw M * w M * Fs Z a M := by
    refine (tsum_weight_equiv Z a tau1 (Fs_tau1 Z a) fun M => ?_).symm
    rw [cw_tau1, hinv]
    ring
  rw [tsum_weight_add Z hZ a (bdd_cw.mul hw) ((bdd_cw.mul hw).mul (bdd_colSg 1)), hs, two_mul]

include hZ in
/-- **Only the `M` with even third column sum contribute.** -/
theorem double2 {w : Idx → ℂ} (hw : Bdd w) (hinv : ∀ M, w (tau2 M) = w M) :
    ∑' M, cw M * (w M * (1 + colSg 2 M)) * Fs Z a M = 2 * ∑' M, cw M * w M * Fs Z a M := by
  have h1 : ∀ M, cw M * (w M * (1 + colSg 2 M)) = cw M * w M + cw M * w M * colSg 2 M :=
    fun M => by ring
  simp_rw [h1]
  have hs : ∑' M, cw M * w M * colSg 2 M * Fs Z a M = ∑' M, cw M * w M * Fs Z a M := by
    refine (tsum_weight_equiv Z a tau2 (Fs_tau2 Z a) fun M => ?_).symm
    rw [cw_tau2, hinv]
    ring
  rw [tsum_weight_add Z hZ a (bdd_cw.mul hw) ((bdd_cw.mul hw).mul (bdd_colSg 2)), hs, two_mul]

include hZ in
/-- The projection to `σ₁ = σ₂ = 0` multiplies a sum with weight `c · w` by 4, if `w` is fixed by
the two row permutations. -/
theorem quadruple {w : Idx → ℂ} (hw : Bdd w) (h1 : ∀ M, w (tau1 M) = w M)
    (h2 : ∀ M, w (tau2 M) = w M) :
    ∑' M, cw M * (w M * (1 + colSg 1 M) * (1 + colSg 2 M)) * Fs Z a M =
      4 * ∑' M, cw M * w M * Fs Z a M := by
  rw [double2 Z hZ a (w := fun M => w M * (1 + colSg 1 M))
    (hw.mul ((Bdd.const 1).add (bdd_colSg 1))) fun M => by rw [h2, colSg_tau2],
    double1 Z hZ a hw h1]
  ring

end Doubling

/-! ## The Hadamard substitution -/

/-- The condition `σ(M) = (1, 0, 0)` on the column sums. -/
def condE (M : Idx) : Prop :=
  (M 0 0 + M 1 0 + M 2 0 + M 3 0) % 2 = 1 ∧ (M 0 1 + M 1 1 + M 2 1 + M 3 1) % 2 = 0 ∧
    (M 0 2 + M 1 2 + M 2 2 + M 3 2) % 2 = 0

/-- The condition `σ(M) = (0, 0, 0)` on the column sums. -/
def condO (M : Idx) : Prop :=
  (M 0 0 + M 1 0 + M 2 0 + M 3 0) % 2 = 0 ∧ (M 0 1 + M 1 1 + M 2 1 + M 3 1) % 2 = 0 ∧
    (M 0 2 + M 1 2 + M 2 2 + M 3 2) % 2 = 0

instance (M : Idx) : Decidable (condE M) := by unfold condE; infer_instance

instance (M : Idx) : Decidable (condO M) := by unfold condO; infer_instance

/-- `M ↦ (HM − 1⊗e₁)/2`. -/
def psi (M : Idx) : Idx := fun j i => (hd M j i - (![1, 0, 0] : Fin 3 → ℤ) i) / 2

/-- `M′ ↦ H(2M′ + 1⊗e₁)/4 = HM′/2 + (the unit at row 0, column 0)`. -/
def psiInv (M : Idx) : Idx := fun j i => hd M j i / 2 + if j = 0 ∧ i = 0 then 1 else 0

theorem weightE (M : Idx) :
    cw M * ((1 - colSg 0 M) * (1 + colSg 1 M) * (1 + colSg 2 M)) =
      8 * if condE M then cw M else 0 := by
  simp only [colSg, one_add_sg, one_sub_sg, condE]
  split_ifs <;> first | ring1 | (exfalso; tauto)

theorem weightO (M : Idx) :
    cw M * ((1 + colSg 0 M) * (1 + colSg 1 M) * (1 + colSg 2 M)) =
      8 * if condO M then cw M else 0 := by
  simp only [colSg, one_add_sg, condO]
  split_ifs <;> first | ring1 | (exfalso; tauto)

theorem hd_psiInv {M : Idx} (h : condO M) :
    hd (psiInv M) = fun j i => 2 * M j i + (![1, 0, 0] : Fin 3 → ℤ) i := by
  obtain ⟨h0, h1, h2⟩ := h
  funext j i
  fin_cases j <;> fin_cases i <;>
    simp [hd, psiInv] <;> omega

theorem condE_psiInv {M : Idx} (h : condO M) : condE (psiInv M) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [psiInv, hd] <;> omega

theorem cw_psiInv {M : Idx} (h : condO M) : cw (psiInv M) = cw M := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [cw, cw]
  refine sg_congr ?_
  simp [psiInv, hd]
  omega

theorem condO_psi {M : Idx} (h : condE M) : condO (psi M) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [psi, hd] <;> omega

theorem psiInv_psi {M : Idx} (h : condE M) : psiInv (psi M) = M := by
  obtain ⟨h0, h1, h2⟩ := h
  funext j i
  fin_cases j <;> fin_cases i <;>
    simp [hd, psiInv, psi] <;> omega

theorem psiInv_injOn {M M' : Idx} (h : condO M) (h' : condO M') (e : psiInv M = psiInv M') :
    M = M' := by
  have e1 := hd_psiInv h
  rw [e, hd_psiInv h'] at e1
  funext j i
  have := congrFun (congrFun e1 j) i
  omega

/-- **The Hadamard substitution**: the sum over `σ(M) = (1,0,0)` on the even side is the sum over
`σ(M) = (0,0,0)` on the odd side. -/
theorem tsum_condE_eq_tsum_condO (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑' M, (if condE M then cw M else 0) * Fs Z ![0, 0, 0] M =
      ∑' M, (if condO M then cw M else 0) * Fs Z ![1, 0, 0] M := by
  have hsupp : ∀ M : Idx, (if condO M then cw M else 0) * Fs Z ![1, 0, 0] M ≠ 0 → condO M :=
    fun M hM => by
      by_contra hc
      exact hM (by rw [ite_eq_right hc, zero_mul])
  refine tsum_eq_tsum_of_ne_zero_bij (fun M => psiInv M.1) ?_ ?_ ?_
  · intro M M' e
    exact Subtype.ext (psiInv_injOn (hsupp M.1 M.2) (hsupp M'.1 M'.2) e)
  · intro M hM
    have hE : condE M := by
      by_contra hc
      exact hM (by simp [hc])
    have hO : condO (psi M) := condO_psi hE
    have hne : (if condO (psi M) then cw (psi M) else 0) * Fs Z ![1, 0, 0] (psi M) ≠ 0 := by
      rw [ite_eq_left hO]
      refine mul_ne_zero ?_ ?_
      · intro h0
        have := norm_sg (psi M 1 1 + psi M 3 1 + psi M 2 2 + psi M 3 2)
        rw [cw] at h0
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      · rw [Fs, F_eq_exp]
        exact Complex.exp_ne_zero _
    exact ⟨⟨psi M, hne⟩, psiInv_psi hE⟩
  · intro M
    have hO : condO M.1 := hsupp M.1 M.2
    have hF : Fs Z ![0, 0, 0] (psiInv M.1) = Fs Z ![1, 0, 0] M.1 := by
      have h1 : Fs Z ![0, 0, 0] (psiInv M.1) = F Z fun j i => 2 * psiInv M.1 j i := by
        rw [Fs]
        congr 1
        funext j i
        fin_cases i <;> simp
      rw [h1, ← F_hd, hd_psiInv hO, Fs]
    rw [ite_eq_left (condE_psiInv hO), ite_eq_left hO, cw_psiInv hO, hF]

/-! ## The relation -/

section Relation

variable {Z : Matrix (Fin 3) (Fin 3) ℂ} (hZ : (Z.map Complex.im).PosDef)

/-- `r₁ = θ[000;000] θ[000;010] θ[000;001] θ[000;011]`. -/
noncomputable def rOne (Z : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  thetaChar Z ![0, 0, 0] ![0, 0, 0] * thetaChar Z ![0, 0, 0] ![0, 1, 0] *
    thetaChar Z ![0, 0, 0] ![0, 0, 1] * thetaChar Z ![0, 0, 0] ![0, 1, 1]

/-- `r₂ = θ[000;100] θ[000;110] θ[000;101] θ[000;111]`. -/
noncomputable def rTwo (Z : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  thetaChar Z ![0, 0, 0] ![1, 0, 0] * thetaChar Z ![0, 0, 0] ![1, 1, 0] *
    thetaChar Z ![0, 0, 0] ![1, 0, 1] * thetaChar Z ![0, 0, 0] ![1, 1, 1]

/-- `r₃ = θ[100;000] θ[100;010] θ[100;001] θ[100;011]`. -/
noncomputable def rThree (Z : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  thetaChar Z ![1, 0, 0] ![0, 0, 0] * thetaChar Z ![1, 0, 0] ![0, 1, 0] *
    thetaChar Z ![1, 0, 0] ![0, 0, 1] * thetaChar Z ![1, 0, 0] ![0, 1, 1]

include hZ in
theorem rOne_eq : rOne Z = ∑' M, cw M * Fs Z ![0, 0, 0] M := by
  rw [rOne, prod_four_thetaChar Z hZ]
  refine tsum_congr fun M => ?_
  rw [cw]
  congr 1
  refine sg_congr ?_
  simp [Fin.sum_univ_three]
  omega

include hZ in
theorem rTwo_eq : rTwo Z = ∑' M, cw M * colSg 0 M * Fs Z ![0, 0, 0] M := by
  rw [rTwo, prod_four_thetaChar Z hZ]
  refine tsum_congr fun M => ?_
  rw [cw, colSg, ← sg_add]
  congr 1
  refine sg_congr ?_
  simp [Fin.sum_univ_three]
  omega

include hZ in
theorem rThree_eq : rThree Z = ∑' M, cw M * Fs Z ![1, 0, 0] M := by
  rw [rThree, prod_four_thetaChar Z hZ]
  refine tsum_congr fun M => ?_
  rw [cw]
  congr 1
  refine sg_congr ?_
  simp [Fin.sum_univ_three]
  omega

/-- On the odd side the sum with the sign of the first column sum vanishes: `M₀ ↦ −M₀ − e₁`. -/
theorem tsum_eps_odd (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑' M, cw M * colSg 0 M * Fs Z ![1, 0, 0] M = 0 := by
  have h := tsum_weight_equiv Z ![1, 0, 0] nu (Fs_nu Z) (w := fun M => cw M * colSg 0 M)
    (w' := fun M => -(cw M * colSg 0 M)) fun M => by rw [cw_nu, colSg_zero_nu]; ring
  simp only [neg_mul, tsum_neg] at h
  exact self_eq_neg.mp h

include hZ in
/-- **The three-term theta relation of genus three**: `r₁ = r₂ + r₃`. -/
theorem riemann_three_term : rOne Z = rTwo Z + rThree Z := by
  -- the even side
  have hE : 4 * (rOne Z - rTwo Z) =
      8 * ∑' M, (if condE M then cw M else 0) * Fs Z ![0, 0, 0] M := by
    rw [← tsum_mul_left]
    simp_rw [← mul_assoc, ← weightE]
    rw [quadruple Z hZ ![0, 0, 0] (w := fun M => 1 - colSg 0 M)
      ((Bdd.const 1).sub (bdd_colSg 0)) (fun M => by rw [colSg_tau1])
      (fun M => by rw [colSg_tau2]), rOne_eq hZ, rTwo_eq hZ,
      ← tsum_weight_sub Z hZ ![0, 0, 0] bdd_cw (bdd_cw.mul (bdd_colSg 0))]
    congr 1
    refine tsum_congr fun M => ?_
    ring
  -- the odd side
  have hO : 4 * rThree Z = 8 * ∑' M, (if condO M then cw M else 0) * Fs Z ![1, 0, 0] M := by
    rw [← tsum_mul_left]
    simp_rw [← mul_assoc, ← weightO]
    rw [quadruple Z hZ ![1, 0, 0] (w := fun M => 1 + colSg 0 M)
      ((Bdd.const 1).add (bdd_colSg 0)) (fun M => by rw [colSg_tau1])
      (fun M => by rw [colSg_tau2]), rThree_eq hZ]
    congr 1
    have h1 : ∀ M, cw M * (1 + colSg 0 M) * Fs Z ![1, 0, 0] M =
        (cw M + cw M * colSg 0 M) * Fs Z ![1, 0, 0] M := fun M => by ring
    simp_rw [h1]
    rw [tsum_weight_add Z hZ ![1, 0, 0] bdd_cw (bdd_cw.mul (bdd_colSg 0)), tsum_eps_odd, add_zero]
  rw [tsum_condE_eq_tsum_condO, ← hO] at hE
  linear_combination hE / 4

end Relation

end TauTrack.Hub.SchottkyGenusThree
