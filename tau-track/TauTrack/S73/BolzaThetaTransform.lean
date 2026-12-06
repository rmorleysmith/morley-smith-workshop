import TauTrack.S73.BolzaTheta
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The theta transformation law, and the orbits of the theta constants at Bolza's `Ω`

S73 (`docs/S73-PLAN.md` §8.23). `BolzaTheta.lean` (§8.22) proved the ten even theta constants
`θ[a; b](Ω)` at Bolza's period matrix non-zero; numerically their moduli take two values, on six
and on four characteristics. Here: the transformation law behind that, and the two values apart.

## The transformation law in genus two

Three kinds of integral symplectic matrix, each with its action on characteristics:

* translations `T_B = [[1, B], [0, 1]]`, `B = [[p, r], [r, s]]`:
  `θ[a; b](Ω + B) = e^{iφ} θ[a; b + Ba + diag B](Ω)` with `φ` real (`θ₂_transl`);
* rotations `R_U = [[U, 0], [0, U⁻ᵀ]]`: `θ[a; b](UΩUᵀ) = θ[Uᵀa; U⁻¹b](Ω)` (`θ₂_rot`);
* the partial inversion `J₁` (the matrix `S` on the first coordinate), for `Ω` in the Siegel
  space with `τ = Ω₁₁`: `θ[a; b](J₁ · Ω) = (−iτ)^{1/2} e^{πi a₁b₁/2} θ[(b₁, a₂); (−a₁, b₂)](Ω)`
  (`θ₂_J1`). The inner sum over `n₁` is a Jacobi theta function, and Mathlib's
  `jacobiTheta₂_functional_equation` (Poisson summation in one variable) inverts it.

With `det Im(M · Ω) = det Im(Ω) / |det(CΩ + D)|²` (`det_im_siegelAction`, from TauCeti's
`Im(M · Ω) = Q⁻ᴴ (Im Ω) Q⁻¹`), the **invariant theta modulus** `det(Im Ω) |θ[a; b](Ω)|⁴`
(`thetaInv`) is carried along: `thetaInv m (M · Ω) = thetaInv (σ m) Ω` (`Covariant`), and
covariance passes to products (`Covariant.mul`). Classically the three kinds generate `Sp₄(ℤ)`,
and the full transformation formula, with its eighth root of unity, is Igusa's; keeping only the
modulus removes the root of unity and the branch of the square root.

## At Bolza's point

* `bolzaSymp_word`: `bolzaSymp = J₁ R_u J₁ R_n T_{E₂₂} R_l T_{E₁₂+E₂₁} R_s` (by `decide`).
* `thetaAbs_pB`, `thetaAbs_pS`: `bolzaSymp` fixes `Ω`, so `|θ_m(Ω)|` is invariant under its
  permutation `(0 1 8 5)(2 7)(3 4 6 9)` of the ten even characteristics (indices of `evenChar`);
  likewise under the swap `(1 2)(4 6)(5 7)`.
* `thetaAbs_orbit_six`, `thetaAbs_orbit_four`: `|θ_m(Ω)|` is constant on
  `{[00; 00], [00; 10], [00; 01], [10; 01], [01; 10], [11; 00]}` and on
  `{[00; 11], [10; 00], [01; 00], [11; 11]}`.
* `thetaAbs_three_lt_zero`: **`|θ[00; 11](Ω)| < |θ[00; 00](Ω)|`**. By the split,
  `θ[00; 00] = P + Q` and `θ[00; 11] = P − Q` with `P = Θ₀₀(τ₁)Θ₀₀(τ₂)` and
  `Q = Θ[½; 0](τ₁)Θ[½; 0](τ₂)`; the difference of the squares is `4 Re(P Q̄)`, positive because
  `Q` points along `e^{πi/3}` and `P` is close to `1` (`re_mul_conj_pos`).
* `thetaAbs_eq_iff`: **the level sets of `|θ_m(Ω)|` are exactly the two orbits.**

## Reading

`bolzaSymp` and the swap generate the whole stabiliser `GL₂(𝔽₃)` of §8.21 [script: 48 elements],
and act on the ten characteristics through `PGL₂(𝔽₃) ≅ S₄` [script: 24 permutations, all of `S₄`
on the four-element orbit]. The even characteristics of a genus-two curve are its splittings of
the six branch points into two triples; for Bolza's curve the branch points are the vertices of
an octahedron, and the octahedral group has two orbits on splittings: the four pairs of opposite
faces, and the six others [hand]. The six and the four here are those orbits.
-/

open Complex Matrix
open scoped Real

namespace TauTrack.S73.BolzaThetaTransform

open BolzaTheta

/-! ## Coordinates and summability on the Siegel space -/

theorem quadForm (v : Fin 2 → ℂ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    v ⬝ᵥ Ω *ᵥ v = Ω 0 0 * v 0 ^ 2 + (Ω 0 1 + Ω 1 0) * v 0 * v 1 + Ω 1 1 * v 1 ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem linForm (v : Fin 2 → ℂ) (b : Fin 2 → ℝ) :
    (v ⬝ᵥ fun i => (b i : ℂ)) = v 0 * b 0 + v 1 * b 1 := by
  simp only [dotProduct, Fin.sum_univ_two]

theorem shiftPt_zero (a : Fin 2 → ℝ) (n : ℤ × ℤ) :
    shiftPt a n 0 = (((n.1 : ℝ) + a 0 / 2 : ℝ) : ℂ) := by
  simp [shiftPt]

theorem shiftPt_one (a : Fin 2 → ℝ) (n : ℤ × ℤ) :
    shiftPt a n 1 = (((n.2 : ℝ) + a 1 / 2 : ℝ) : ℂ) := by
  simp [shiftPt]

theorem norm_thTerm2 (a b : Fin 2 → ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) (n : ℤ × ℤ) :
    ‖thTerm2 a b Ω n‖ = Real.exp (-π * ((Ω 0 0).im * ((n.1 : ℝ) + a 0 / 2) ^ 2 +
      ((Ω 0 1).im + (Ω 1 0).im) * ((n.1 : ℝ) + a 0 / 2) * ((n.2 : ℝ) + a 1 / 2) +
        (Ω 1 1).im * ((n.2 : ℝ) + a 1 / 2) ^ 2)) := by
  rw [thTerm2, Complex.norm_exp, quadForm, linForm, shiftPt_zero, shiftPt_one]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two]
  ring

/-- A positive definite binary form dominates `ε (x² + y²)`, `ε = (ps − r²)/(p + s)`. -/
theorem quad_lower {p r s : ℝ} (hp : 0 < p) (hd : 0 < p * s - r ^ 2) (x y : ℝ) :
    (p * s - r ^ 2) / (p + s) * (x ^ 2 + y ^ 2) ≤ p * x ^ 2 + 2 * r * x * y + s * y ^ 2 := by
  have hs : 0 < s := by
    rcases lt_or_ge 0 s with h | h
    · exact h
    · nlinarith [mul_le_mul_of_nonneg_left h hp.le, sq_nonneg r]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (p * x + r * y), sq_nonneg (r * x + s * y)]

theorem im_symm {Ω : Matrix (Fin 2) (Fin 2) ℂ} (hΩ : Ω ∈ TauCeti.SiegelUpperHalfSpace 2) :
    Ω 1 0 = Ω 0 1 := by
  conv_rhs => rw [← TauCeti.SiegelUpperHalfSpace.transpose_eq hΩ]
  rfl

theorem im_pos {Ω : Matrix (Fin 2) (Fin 2) ℂ} (hΩ : Ω ∈ TauCeti.SiegelUpperHalfSpace 2) :
    0 < (Ω 0 0).im ∧ 0 < (Ω 0 0).im * (Ω 1 1).im - (Ω 0 1).im ^ 2 := by
  have hY := TauCeti.SiegelUpperHalfSpace.posDef_im hΩ
  refine ⟨by simpa using hY.diag_pos (i := 0), ?_⟩
  have h := hY.det_pos
  rw [det_fin_two] at h
  simpa [im_symm hΩ, sq] using h

/-- **The genus-two theta series converges on the Siegel space.** -/
theorem summable_thTerm2 (a b : Fin 2 → ℝ) {Ω : Matrix (Fin 2) (Fin 2) ℂ}
    (hΩ : Ω ∈ TauCeti.SiegelUpperHalfSpace 2) : Summable (thTerm2 a b Ω) := by
  obtain ⟨hp, hd⟩ := im_pos hΩ
  have hs : 0 < (Ω 1 1).im := by
    rcases lt_or_ge 0 (Ω 1 1).im with h | h
    · exact h
    · nlinarith [mul_le_mul_of_nonneg_left h hp.le, sq_nonneg (Ω 0 1).im]
  set ε := ((Ω 0 0).im * (Ω 1 1).im - (Ω 0 1).im ^ 2) / ((Ω 0 0).im + (Ω 1 1).im) with hε_def
  have hε : 0 < ε := div_pos hd (by linarith)
  have hτ : 0 < (I * (ε : ℂ)).im := by simpa using hε
  have h1 := summable_norm_iff.2 (hasSum_thTerm (a 0 / 2) 0 hτ).summable
  have h2 := summable_norm_iff.2 (hasSum_thTerm (a 1 / 2) 0 hτ).summable
  refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)) fun k => ?_
  rw [norm_thTerm2, norm_thTerm, norm_thTerm, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hq := quad_lower hp hd ((k.1 : ℝ) + a 0 / 2) ((k.2 : ℝ) + a 1 / 2)
  rw [im_symm hΩ]
  have him : (I * (ε : ℂ)).im = ε := by simp
  rw [him]
  nlinarith [mul_le_mul_of_nonneg_left hq Real.pi_pos.le]

/-! ## Shifting the characteristic by `2` -/

theorem θ₂_add_two_left (a b : Fin 2 → ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2 → ℤ) :
    θ₂ (fun i => a i + 2 * k i) b Ω = θ₂ a b Ω := by
  rw [θ₂, θ₂, ← (Equiv.addRight (k 0, k 1)).tsum_eq (thTerm2 a b Ω)]
  refine tsum_congr fun n => ?_
  have h : shiftPt (fun i => a i + 2 * k i) n = shiftPt a (n + (k 0, k 1)) := by
    ext i
    fin_cases i <;> simp [shiftPt] <;> ring
  simp only [thTerm2, Equiv.coe_addRight, h]

theorem θ₂_add_two_right (a b : Fin 2 → ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2 → ℤ) :
    θ₂ a (fun i => b i + 2 * k i) Ω =
      cexp (((π * (a 0 * k 0 + a 1 * k 1) : ℝ) : ℂ) * I) * θ₂ a b Ω := by
  rw [θ₂, θ₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [thTerm2, thTerm2, linForm, linForm, ← Complex.exp_add]
  have key : π * I * (shiftPt a n ⬝ᵥ Ω *ᵥ shiftPt a n) + π * I * (shiftPt a n 0 *
      ((b 0 + 2 * k 0 : ℝ) : ℂ) + shiftPt a n 1 * ((b 1 + 2 * k 1 : ℝ) : ℂ)) =
      (((π * (a 0 * k 0 + a 1 * k 1) : ℝ) : ℂ) * I + (π * I * (shiftPt a n ⬝ᵥ Ω *ᵥ shiftPt a n) +
        π * I * (shiftPt a n 0 * b 0 + shiftPt a n 1 * b 1))) +
          ((n.1 * k 0 + n.2 * k 1 : ℤ) : ℂ) * (2 * π * I) := by
    rw [shiftPt_zero, shiftPt_one]
    push_cast
    ring
  rw [key, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The cast of an integer characteristic. -/
def castR (a : Fin 2 → ℤ) : Fin 2 → ℝ := fun i => (a i : ℝ)

/-- **`|θ[a; b]|` depends on `(a, b)` mod `2` only.** -/
theorem norm_θ₂_congr {a a' b b' : Fin 2 → ℤ} (ha : ∀ i, 2 ∣ a' i - a i)
    (hb : ∀ i, 2 ∣ b' i - b i) (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖θ₂ (castR a') (castR b') Ω‖ = ‖θ₂ (castR a) (castR b) Ω‖ := by
  choose k hk using ha
  choose l hl using hb
  have ea : castR a' = fun i => castR a i + 2 * k i := by
    funext i
    have := congrArg (fun z : ℤ => (z : ℝ)) (hk i)
    simp only [castR] at this ⊢
    push_cast at this
    linarith
  have eb : castR b' = fun i => castR b i + 2 * l i := by
    funext i
    have := congrArg (fun z : ℤ => (z : ℝ)) (hl i)
    simp only [castR] at this ⊢
    push_cast at this
    linarith
  rw [ea, eb, θ₂_add_two_left, θ₂_add_two_right, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul]

/-! ## Translations -/

theorem cexp_eq_of_eq_add {x y : ℂ} (m : ℤ) (h : x = y + m * (2 * π * I)) : cexp x = cexp y := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The translation `[[1, B], [0, 1]]`, `B = [[p, r], [r, s]]`. -/
def transl (p r s : ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks 1 !![p, r; r, s] 0 1

theorem transl_mem (p r s : ℤ) : transl p r s ∈ symplecticGroup (Fin 2) ℤ := by
  rw [SymplecticGroup.mem_iff]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [transl, J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- **Translation law**: `θ[a; b](Ω + B) = e^{iφ} θ[a; b + Ba + diag B](Ω)`, `φ` real. -/
theorem θ₂_transl (a b : Fin 2 → ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) (p r s : ℤ) :
    θ₂ a b (Ω + (!![p, r; r, s] : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℂ)) =
      cexp (((-π * ((p * a 0 ^ 2 + 2 * r * a 0 * a 1 + s * a 1 ^ 2) / 4 +
        (p * a 0 + s * a 1) / 2) : ℝ) : ℂ) * I) *
        θ₂ a ![b 0 + p * a 0 + r * a 1 + p, b 1 + r * a 0 + s * a 1 + s] Ω := by
  rw [θ₂, θ₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  obtain ⟨k0, hk0⟩ := Int.even_mul_pred_self n.1
  obtain ⟨k1, hk1⟩ := Int.even_mul_pred_self n.2
  have h0 : (n.1 : ℂ) * ((n.1 : ℂ) - 1) = k0 + k0 := by exact_mod_cast hk0
  have h1 : (n.2 : ℂ) * ((n.2 : ℂ) - 1) = k1 + k1 := by exact_mod_cast hk1
  simp only [thTerm2]
  rw [← Complex.exp_add]
  apply cexp_eq_of_eq_add (p * k0 + s * k1 + r * n.1 * n.2)
  rw [quadForm, quadForm, linForm, linForm, shiftPt_zero, shiftPt_one]
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  linear_combination (π * I * p) * h0 + (π * I * s) * h1

theorem norm_θ₂_transl (a b : Fin 2 → ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) (p r s : ℤ) :
    ‖θ₂ a b (TauCeti.siegelAction (transl p r s) Ω)‖ =
      ‖θ₂ a ![b 0 + p * a 0 + r * a 1 + p, b 1 + r * a 0 + s * a 1 + s] Ω‖ := by
  rw [transl, TauCeti.siegelAction_translation, θ₂_transl, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ## Rotations -/

/-- The rotation `[[U, 0], [0, Vᵀ]]`, `UV = 1`: it sends `Ω` to `UΩUᵀ`. -/
def rot (U V : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks U 0 0 Vᵀ

theorem rot_mem {U V : Matrix (Fin 2) (Fin 2) ℤ} (h : U * V = 1) :
    rot U V ∈ symplecticGroup (Fin 2) ℤ := by
  have h' : Vᵀ * Uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  rw [SymplecticGroup.mem_iff, rot, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp [h, h']

theorem siegelFactor_rot (U V : Matrix (Fin 2) (Fin 2) ℤ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    TauCeti.siegelFactor (rot U V) Ω = (V.map ((↑) : ℤ → ℂ))ᵀ := by
  simp [TauCeti.siegelFactor_def, rot, fromBlocks_map, transpose_map]

theorem siegelAction_rot {U V : Matrix (Fin 2) (Fin 2) ℤ} (h : U * V = 1)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    TauCeti.siegelAction (rot U V) Ω = U.map ((↑) : ℤ → ℂ) * Ω * (U.map ((↑) : ℤ → ℂ))ᵀ := by
  have hinv : ((V.map ((↑) : ℤ → ℂ))ᵀ)⁻¹ = (U.map ((↑) : ℤ → ℂ))ᵀ := by
    apply inv_eq_right_inv
    rw [← transpose_mul, ← Matrix.map_mul_intCast, h]
    simp
  rw [TauCeti.siegelAction_def, siegelFactor_rot, hinv]
  simp [TauCeti.siegelNumerator_def, rot, fromBlocks_map]

/-- **Rotation law**: `θ[a; b](UΩUᵀ) = θ[Uᵀa; U⁻¹b](Ω)`. -/
theorem θ₂_rot {U V : Matrix (Fin 2) (Fin 2) ℤ} (h : U * V = 1) (a b : Fin 2 → ℝ)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    θ₂ a b (U.map ((↑) : ℤ → ℂ) * Ω * (U.map ((↑) : ℤ → ℂ))ᵀ) =
      θ₂ ![U 0 0 * a 0 + U 1 0 * a 1, U 0 1 * a 0 + U 1 1 * a 1]
        ![V 0 0 * b 0 + V 0 1 * b 1, V 1 0 * b 0 + V 1 1 * b 1] Ω := by
  have h' : V * U = 1 := mul_eq_one_comm.1 h
  have h00 : U 0 0 * V 0 0 + U 0 1 * V 1 0 = 1 := by
    have : ∑ k, U 0 k * V k 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := congrFun (congrFun h 0) 0
    simpa [Fin.sum_univ_two] using this
  have h01 : U 0 0 * V 0 1 + U 0 1 * V 1 1 = 0 := by
    have : ∑ k, U 0 k * V k 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := congrFun (congrFun h 0) 1
    simpa [Fin.sum_univ_two] using this
  have h10 : U 1 0 * V 0 0 + U 1 1 * V 1 0 = 0 := by
    have : ∑ k, U 1 k * V k 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := congrFun (congrFun h 1) 0
    simpa [Fin.sum_univ_two] using this
  have h11 : U 1 0 * V 0 1 + U 1 1 * V 1 1 = 1 := by
    have : ∑ k, U 1 k * V k 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := congrFun (congrFun h 1) 1
    simpa [Fin.sum_univ_two] using this
  have g00 : V 0 0 * U 0 0 + V 0 1 * U 1 0 = 1 := by
    have : ∑ k, V 0 k * U k 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := congrFun (congrFun h' 0) 0
    simpa [Fin.sum_univ_two] using this
  have g01 : V 0 0 * U 0 1 + V 0 1 * U 1 1 = 0 := by
    have : ∑ k, V 0 k * U k 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := congrFun (congrFun h' 0) 1
    simpa [Fin.sum_univ_two] using this
  have g10 : V 1 0 * U 0 0 + V 1 1 * U 1 0 = 0 := by
    have : ∑ k, V 1 k * U k 0 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := congrFun (congrFun h' 1) 0
    simpa [Fin.sum_univ_two] using this
  have g11 : V 1 0 * U 0 1 + V 1 1 * U 1 1 = 1 := by
    have : ∑ k, V 1 k * U k 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := congrFun (congrFun h' 1) 1
    simpa [Fin.sum_univ_two] using this
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun n => (U 0 0 * n.1 + U 1 0 * n.2, U 0 1 * n.1 + U 1 1 * n.2)
      invFun := fun n => (V 0 0 * n.1 + V 1 0 * n.2, V 0 1 * n.1 + V 1 1 * n.2)
      left_inv := fun n => by
        ext
        · simp only
          linear_combination n.1 * h00 + n.2 * h10
        · simp only
          linear_combination n.1 * h01 + n.2 * h11
      right_inv := fun n => by
        ext
        · simp only
          linear_combination n.1 * g00 + n.2 * g10
        · simp only
          linear_combination n.1 * g01 + n.2 * g11 }
  set a' : Fin 2 → ℝ := ![U 0 0 * a 0 + U 1 0 * a 1, U 0 1 * a 0 + U 1 1 * a 1]
  set b' : Fin 2 → ℝ := ![V 0 0 * b 0 + V 0 1 * b 1, V 1 0 * b 0 + V 1 1 * b 1]
  rw [θ₂, θ₂, ← e.tsum_eq (thTerm2 a' b' Ω)]
  refine tsum_congr fun n => ?_
  have c00 : (U 0 0 : ℂ) * V 0 0 + U 0 1 * V 1 0 = 1 := by exact_mod_cast h00
  have c01 : (U 0 0 : ℂ) * V 0 1 + U 0 1 * V 1 1 = 0 := by exact_mod_cast h01
  have c10 : (U 1 0 : ℂ) * V 0 0 + U 1 1 * V 1 0 = 0 := by exact_mod_cast h10
  have c11 : (U 1 0 : ℂ) * V 0 1 + U 1 1 * V 1 1 = 1 := by exact_mod_cast h11
  simp only [thTerm2]
  refine congrArg cexp ?_
  rw [quadForm, quadForm, linForm, linForm, shiftPt_zero, shiftPt_one, shiftPt_zero, shiftPt_one]
  simp only [e, Equiv.coe_fn_mk, a', b', Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
    Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination (-(π * I * ((n.1 : ℂ) + a 0 / 2) * b 0)) * c00 -
    (π * I * ((n.1 : ℂ) + a 0 / 2) * b 1) * c01 - (π * I * ((n.2 : ℂ) + a 1 / 2) * b 0) * c10 -
    (π * I * ((n.2 : ℂ) + a 1 / 2) * b 1) * c11

/-! ## The partial inversion -/

/-- **The partial inversion** `J₁ = [[E₂₂, −E₁₁], [E₁₁, E₂₂]]`: `S = [[0, −1], [1, 0]]` on the
first coordinate. -/
def J1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks !![0, 0; 0, 1] !![-1, 0; 0, 0] !![1, 0; 0, 0] !![0, 0; 0, 1]

theorem J1_mem : J1 ∈ symplecticGroup (Fin 2) ℤ := by
  rw [SymplecticGroup.mem_iff]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [J1, J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem siegelFactor_J1 (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    TauCeti.siegelFactor J1 Ω = !![Ω 0 0, Ω 0 1; 0, 1] := by
  rw [TauCeti.siegelFactor_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J1, fromBlocks_map, Matrix.mul_apply, Fin.sum_univ_two]

theorem siegelNumerator_J1 (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    TauCeti.siegelNumerator J1 Ω = !![-1, 0; Ω 1 0, Ω 1 1] := by
  rw [TauCeti.siegelNumerator_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J1, fromBlocks_map, Matrix.mul_apply, Fin.sum_univ_two]

/-- `J₁ · [[τ, z], [z', τ']] = [[−1/τ, z/τ], [z'/τ, τ' − z'z/τ]]`. -/
theorem siegelAction_J1 {Ω : Matrix (Fin 2) (Fin 2) ℂ} (h0 : Ω 0 0 ≠ 0) :
    TauCeti.siegelAction J1 Ω =
      !![-1 / Ω 0 0, Ω 0 1 / Ω 0 0; Ω 1 0 / Ω 0 0, Ω 1 1 - Ω 1 0 * Ω 0 1 / Ω 0 0] := by
  have hinv : (!![Ω 0 0, Ω 0 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      !![1 / Ω 0 0, -Ω 0 1 / Ω 0 0; 0, 1] := by
    apply inv_eq_right_inv
    rw [mul_fin_two, one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0]
    field_simp
    ring
  rw [TauCeti.siegelAction_def, siegelFactor_J1, siegelNumerator_J1, hinv, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  ring

/-- `∑_{n ∈ ℤ²} f(n) = ∑_{n₂} ∑_{n₁} f(n₁, n₂)`. -/
theorem tsum_swap {f : ℤ × ℤ → ℂ} (hf : Summable f) :
    ∑' n, f n = ∑' n₂ : ℤ, ∑' n₁ : ℤ, f (n₁, n₂) := by
  have h2 : Summable (f ∘ Equiv.prodComm ℤ ℤ) := hf.comp_injective (Equiv.prodComm ℤ ℤ).injective
  calc ∑' n, f n = ∑' n, (f ∘ Equiv.prodComm ℤ ℤ) n := ((Equiv.prodComm ℤ ℤ).tsum_eq f).symm
    _ = ∑' n₂ : ℤ, ∑' n₁ : ℤ, (f ∘ Equiv.prodComm ℤ ℤ) (n₂, n₁) := h2.tsum_prod
    _ = ∑' n₂ : ℤ, ∑' n₁ : ℤ, f (n₁, n₂) := rfl

/-- **Partial inversion law**: for `Ω = [[τ, z], [z, τ']]` in the Siegel space,
`θ[a; b](J₁ · Ω) = (−iτ)^{1/2} e^{πi a₁b₁/2} θ[(b₁, a₂); (−a₁, b₂)](Ω)`. Poisson summation in the
first variable, by Mathlib's `jacobiTheta₂_functional_equation`. -/
theorem θ₂_J1 (a b : Fin 2 → ℝ) {Ω : Matrix (Fin 2) (Fin 2) ℂ}
    (hΩ : Ω ∈ TauCeti.SiegelUpperHalfSpace 2) :
    θ₂ a b (TauCeti.siegelAction J1 Ω) = (-I * Ω 0 0) ^ (1 / 2 : ℂ) *
      cexp (π * I * a 0 * b 0 / 2) * θ₂ ![b 0, a 1] ![-a 0, b 1] Ω := by
  have hΩ' := TauCeti.siegelAction_mem J1_mem hΩ
  have hτ : 0 < (Ω 0 0).im := (im_pos hΩ).1
  have h0 : Ω 0 0 ≠ 0 := fun h => by rw [h, Complex.zero_im] at hτ; exact lt_irrefl _ hτ
  have hsym := im_symm hΩ
  rw [siegelAction_J1 h0, hsym] at hΩ'
  rw [siegelAction_J1 h0, hsym, θ₂, θ₂, tsum_swap (summable_thTerm2 a b hΩ'),
    tsum_swap (summable_thTerm2 _ _ hΩ), ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  set τ := Ω 0 0 with hτdef
  set z := Ω 0 1 with hzdef
  set τ' := Ω 1 1 with hτ'def
  set s := (-I * τ) ^ (1 / 2 : ℂ) with hsdef
  have hs : s ≠ 0 := by
    rw [hsdef, Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h, -⟩
    exact h0 (by simpa using h)
  set x1 : ℂ := (m : ℂ) + a 1 / 2 with hx1
  set u : ℂ := a 0 / 2 - z * x1 with hu
  set v : ℂ := b 0 / 2 with hv
  set σ : ℂ := -1 / τ with hσ
  set Z : ℂ := -u + v * τ with hZ
  set P := cexp (π * I * τ' * x1 ^ 2 + π * I * x1 * b 1 + π * I * z * x1 * b 0 +
    π * I * σ * u ^ 2 + 2 * π * I * u * v) with hP
  -- the inner sum is a Jacobi theta function
  have step1 : ∀ n : ℤ, thTerm2 a b !![-1 / τ, z / τ; z / τ, τ' - z * z / τ] (n, m) =
      P * jacobiTheta₂_term n (u * σ + v) σ := fun n => by
    rw [thTerm2, jacobiTheta₂_term, hP, ← Complex.exp_add]
    refine congrArg cexp ?_
    rw [quadForm, linForm, shiftPt_zero, shiftPt_one]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hu, hv, hσ, hx1]
    push_cast
    field_simp
    ring
  have step2 : jacobiTheta₂ (u * σ + v) σ = s * cexp (π * I * Z ^ 2 / τ) * jacobiTheta₂ Z τ := by
    have FE := jacobiTheta₂_functional_equation Z τ
    have hZτ : Z / τ = u * σ + v := by
      rw [hZ, hσ]
      field_simp
    rw [hZτ, ← hσ, ← hsdef] at FE
    rw [FE, show s * cexp (π * I * Z ^ 2 / τ) * (1 / s * cexp (-π * I * Z ^ 2 / τ) *
        jacobiTheta₂ (u * σ + v) σ) = (s * (1 / s)) * (cexp (π * I * Z ^ 2 / τ) *
        cexp (-π * I * Z ^ 2 / τ)) * jacobiTheta₂ (u * σ + v) σ by ring, ← Complex.exp_add,
      mul_one_div_cancel hs, show π * I * Z ^ 2 / τ + -π * I * Z ^ 2 / τ = 0 by ring,
      Complex.exp_zero, one_mul, one_mul]
  have step3 : ∀ k : ℤ, P * (s * cexp (π * I * Z ^ 2 / τ) * jacobiTheta₂_term k Z τ) =
      s * cexp (π * I * a 0 * b 0 / 2) * thTerm2 ![b 0, a 1] ![-a 0, b 1] Ω (k, m) := fun k => by
    rw [show P * (s * cexp (π * I * Z ^ 2 / τ) * jacobiTheta₂_term k Z τ) =
      s * (P * cexp (π * I * Z ^ 2 / τ) * jacobiTheta₂_term k Z τ) by ring, mul_assoc s]
    refine congrArg (s * ·) ?_
    rw [hP, jacobiTheta₂_term, thTerm2, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine congrArg cexp ?_
    rw [quadForm, linForm, shiftPt_zero, shiftPt_one, hsym]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hZ, hu, hv, hσ, hx1]
    push_cast
    field_simp
    ring
  calc ∑' n : ℤ, thTerm2 a b !![-1 / τ, z / τ; z / τ, τ' - z * z / τ] (n, m)
      = P * jacobiTheta₂ (u * σ + v) σ := by
        simp_rw [step1]
        rw [tsum_mul_left]
        rfl
    _ = ∑' k : ℤ, P * (s * cexp (π * I * Z ^ 2 / τ) * jacobiTheta₂_term k Z τ) := by
        rw [step2, jacobiTheta₂, tsum_mul_left, tsum_mul_left]
    _ = _ := by
        simp_rw [step3]
        rw [tsum_mul_left]

theorem norm_θ₂_J1 (a b : Fin 2 → ℝ) {Ω : Matrix (Fin 2) (Fin 2) ℂ}
    (hΩ : Ω ∈ TauCeti.SiegelUpperHalfSpace 2) :
    ‖θ₂ a b (TauCeti.siegelAction J1 Ω)‖ ^ 4 =
      Complex.normSq (Ω 0 0) * ‖θ₂ ![b 0, a 1] ![-a 0, b 1] Ω‖ ^ 4 := by
  have he : cexp (π * I * a 0 * b 0 / 2) = cexp (((π * a 0 * b 0 / 2 : ℝ) : ℂ) * I) := by
    congr 1
    push_cast
    ring
  have hs : ‖(-I * Ω 0 0) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω 0 0‖ := by
    rw [← norm_pow, ← Complex.cpow_nat_mul]
    norm_num
  rw [θ₂_J1 a b hΩ, he, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow,
    show ‖(-I * Ω 0 0) ^ (1 / 2 : ℂ)‖ ^ 4 = (‖(-I * Ω 0 0) ^ (1 / 2 : ℂ)‖ ^ 2) ^ 2 by ring, hs,
    Complex.normSq_eq_norm_sq]

/-! ## The invariant `det(Im Ω) |θ|⁴` -/

/-- `det Im(M · Ω) = det Im(Ω) / |det(CΩ + D)|²`, from TauCeti's `Im(M · Ω) = Q⁻ᴴ (Im Ω) Q⁻¹`. -/
theorem det_im_siegelAction {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ}
    (hM : M ∈ symplecticGroup (Fin 2) ℤ) {Ω : Matrix (Fin 2) (Fin 2) ℂ}
    (hΩ : Ω ∈ TauCeti.SiegelUpperHalfSpace 2) :
    ((TauCeti.siegelAction M Ω).map Complex.im).det =
      (Ω.map Complex.im).det / Complex.normSq (TauCeti.siegelFactor M Ω).det := by
  have h := congrArg Matrix.det (TauCeti.siegelAction_map_im_map_ofReal hM hΩ)
  have hq : (TauCeti.siegelFactor M Ω).det ≠ 0 := (TauCeti.isUnit_det_siegelFactor hM hΩ).ne_zero
  have hd : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, (X.map ((↑) : ℝ → ℂ)).det = (X.det : ℂ) := fun X => by
    rw [det_fin_two, det_fin_two]
    simp
  rw [det_mul, det_mul, det_conjTranspose, det_nonsing_inv, Ring.inverse_eq_inv, hd, hd] at h
  apply Complex.ofReal_injective
  rw [h, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, star_inv₀, Complex.star_def]
  have hc : (starRingEnd ℂ) (TauCeti.siegelFactor M Ω).det ≠ 0 := (map_ne_zero _).2 hq
  field_simp

/-- **The invariant theta modulus** `det(Im Ω) · |θ[a; b](Ω)|⁴`. -/
noncomputable def thetaInv (a b : Fin 2 → ℝ) (Ω : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (Ω.map Complex.im).det * ‖θ₂ a b Ω‖ ^ 4

/-- Integer theta characteristics `(a, b)`. -/
abbrev Chr := (Fin 2 → ℤ) × (Fin 2 → ℤ)

noncomputable def thetaInvZ (m : Chr) (Ω : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  thetaInv (castR m.1) (castR m.2) Ω

/-- **Covariance**: `M` is symplectic and `thetaInv m (M · Ω) = thetaInv (σ m) Ω` on the
Siegel space. -/
def Covariant (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (σ : Chr → Chr) : Prop :=
  M ∈ symplecticGroup (Fin 2) ℤ ∧ ∀ Ω ∈ TauCeti.SiegelUpperHalfSpace 2, ∀ m : Chr,
    thetaInvZ m (TauCeti.siegelAction M Ω) = thetaInvZ (σ m) Ω

theorem Covariant.mul {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ} {σ τ : Chr → Chr}
    (hM : Covariant M σ) (hN : Covariant N τ) : Covariant (M * N) (τ ∘ σ) :=
  ⟨(symplecticGroup (Fin 2) ℤ).mul_mem hM.1 hN.1, fun Ω hΩ m => by
    rw [TauCeti.siegelAction_mul hN.1 hΩ, hM.2 _ (TauCeti.siegelAction_mem hN.1 hΩ), hN.2 _ hΩ]
    rfl⟩

theorem covariant_of_norm {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ} {σ : Chr → Chr}
    (hM : M ∈ symplecticGroup (Fin 2) ℤ)
    (h : ∀ Ω ∈ TauCeti.SiegelUpperHalfSpace 2, ∀ m : Chr,
      ‖θ₂ (castR m.1) (castR m.2) (TauCeti.siegelAction M Ω)‖ ^ 4 =
        Complex.normSq (TauCeti.siegelFactor M Ω).det *
          ‖θ₂ (castR (σ m).1) (castR (σ m).2) Ω‖ ^ 4) :
    Covariant M σ :=
  ⟨hM, fun Ω hΩ m => by
    have hq : Complex.normSq (TauCeti.siegelFactor M Ω).det ≠ 0 :=
      (Complex.normSq_pos.2 (TauCeti.isUnit_det_siegelFactor hM hΩ).ne_zero).ne'
    rw [thetaInvZ, thetaInvZ, thetaInv, thetaInv, det_im_siegelAction hM hΩ, h Ω hΩ m]
    field_simp⟩

/-! ## The three kinds of generator act on characteristics -/

/-- Translation: `(a, b) ↦ (a, b + Ba + diag B)`. -/
def σT (p r s : ℤ) (m : Chr) : Chr :=
  (m.1, ![m.2 0 + p * m.1 0 + r * m.1 1 + p, m.2 1 + r * m.1 0 + s * m.1 1 + s])

/-- Rotation: `(a, b) ↦ (Uᵀa, Vb)`. -/
def σR (U V : Matrix (Fin 2) (Fin 2) ℤ) (m : Chr) : Chr :=
  (![U 0 0 * m.1 0 + U 1 0 * m.1 1, U 0 1 * m.1 0 + U 1 1 * m.1 1],
    ![V 0 0 * m.2 0 + V 0 1 * m.2 1, V 1 0 * m.2 0 + V 1 1 * m.2 1])

/-- Partial inversion: `(a, b) ↦ ((b₁, a₂), (−a₁, b₂))`. -/
def σJ (m : Chr) : Chr := (![m.2 0, m.1 1], ![-m.1 0, m.2 1])

theorem covariant_transl (p r s : ℤ) : Covariant (transl p r s) (σT p r s) := by
  refine covariant_of_norm (transl_mem p r s) fun Ω _ m => ?_
  have e : castR (σT p r s m).2 = ![castR m.2 0 + p * castR m.1 0 + r * castR m.1 1 + p,
      castR m.2 1 + r * castR m.1 0 + s * castR m.1 1 + s] := by
    funext i
    fin_cases i <;> simp [castR, σT]
  rw [norm_θ₂_transl, transl, TauCeti.siegelFactor_translation, det_one, Complex.normSq_one,
    one_mul, e]
  rfl

theorem covariant_rot {U V : Matrix (Fin 2) (Fin 2) ℤ} (h : U * V = 1) :
    Covariant (rot U V) (σR U V) := by
  refine covariant_of_norm (rot_mem h) fun Ω _ m => ?_
  have hdet : V.det * U.det = 1 := by rw [← det_mul, mul_eq_one_comm.1 h, det_one]
  have hn : Complex.normSq (TauCeti.siegelFactor (rot U V) Ω).det = 1 := by
    rw [siegelFactor_rot, det_transpose, det_fin_two]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with hv | hv <;>
      · rw [det_fin_two] at hv
        simp only [Matrix.map_apply]
        rw [show ((V 0 0 : ℂ) * V 1 1 - V 0 1 * V 1 0) = ((V 0 0 * V 1 1 - V 0 1 * V 1 0 : ℤ) : ℂ)
          by push_cast; ring, hv]
        simp
  have e1 : castR (σR U V m).1 = ![U 0 0 * castR m.1 0 + U 1 0 * castR m.1 1,
      U 0 1 * castR m.1 0 + U 1 1 * castR m.1 1] := by
    funext i
    fin_cases i <;> simp [castR, σR]
  have e2 : castR (σR U V m).2 = ![V 0 0 * castR m.2 0 + V 0 1 * castR m.2 1,
      V 1 0 * castR m.2 0 + V 1 1 * castR m.2 1] := by
    funext i
    fin_cases i <;> simp [castR, σR]
  rw [siegelAction_rot h, θ₂_rot h, hn, one_mul, e1, e2]

theorem covariant_J1 : Covariant J1 σJ := by
  refine covariant_of_norm J1_mem fun Ω hΩ m => ?_
  have e1 : castR (σJ m).1 = ![castR m.2 0, castR m.1 1] := by
    funext i
    fin_cases i <;> simp [castR, σJ]
  have e2 : castR (σJ m).2 = ![-castR m.1 0, castR m.2 1] := by
    funext i
    fin_cases i <;> simp [castR, σJ]
  rw [norm_θ₂_J1 _ _ hΩ, siegelFactor_J1, det_fin_two_of, mul_one, mul_zero, sub_zero, e1, e2]

/-! ## Bolza's point: a word for `bolzaSymp`, and the orbits of the ten theta constants -/

def Uu : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
def Vu : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
def Un : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, 1]
def Ul : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]
def Vl : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
def Us : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem Uu_mul : Uu * Vu = 1 := by decide
theorem Un_mul : Un * Un = 1 := by decide
theorem Ul_mul : Ul * Vl = 1 := by decide
theorem Us_mul : Us * Us = 1 := by decide

/-- **`bolzaSymp` as a word** in a partial inversion, translations and rotations:
`J₁ · R_u · J₁ · R_n · T_{E₂₂} · R_l · T_{E₁₂ + E₂₁} · R_s`. -/
theorem bolzaSymp_word : BolzaPeriod.bolzaSymp =
    J1 * rot Uu Vu * J1 * rot Un Un * transl 0 0 1 * rot Ul Vl * transl 0 1 0 * rot Us Us := by
  decide

/-- The action of `bolzaSymp` on characteristics, read off the word. -/
def σB : Chr → Chr :=
  σR Us Us ∘ σT 0 1 0 ∘ σR Ul Vl ∘ σT 0 0 1 ∘ σR Un Un ∘ σJ ∘ σR Uu Vu ∘ σJ

theorem covariant_bolza : Covariant BolzaPeriod.bolzaSymp σB := by
  rw [bolzaSymp_word]
  exact ((((((covariant_J1.mul (covariant_rot Uu_mul)).mul covariant_J1).mul
    (covariant_rot Un_mul)).mul (covariant_transl 0 0 1)).mul (covariant_rot Ul_mul)).mul
    (covariant_transl 0 1 0)).mul (covariant_rot Us_mul)

/-- The ten even characteristics as integer vectors. -/
def evenZ (i : Fin 10) : Chr :=
  (fun j => (((evenChar i).1 j : ℕ) : ℤ), fun j => (((evenChar i).2 j : ℕ) : ℤ))

theorem castR_evenZ (i : Fin 10) :
    castR (evenZ i).1 = toR (evenChar i).1 ∧ castR (evenZ i).2 = toR (evenChar i).2 :=
  ⟨by funext j; simp [castR, evenZ, toR], by funext j; simp [castR, evenZ, toR]⟩

/-- **The permutation of the ten even characteristics by `bolzaSymp`** (indices of `evenChar`):
`(0 1 8 5)(2 7)(3 4 6 9)`. -/
def pB : Fin 10 → Fin 10 := ![1, 8, 7, 4, 6, 0, 9, 2, 5, 3]

/-- The swap `x₁ ↔ x₂`: `(1 2)(4 6)(5 7)`. -/
def pS : Fin 10 → Fin 10 := ![0, 2, 1, 3, 6, 7, 4, 5, 8, 9]

theorem σB_evenZ (i : Fin 10) :
    (∀ j, 2 ∣ (σB (evenZ i)).1 j - (evenZ (pB i)).1 j) ∧
      (∀ j, 2 ∣ (σB (evenZ i)).2 j - (evenZ (pB i)).2 j) := by
  revert i
  decide

theorem evenChar_pS (i : Fin 10) :
    (evenChar (pS i)).1 = ![(evenChar i).1 1, (evenChar i).1 0] ∧
      (evenChar (pS i)).2 = ![(evenChar i).2 1, (evenChar i).2 0] := by
  revert i
  decide

/-- `|θ_m(Ω)|` for the ten even characteristics `m = evenChar i`. -/
noncomputable def thetaAbs (i : Fin 10) : ℝ :=
  ‖θ₂ (toR (evenChar i).1) (toR (evenChar i).2) BolzaPeriod.Ω‖

theorem det_im_Ω_pos : 0 < (BolzaPeriod.Ω.map Complex.im).det :=
  (TauCeti.SiegelUpperHalfSpace.posDef_im BolzaPeriod.Ω_mem).det_pos

/-- **`bolzaSymp` fixes `Ω`, so it permutes the moduli `|θ_m(Ω)|`.** -/
theorem thetaAbs_pB (i : Fin 10) : thetaAbs i = thetaAbs (pB i) := by
  have h := covariant_bolza.2 _ BolzaPeriod.Ω_mem (evenZ i)
  rw [BolzaPeriod.siegelAction_bolzaSymp] at h
  simp only [thetaInvZ, thetaInv] at h
  rw [norm_θ₂_congr (σB_evenZ i).1 (σB_evenZ i).2] at h
  have h4 := mul_left_cancel₀ det_im_Ω_pos.ne' h
  rw [(castR_evenZ i).1, (castR_evenZ i).2, (castR_evenZ (pB i)).1,
    (castR_evenZ (pB i)).2] at h4
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h4

theorem toR_vec (x y : Fin 2) : toR ![x, y] = ![((x : ℕ) : ℝ), ((y : ℕ) : ℝ)] := by
  funext j
  fin_cases j <;> rfl

theorem thetaAbs_pS (i : Fin 10) : thetaAbs i = thetaAbs (pS i) := by
  rw [thetaAbs, thetaAbs, (evenChar_pS i).1, (evenChar_pS i).2, toR_vec, toR_vec, Ω_eq]
  exact congrArg _ (θ₂_swap (toR (evenChar i).1) (toR (evenChar i).2) _ _).symm

/-- **The six-element orbit**: `|θ_m(Ω)|` is the same for `m = evenChar i`, `i = 0, 1, 2, 5, 7, 8`,
i.e. `m = [00; 00], [00; 10], [00; 01], [10; 01], [01; 10], [11; 00]`. -/
theorem thetaAbs_orbit_six :
    ∀ i ∈ ({0, 1, 2, 5, 7, 8} : Finset (Fin 10)), thetaAbs i = thetaAbs 0 := by
  have e0 : thetaAbs 0 = thetaAbs 1 := thetaAbs_pB 0
  have e1 : thetaAbs 1 = thetaAbs 8 := thetaAbs_pB 1
  have e8 : thetaAbs 8 = thetaAbs 5 := thetaAbs_pB 8
  have e2 : thetaAbs 2 = thetaAbs 7 := thetaAbs_pB 2
  have s1 : thetaAbs 1 = thetaAbs 2 := thetaAbs_pS 1
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact e0.symm
  · rw [← s1, e0]
  · rw [← e8, ← e1, e0]
  · rw [← e2, ← s1, e0]
  · rw [← e1, e0]

/-- **The four-element orbit**: `|θ_m(Ω)|` is the same for `i = 3, 4, 6, 9`,
i.e. `m = [00; 11], [10; 00], [01; 00], [11; 11]`. -/
theorem thetaAbs_orbit_four :
    ∀ i ∈ ({3, 4, 6, 9} : Finset (Fin 10)), thetaAbs i = thetaAbs 3 := by
  have e3 : thetaAbs 3 = thetaAbs 4 := thetaAbs_pB 3
  have e4 : thetaAbs 4 = thetaAbs 6 := thetaAbs_pB 4
  have e6 : thetaAbs 6 = thetaAbs 9 := thetaAbs_pB 6
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · rfl
  · exact e3.symm
  · rw [← e4, e3]
  · rw [← e6, ← e4, e3]

/-- The two sets are unions of orbits of `⟨pB, pS⟩`. -/
theorem orbits_invariant :
    (∀ i ∈ ({0, 1, 2, 5, 7, 8} : Finset (Fin 10)),
      pB i ∈ ({0, 1, 2, 5, 7, 8} : Finset (Fin 10)) ∧
        pS i ∈ ({0, 1, 2, 5, 7, 8} : Finset (Fin 10))) ∧
    ∀ i ∈ ({3, 4, 6, 9} : Finset (Fin 10)),
      pB i ∈ ({3, 4, 6, 9} : Finset (Fin 10)) ∧ pS i ∈ ({3, 4, 6, 9} : Finset (Fin 10)) := by
  decide

/-! ## The two values differ: `|θ[00; 11](Ω)| < |θ[00; 00](Ω)|` -/

theorem Θ_one_right (c : ℝ) (τ : ℂ) : Θ c 1 τ = cexp (2 * π * I * c) * Θ c 0 τ := by
  rw [Θ, Θ, ← tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [thTerm, thTerm, ← Complex.exp_add]
  apply cexp_eq_of_eq_add s
  push_cast
  ring

theorem thTerm_half_zero (τ : ℂ) : thTerm (1 / 2) 0 τ 0 = cexp (π * I * τ / 4) := by
  rw [thTerm]
  congr 1
  push_cast
  ring

theorem exp_neg_pi_yB_ge : (0.0497 : ℝ) ≤ Real.exp (-π * yB) := by
  have hy : π * yB ≤ 3 := by
    unfold yB
    nlinarith [Real.pi_lt_d4, sqrt_two_lt, Real.pi_pos, Real.sqrt_nonneg 2]
  have he1 := Real.exp_pos 1
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    ring
  have hlt : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 he1.le (by norm_num)
  have hm : Real.exp (-3) * Real.exp 3 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hle : Real.exp (-3) ≤ Real.exp (-π * yB) := Real.exp_le_exp.2 (by linarith)
  have he3 := Real.exp_pos (-3)
  nlinarith

/-- `Re(4 e^{πi(τ₁ + τ₂)/4}) = 2 e^{−πy}`: the leading term of `Θ[½; 0](τ₁) Θ[½; 0](τ₂)` points
along `e^{πi/3}`. -/
theorem re_lead :
    ((2 * thTerm (1 / 2) 0 (2 * (α₀ + β₀)) 0) * (2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0)).re =
      2 * Real.exp (-π * yB) := by
  rw [thTerm_half_zero, thTerm_half_zero, show 2 * cexp (π * I * (2 * (α₀ + β₀)) / 4) *
    (2 * cexp (π * I * (2 * (α₀ - β₀)) / 4)) = 4 * cexp (π * I * (2 * (α₀ + β₀)) / 4 +
    π * I * (2 * (α₀ - β₀)) / 4) by rw [Complex.exp_add]; ring]
  have h : π * I * (2 * (α₀ + β₀)) / 4 + π * I * (2 * (α₀ - β₀)) / 4 =
      ((-π * yB : ℝ) : ℂ) + ((π / 3 : ℝ) : ℂ) * I := by
    simp only [α₀, β₀, BolzaPeriod.ω, yB]
    push_cast
    linear_combination (2 * π * Real.sqrt 2 / 3 : ℂ) * Complex.I_sq
  rw [h]
  simp only [Complex.mul_re, Complex.exp_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  norm_num [Real.cos_pi_div_three]
  ring

theorem bd₁_half_zero :
    ‖Θ (1 / 2) 0 (2 * (α₀ + β₀)) - 2 * thTerm (1 / 2) 0 (2 * (α₀ + β₀)) 0‖ ≤ 0.0003 := by
  have h := norm_Θ_sub_core_le 0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) im_τ₁_pos
  rw [thTerm_half_neg_one, sub_sub, ← two_mul] at h
  exact h.trans tailC_τ₁_le

/-- **`Re(P Q̄) > 0`** for `P = Θ₀₀(τ₁)Θ₀₀(τ₂)`, `Q = Θ[½; 0](τ₁)Θ[½; 0](τ₂)`. -/
theorem re_mul_conj_pos :
    0 < (Θ 0 0 (2 * (α₀ + β₀)) * Θ 0 0 (2 * (α₀ - β₀)) *
      (starRingEnd ℂ) (Θ (1 / 2) 0 (2 * (α₀ + β₀)) * Θ (1 / 2) 0 (2 * (α₀ - β₀)))).re := by
  set A := Θ 0 0 (2 * (α₀ + β₀)) * Θ 0 0 (2 * (α₀ - β₀))
  set B := Θ (1 / 2) 0 (2 * (α₀ + β₀)) * Θ (1 / 2) 0 (2 * (α₀ - β₀))
  set L := (2 * thTerm (1 / 2) 0 (2 * (α₀ + β₀)) 0) * (2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0)
  have hA : ‖A - 1‖ ≤ 0.1654 := by
    have h := norm_mul_sub_mul_le (bd₁_zero 0) (by simp : ‖(1 : ℂ)‖ ≤ 1) (bd₂_zero 0)
      (by simp : ‖(1 : ℂ)‖ ≤ 1)
    rw [mul_one] at h
    exact h.trans (by norm_num)
  have hL1 : ‖2 * thTerm (1 / 2) 0 (2 * (α₀ + β₀)) 0‖ ≤ 0.222 := by
    rw [norm_mul, norm_thTerm_τ₁ (1 / 2) 0 0 12 (by norm_num)]
    have := (qB_pow_le 12).trans (by norm_num : (0.832 : ℝ) ^ 12 ≤ 0.111)
    simp only [Complex.norm_ofNat]
    linarith
  have hL2 : ‖2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0‖ ≤ 0.96 := by
    rw [norm_mul, norm_thTerm_τ₂ (1 / 2) 0 0 4 (by norm_num)]
    have := (qB_pow_le 4).trans (by norm_num : (0.832 : ℝ) ^ 4 ≤ 0.48)
    simp only [Complex.norm_ofNat]
    linarith
  have hB : ‖B - L‖ ≤ 0.0252 :=
    (norm_mul_sub_mul_le bd₁_half_zero hL1 bd₂_half_zero hL2).trans (by norm_num)
  have hBn : ‖B‖ ≤ 0.2384 := by
    rw [norm_mul]
    exact (mul_le_mul (bd₁_half 0) (bd₂_half 0) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hLre : 0.0994 ≤ L.re := by
    rw [re_lead]
    linarith [exp_neg_pi_yB_ge]
  have e : (A * (starRingEnd ℂ) B).re = L.re + (B - L).re + ((A - 1) * (starRingEnd ℂ) B).re := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.sub_im, Complex.one_im]
    ring
  have r1 := (abs_le.1 (Complex.abs_re_le_norm ((A - 1) * (starRingEnd ℂ) B))).1
  have r2 := (abs_le.1 (Complex.abs_re_le_norm (B - L))).1
  rw [norm_mul, Complex.norm_conj] at r1
  have hp : ‖A - 1‖ * ‖B‖ ≤ 0.1654 * 0.2384 :=
    mul_le_mul hA hBn (norm_nonneg _) (by norm_num)
  rw [e]
  nlinarith

/-- **The two orbit values differ**: `|θ[00; 11](Ω)| < |θ[00; 00](Ω)|`. -/
theorem thetaAbs_three_lt_zero : thetaAbs 3 < thetaAbs 0 := by
  have h0a : toR (evenChar 0).1 = ![0, 0] := by funext j; fin_cases j <;> simp [toR, evenChar]
  have h0b : toR (evenChar 0).2 = ![0, 0] := by funext j; fin_cases j <;> simp [toR, evenChar]
  have h3a : toR (evenChar 3).1 = ![0, 0] := by funext j; fin_cases j <;> simp [toR, evenChar]
  have h3b : toR (evenChar 3).2 = ![1, 1] := by funext j; fin_cases j <;> simp [toR, evenChar]
  have hc : ((0 : ℝ) + 0) / 4 = 0 := by norm_num
  have hc' : ((0 : ℝ) - 0) / 4 = 0 := by norm_num
  have hd : ((0 : ℝ) + 0) / 2 = 0 := by norm_num
  have hd' : ((0 : ℝ) - 0) / 2 = 0 := by norm_num
  have he : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  have he' : ((1 : ℝ) - 1) / 2 = 0 := by norm_num
  set A := Θ 0 0 (2 * (α₀ + β₀)) * Θ 0 0 (2 * (α₀ - β₀))
  set B := Θ (1 / 2) 0 (2 * (α₀ + β₀)) * Θ (1 / 2) 0 (2 * (α₀ - β₀))
  have hθ0 : θ₂ (toR (evenChar 0).1) (toR (evenChar 0).2) BolzaPeriod.Ω = A + B := by
    rw [h0a, h0b, Ω_eq, θ₂_split _ _ α₀ β₀ im_τ₁_pos im_τ₂_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hc, hc', hd, hd', zero_add]
  have hθ3 : θ₂ (toR (evenChar 3).1) (toR (evenChar 3).2) BolzaPeriod.Ω = A - B := by
    rw [h3a, h3b, Ω_eq, θ₂_split _ _ α₀ β₀ im_τ₁_pos im_τ₂_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hc, hc', he, he', zero_add, Θ_one_right, Θ_one_right]
    have h1 : cexp (2 * π * I * ((0 : ℝ) : ℂ)) = 1 := by simp
    have h2 : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
    rw [h1, h2]
    ring
  have hpos := re_mul_conj_pos
  have hsq : ‖A - B‖ ^ 2 < ‖A + B‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_sub]
    linarith
  rw [thetaAbs, thetaAbs, hθ0, hθ3]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- **The level sets of `|θ_m(Ω)|` are the two orbits**: `|θ_i(Ω)| = |θ_j(Ω)|` if and only if `i`
and `j` lie both in `{0, 1, 2, 5, 7, 8}` or both in `{3, 4, 6, 9}`. -/
theorem thetaAbs_eq_iff (i j : Fin 10) :
    thetaAbs i = thetaAbs j ↔
      (i ∈ ({0, 1, 2, 5, 7, 8} : Finset (Fin 10)) ↔
        j ∈ ({0, 1, 2, 5, 7, 8} : Finset (Fin 10))) := by
  have hcover : ∀ k : Fin 10, k ∈ ({0, 1, 2, 5, 7, 8} : Finset (Fin 10)) ∨
      (k ∈ ({3, 4, 6, 9} : Finset (Fin 10)) ∧ k ∉ ({0, 1, 2, 5, 7, 8} : Finset (Fin 10))) := by
    decide
  have hne := thetaAbs_three_lt_zero.ne
  rcases hcover i with hi | ⟨hi, hi'⟩ <;> rcases hcover j with hj | ⟨hj, hj'⟩
  · simp only [hi, hj, iff_true]
    rw [thetaAbs_orbit_six i hi, thetaAbs_orbit_six j hj]
  · simp only [hi, hj', iff_false, not_true_eq_false]
    rw [thetaAbs_orbit_six i hi, thetaAbs_orbit_four j hj]
    exact fun h => hne h.symm
  · simp only [hi', hj, iff_true]
    rw [thetaAbs_orbit_four i hi, thetaAbs_orbit_six j hj]
    exact iff_false_intro hne
  · simp only [hi', hj', iff_true]
    rw [thetaAbs_orbit_four i hi, thetaAbs_orbit_four j hj]

end TauTrack.S73.BolzaThetaTransform
