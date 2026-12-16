import TauTrack.Corners.FourCurves.Lattice
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# `E_τ × E_τ` for `τ² + bτ + c = 0`: four curves, the transcendental lattice, and the glue

Let `τ` be non-real with `τ² + bτ + c = 0` (`b, c ∈ ℤ`): a root of the principal form
`x² + bxy + cy²` of discriminant `D = b² − 4c < 0`, so that `End(E_τ) = ℤ[τ]` is the order of
discriminant `D`. The corners of the modular triangle are `(b, c) = (0, 1)` (`τ = i`, `D = −4`) and
`(1, 1)` (`τ = ρ`, `D = −3`); `Corners.lean` specialises everything here to them. Coordinates are
S51's (`e₁ ↔ −τ`, `e₃ ↔ 1` on the first factor, `e₂ ↔ −τ`, `e₄ ↔ 1` on the second) and
`inter = −wedgeZ`.

## Néron–Severi
* `mem_hodgeClasses_principal`: **the Hodge classes of `E_τ × E_τ` are `nsPrin b c`:
  `x₃₄ = c·x₁₂`, `x₂₃ = x₁₄ + b·x₁₂`.**
* `mem_homLattice_principal`: `End(E_τ) = ℤ·1 ⊕ ℤ·τ` (`tauHom b c = (0, 1, −c, −b)`, multiplication by
  `τ`, of degree `c = N(τ)`).
* `classGraphTau b c`: the graph `Γ_τ`, `= −e₁₂ + e₁₃ − c e₃₄ + c e₂₄ − b e₂₃`.
* `span_fourCurves`, `integralHodgeConjectureFor_principal`: **`E × 0`, `0 × E`, `Δ`, `Γ_τ` span the
  Hodge classes over `ℤ`**, with the explicit coefficients of `fourCurves_coeffs`.
* `gram_fourCurves_principal`, `det_gram_fourCurves_principal`: **their Gram matrix is
  `[[0,1,1,c],[1,0,1,1],[1,1,0,1+b+c],[c,1,1+b+c,0]]`** (`Δ·Γ_τ = deg(1 − τ) = N(1 − τ) = 1 + b + c`),
  **of determinant `b² − 4c = D`.**

## The transcendental lattice
* `trPrin b c`, `mem_trPrin_iff_perp`, `mem_trPrin_iff_perp_hodge`: `T = NS^⊥`, and
  `mem_nsPrin_iff_perp`: `NS = T^⊥`.
* `tr1 = e₁₄ − e₂₃ − b e₃₄`, `tr2 = e₁₂ − c e₃₄`; `mem_trPrin_iff`: **a `ℤ`-basis**;
  `gram_trBasis`: **Gram `[[2, b], [b, 2c]]`**, the principal form of discriminant `D`, doubled.
* `periodPrin τ y = y₁₄ − y₁₂ τ`; `inter_self_eq_two_normSq`: **`y² = 2|y₁₄ − y₁₂τ|²`**, so
  `T ≅ (ℤ + ℤτ, 2·N)` (`periodPrin_surj`, `periodPrin_injOn`);
  `wedge_omegaProd_eq_period`: this is the period map, `∫_y Ω = (τ − τ̄)·conj(y₁₄ − y₁₂τ)` for the
  `(2,0)`-class `Ω` of S51.

## The glue (Nikulin)
* `glueVec x = (x·tr1, x·tr2)`, `gluePrin : Λ²ℤ⁴ → T^∨/T = ℤ²/[[2,b],[b,2c]]ℤ²`;
  `ker_gluePrin`: **its kernel is `NS ⊕ T`**; `gluePrin_surjective`.
* `glueNSVec x = (x·f_i)_i` for the four curves `f_i`, `glueNSPrin : Λ²ℤ⁴ → NS^∨/NS`;
  `ker_glueNSPrin`, `glueNSPrin_surjective`: the same kernel.
* `discEquivPrin`: **`NS^∨/NS ≅ Λ²ℤ⁴/(NS ⊕ T) ≅ T^∨/T`**: the discriminant groups match
  (Nikulin 1979, Prop. 1.6.1).
* `card_glue_principal`, `index_glue_principal`: **`[Λ²ℤ⁴ : NS ⊕ T] = |D| = 4c − b²`.**

Classical: Shioda–Mitani (1974) for the transcendental lattice of a singular abelian surface;
Nikulin (1979) for the gluing of a primitive sublattice of an even unimodular lattice and its
orthogonal complement; Deuring for `End(E_τ) = ℤ[τ]`.
-/

namespace TauTrack.Corners.FourCurves

open TauTrack.S42 TauTrack.S43 TauTrack.S51 TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Sum Complex
open scoped ComplexConjugate

/-! ### The quadratic point -/

/-- `m + nτ = 0` with `m, n ∈ ℤ` and `τ` non-real forces `m = n = 0`. -/
theorem int_add_int_mul_eq_zero {τ : ℂ} (hτ : τ.im ≠ 0) {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have him := congrArg Complex.im h
  simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add, zero_im] at him
  have hn : n = 0 := by
    have : (n : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hτ
    exact_mod_cast this
  subst hn
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  exact ⟨by exact_mod_cast h, rfl⟩

variable {b c : ℤ} {τ : ℂ}

/-- `2 Re τ = −b`. -/
theorem two_re_eq (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) : 2 * τ.re = -b := by
  have him := congrArg Complex.im h
  simp [pow_two] at him
  have : τ.im * (2 * τ.re + b) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left hτ
  linarith

/-- `|τ|² = c`. -/
theorem normSq_eq (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) : Complex.normSq τ = c := by
  have hre := congrArg Complex.re h
  simp [pow_two] at hre
  have h2 := two_re_eq hτ h
  have h3 : (b : ℝ) * τ.re = -2 * τ.re * τ.re := by linear_combination τ.re * h2
  rw [Complex.normSq_apply]
  linarith

/-- `τ + τ̄ = −b`. -/
theorem add_conj_eq (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) : τ + conj τ = -b := by
  rw [Complex.add_conj]
  have := two_re_eq hτ h
  apply Complex.ext
  · simp; linarith
  · simp

/-- `τ τ̄ = c`. -/
theorem mul_conj_eq (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) : τ * conj τ = c := by
  rw [Complex.mul_conj, normSq_eq hτ h]
  simp

/-- **The discriminant is negative**: `b² < 4c`. -/
theorem discr_neg (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) : b ^ 2 < 4 * c := by
  have hre := congrArg Complex.re h
  simp [pow_two] at hre
  have h2 := two_re_eq hτ h
  have hpos : 0 < τ.im * τ.im := mul_self_pos.mpr hτ
  have : (b : ℝ) ^ 2 < 4 * c := by nlinarith
  exact_mod_cast this

/-! ### Néron–Severi -/

/-- **`NS(E_τ × E_τ)`**: `x₃₄ = c·x₁₂` and `x₂₃ = x₁₄ + b·x₁₂`. -/
def nsPrin (b c : ℤ) : Submodule ℤ L6 where
  carrier := {x | x (inr 0) = c * x (inl 0) ∧ x (inr 2) = x (inl 2) + b * x (inl 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, hx1, hy1]; ring
    · simp only [Pi.add_apply, hx2, hy2]; ring
  smul_mem' := by
    rintro m x ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hx1]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hx2]; ring

theorem mem_nsPrin {x : L6} :
    x ∈ nsPrin b c ↔ x (inr 0) = c * x (inl 0) ∧ x (inr 2) = x (inl 2) + b * x (inl 0) :=
  Iff.rfl

/-- **The Hodge classes of `E_τ × E_τ` for `τ² + bτ + c = 0`.** -/
theorem mem_hodgeClasses_principal (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) (x : L6) :
    x ∈ hodgeClasses (hodgeProd τ τ hτ hτ) 1 ↔ x ∈ nsPrin b c := by
  rw [mem_hodgeClasses_prod, mem_nsPrin]
  have key : τ * τ * x (inl 0) - τ * x (inl 2) + τ * x (inr 2) + x (inr 0) =
      ((x (inr 0) - c * x (inl 0) : ℤ) : ℂ) +
        ((x (inr 2) - x (inl 2) - b * x (inl 0) : ℤ) : ℂ) * τ := by
    push_cast
    linear_combination (x (inl 0) : ℂ) * h
  rw [key]
  constructor
  · intro h0
    obtain ⟨h1, h2⟩ := int_add_int_mul_eq_zero hτ h0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- Multiplication by `τ`: `τ·1 = τ`, `τ·τ = −c − bτ`. -/
def tauHom (b c : ℤ) : Fin 4 → ℤ := ![0, 1, -c, -b]

theorem tauHom_mem (h : τ ^ 2 + b * τ + c = 0) : tauHom b c ∈ homLattice τ τ := by
  rw [mem_homLattice]
  simp only [tauHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  linear_combination h

/-- **`deg τ = c = N(τ)`.** -/
theorem degree_tauHom : degree (tauHom b c) = c := by
  simp [degree, tauHom]

/-- **`End(E_τ) = ℤ ⊕ ℤτ`.** -/
theorem mem_homLattice_principal (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) (v : Fin 4 → ℤ) :
    v ∈ homLattice τ τ ↔ v = v 0 • ![1, 0, 0, 1] + v 1 • tauHom b c := by
  rw [mem_homLattice]
  constructor
  · intro hv
    have key : ((-(c * v 1) - v 2 : ℤ) : ℂ) + ((v 0 - b * v 1 - v 3 : ℤ) : ℂ) * τ = 0 := by
      push_cast
      linear_combination hv - (v 1 : ℂ) * h
    obtain ⟨h1, h2⟩ := int_add_int_mul_eq_zero hτ key
    funext i
    fin_cases i <;> simp [tauHom] <;> linarith
  · intro hv
    rw [hv]
    simp only [tauHom, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    push_cast
    linear_combination (v 1 : ℂ) * h

/-- **`Γ_τ`, the graph of `τ`.** -/
def classGraphTau (b c : ℤ) : L6 := graphClass (tauHom b c)

/-- `Γ_τ = −e₁₂ + e₁₃ − c e₃₄ + c e₂₄ − b e₂₃`. -/
theorem classGraphTau_eq : classGraphTau b c = Sum.elim ![-1, 1, 0] ![-c, c, -b] := by
  rw [classGraphTau, graphClass_eq, degree_tauHom]
  rfl

theorem classDiag_eq : classDiag = Sum.elim ![0, 1, 1] ![0, 1, 1] := by
  funext i
  rcases i with j | j <;> fin_cases j <;> rfl

theorem classGraphTau_mem_hodge (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) :
    classGraphTau b c ∈ hodgeClasses (hodgeProd τ τ hτ hτ) 1 :=
  graphClass_mem hτ hτ (tauHom_mem h)

/-- The four curves `E × 0`, `0 × E`, `Δ`, `Γ_τ`. -/
def fourCurves (b c : ℤ) : Fin 4 → L6 := ![classEx0, class0xE, classDiag, classGraphTau b c]

/-- Their span. -/
def algPrin (b c : ℤ) : Submodule ℤ L6 :=
  Submodule.span ℤ {classEx0, class0xE, classDiag, classGraphTau b c}

/-- **The coefficients**: `x = (x₁₃ − x₁₄ + x₁₂)[E × 0] + (x₂₄ − x₁₄ + c x₁₂)[0 × E] + x₁₄[Δ] − x₁₂[Γ_τ]`. -/
theorem fourCurves_coeffs {x : L6} (hx : x ∈ nsPrin b c) :
    x = (x (inl 1) - x (inl 2) + x (inl 0)) • classEx0 +
      (x (inr 1) - x (inl 2) + c * x (inl 0)) • class0xE + x (inl 2) • classDiag +
      (-x (inl 0)) • classGraphTau b c := by
  obtain ⟨h1, h2⟩ := hx
  rw [classGraphTau_eq, classDiag_eq, classEx0_eq, class0xE_eq]
  funext i
  rcases i with j | j <;> fin_cases j <;> simp <;> linarith

/-- **The four curves span `NS(E_τ × E_τ)` over `ℤ`** (as lattices: no `τ` needed). -/
theorem span_fourCurves : algPrin b c = nsPrin b c := by
  apply le_antisymm
  · rw [algPrin, Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [SetLike.mem_coe, mem_nsPrin, classEx0_eq]; simp
    · rw [SetLike.mem_coe, mem_nsPrin, class0xE_eq]; simp
    · rw [SetLike.mem_coe, mem_nsPrin, classDiag_eq]; simp
    · rw [SetLike.mem_coe, mem_nsPrin, classGraphTau_eq]; simp
  · intro x hx
    rw [fourCurves_coeffs hx, algPrin]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp

/-- **The integral Hodge conjecture for `E_τ × E_τ`, with the four curves**: they span the Hodge
classes over `ℤ` (the Lefschetz `(1,1)` theorem, in coordinates). -/
theorem integralHodgeConjectureFor_principal (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) :
    IntegralHodgeConjectureFor (hodgeProd τ τ hτ hτ) 1 (algPrin b c) := by
  rw [IntegralHodgeConjectureFor, span_fourCurves]
  ext x
  rw [mem_hodgeClasses_principal hτ h]

/-- **The Gram matrix of the four curves.** `(E × 0)·Γ_τ = deg τ = c`, `(0 × E)·Γ_τ = 1`,
`Δ·Γ_τ = deg(1 − τ) = 1 + b + c`, `Γ_τ² = 0`. -/
theorem gram_fourCurves_principal :
    gram (fourCurves b c) =
      !![0, 1, 1, c; 1, 0, 1, 1; 1, 1, 0, 1 + b + c; c, 1, 1 + b + c, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, fourCurves, inter_apply, classEx0_eq, class0xE_eq, classDiag_eq,
      classGraphTau_eq] <;> ring

/-- **The determinant is the discriminant `D = b² − 4c`.** -/
theorem det_gram_fourCurves_principal : (gram (fourCurves b c)).det = b ^ 2 - 4 * c := by
  rw [gram_fourCurves_principal]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- `Δ·Γ_τ = deg(1 − τ)`. -/
theorem inter_classDiag_classGraphTau :
    inter classDiag (classGraphTau b c) = degree (![1, 0, 0, 1] - tauHom b c) := by
  rw [← graphClass_one, classGraphTau, inter_graphClass]

/-! ### The transcendental lattice -/

/-- **`T(E_τ × E_τ)`**: `y₁₃ = y₂₄ = 0`, `y₂₃ = −y₁₄`, `y₃₄ = −c y₁₂ − b y₁₄`. -/
def trPrin (b c : ℤ) : Submodule ℤ L6 where
  carrier := {y | y (inl 1) = 0 ∧ y (inr 1) = 0 ∧ y (inr 2) = -y (inl 2) ∧
    y (inr 0) = -(c * y (inl 0)) - b * y (inl 2)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx1, hx2, hx3, hx4⟩ ⟨hy1, hy2, hy3, hy4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, hx1, hy1, add_zero]
    · simp only [Pi.add_apply, hx2, hy2, add_zero]
    · simp only [Pi.add_apply, hx3, hy3]; ring
    · simp only [Pi.add_apply, hx4, hy4]; ring
  smul_mem' := by
    rintro m x ⟨hx1, hx2, hx3, hx4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hx1, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, hx2, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, hx3]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, hx4]; ring

theorem mem_trPrin {y : L6} :
    y ∈ trPrin b c ↔ y (inl 1) = 0 ∧ y (inr 1) = 0 ∧ y (inr 2) = -y (inl 2) ∧
      y (inr 0) = -(c * y (inl 0)) - b * y (inl 2) :=
  Iff.rfl

/-- `tr1 = e₁₄ − e₂₃ − b e₃₄`. -/
def tr1 (b : ℤ) : L6 := Sum.elim ![0, 0, 1] ![-b, 0, -1]

/-- `tr2 = e₁₂ − c e₃₄`. -/
def tr2 (c : ℤ) : L6 := Sum.elim ![1, 0, 0] ![-c, 0, 0]

theorem tr1_mem : tr1 b ∈ trPrin b c := by
  rw [mem_trPrin]; simp [tr1]

theorem tr2_mem : tr2 c ∈ trPrin b c := by
  rw [mem_trPrin]; simp [tr2]

/-- **`T = NS^⊥`.** -/
theorem mem_trPrin_iff_perp (y : L6) : y ∈ trPrin b c ↔ ∀ x ∈ nsPrin b c, inter x y = 0 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ x ⟨g1, g2⟩
    rw [inter_apply, h1, h2, h3, h4, g1, g2]
    ring
  · intro h
    have a := h (Sum.elim ![0, 1, 0] ![0, 0, 0]) (by rw [mem_nsPrin]; simp)
    have b' := h (Sum.elim ![0, 0, 0] ![0, 1, 0]) (by rw [mem_nsPrin]; simp)
    have c' := h (Sum.elim ![1, 0, 0] ![c, 0, b]) (by rw [mem_nsPrin]; simp)
    have d := h (Sum.elim ![0, 0, 1] ![0, 0, 1]) (by rw [mem_nsPrin]; simp)
    simp [inter_apply] at a b' c' d
    exact ⟨b', a, by linarith, by linarith⟩

/-- **`T` is the orthogonal complement of the Hodge classes.** -/
theorem mem_trPrin_iff_perp_hodge (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) (y : L6) :
    y ∈ trPrin b c ↔ ∀ x ∈ hodgeClasses (hodgeProd τ τ hτ hτ) 1, inter x y = 0 := by
  rw [mem_trPrin_iff_perp]
  simp only [mem_hodgeClasses_principal hτ h]

/-- `x·tr1 = b x₁₂ + x₁₄ − x₂₃`. -/
theorem inter_tr1 (x : L6) : inter x (tr1 b) = b * x (inl 0) + x (inl 2) - x (inr 2) := by
  rw [inter_apply]; simp [tr1]; ring

/-- `x·tr2 = c x₁₂ − x₃₄`. -/
theorem inter_tr2 (x : L6) : inter x (tr2 c) = c * x (inl 0) - x (inr 0) := by
  rw [inter_apply]; simp [tr2]; ring

/-- **`NS = T^⊥`**: in fact `NS = {x : x·tr1 = x·tr2 = 0}`. -/
theorem mem_nsPrin_iff_perp (x : L6) : x ∈ nsPrin b c ↔ ∀ y ∈ trPrin b c, inter x y = 0 := by
  constructor
  · intro hx y hy
    exact (mem_trPrin_iff_perp y).mp hy x hx
  · intro h
    have h1 := h _ tr1_mem
    have h2 := h _ tr2_mem
    rw [inter_tr1] at h1
    rw [inter_tr2] at h2
    exact ⟨by linarith, by linarith⟩

/-- **`tr1`, `tr2` is a `ℤ`-basis of `T`**: `y = y₁₄·tr1 + y₁₂·tr2`. -/
theorem mem_trPrin_iff (y : L6) : y ∈ trPrin b c ↔ y = y (inl 2) • tr1 b + y (inl 0) • tr2 c := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    funext i
    rcases i with j | j <;> fin_cases j <;> simp [tr1, tr2, h1, h2, h3, h4] <;> ring
  · intro hy
    rw [hy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ tr1_mem) (Submodule.smul_mem _ _ tr2_mem)

/-- **The Gram matrix of `T`: `[[2, b], [b, 2c]]`.** -/
theorem gram_trBasis : gram ![tr1 b, tr2 c] = !![2, b; b, 2 * c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, inter_apply, tr1, tr2] <;> ring

/-- **`(m·tr1 + n·tr2)² = 2(m² + bmn + cn²)`**: the principal form, doubled. -/
theorem inter_self_trBasis (m n : ℤ) :
    inter (m • tr1 b + n • tr2 c) (m • tr1 b + n • tr2 c) = 2 * (m ^ 2 + b * m * n + c * n ^ 2) := by
  rw [inter_apply]; simp [tr1, tr2]; ring

/-- `T ≅ ℤ²` by `y ↦ (y₁₄, y₁₂)`. -/
def trPrinEquiv (b c : ℤ) : trPrin b c ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun y := ![y.1 (inl 2), y.1 (inl 0)]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' m x := by ext i; fin_cases i <;> rfl
  invFun v := ⟨v 0 • tr1 b + v 1 • tr2 c,
    Submodule.add_mem _ (Submodule.smul_mem _ _ tr1_mem) (Submodule.smul_mem _ _ tr2_mem)⟩
  left_inv y := Subtype.ext ((mem_trPrin_iff y.1).mp y.2).symm
  right_inv v := by ext i; fin_cases i <;> simp [tr1, tr2]

theorem finrank_trPrin : Module.finrank ℤ (trPrin b c) = 2 := by
  rw [(trPrinEquiv b c).finrank_eq, Module.finrank_fin_fun]

/-- **`NS ∩ T = 0`** when `b² ≠ 4c`. -/
theorem nsPrin_inf_trPrin (hD : b ^ 2 < 4 * c) : nsPrin b c ⊓ trPrin b c = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨hn, ht⟩
  have h0 := (mem_trPrin_iff_perp y).mp ht y hn
  rw [(mem_trPrin_iff y).mp ht] at h0 ⊢
  rw [inter_self_trBasis] at h0
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hq : y (inl 2) = 0 ∧ y (inl 0) = 0 := by
    have : 4 * (y (inl 2) ^ 2 + b * y (inl 2) * y (inl 0) + c * y (inl 0) ^ 2) =
        (2 * y (inl 2) + b * y (inl 0)) ^ 2 + (4 * c - b ^ 2) * y (inl 0) ^ 2 := by ring
    have h1 : (2 * y (inl 2) + b * y (inl 0)) ^ 2 + (4 * c - b ^ 2) * y (inl 0) ^ 2 = 0 := by
      linarith
    have h2 : y (inl 0) = 0 := by
      have : (4 * c - b ^ 2) * y (inl 0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * y (inl 2) + b * y (inl 0)), sq_nonneg (y (inl 0))]
      have hpos : 4 * c - b ^ 2 ≠ 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left hpos)
    refine ⟨?_, h2⟩
    rw [h2] at h1
    simp at h1
    linarith
  rw [hq.1, hq.2]
  simp

/-! ### The period map: `T ≅ (ℤ + ℤτ, 2·N)` -/

/-- **The period of `y ∈ T`**: `y₁₄ − y₁₂ τ ∈ ℤ + ℤτ`. -/
def periodPrin (τ : ℂ) (y : L6) : ℂ := y (inl 2) - y (inl 0) * τ

/-- **`y² = 2|y₁₄ − y₁₂τ|²`**: `T` is `ℤ[τ]` with twice the norm. -/
theorem inter_self_eq_two_normSq (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {y : L6}
    (hy : y ∈ trPrin b c) : (inter y y : ℝ) = 2 * Complex.normSq (periodPrin τ y) := by
  have h2 := two_re_eq hτ h
  have hn := normSq_eq hτ h
  rw [Complex.normSq_apply] at hn
  have hp : periodPrin τ y = y (inl 2) - y (inl 0) * τ := rfl
  have hi := inter_self_trBasis (b := b) (c := c) (y (inl 2)) (y (inl 0))
  rw [← (mem_trPrin_iff y).mp hy] at hi
  rw [hi, hp, Complex.normSq_apply]
  have hre : ((y (inl 2) : ℂ) - y (inl 0) * τ).re = y (inl 2) - y (inl 0) * τ.re := by simp
  have him : ((y (inl 2) : ℂ) - y (inl 0) * τ).im = -(y (inl 0) * τ.im) := by simp
  rw [hre, him]
  push_cast
  linear_combination (2 * (y (inl 2) : ℝ) * y (inl 0)) * h2 - (2 * (y (inl 0) : ℝ) ^ 2) * hn

/-- Every element `m + nτ` of `ℤ + ℤτ` is a period. -/
theorem periodPrin_surj (m n : ℤ) : ∃ y ∈ trPrin b c, periodPrin τ y = m + n * τ :=
  ⟨m • tr1 b + (-n) • tr2 c,
    Submodule.add_mem _ (Submodule.smul_mem _ _ tr1_mem) (Submodule.smul_mem _ _ tr2_mem),
    by simp [periodPrin, tr1, tr2]⟩

/-- The period determines the class. -/
theorem periodPrin_injOn (hτ : τ.im ≠ 0) {y y' : L6} (hy : y ∈ trPrin b c) (hy' : y' ∈ trPrin b c)
    (he : periodPrin τ y = periodPrin τ y') : y = y' := by
  have key : ((y (inl 2) - y' (inl 2) : ℤ) : ℂ) + ((y' (inl 0) - y (inl 0) : ℤ) : ℂ) * τ = 0 := by
    simp only [periodPrin] at he
    push_cast
    linear_combination he
  obtain ⟨h1, h2⟩ := int_add_int_mul_eq_zero hτ key
  rw [(mem_trPrin_iff y).mp hy, (mem_trPrin_iff y').mp hy', show y (inl 2) = y' (inl 2) by linarith,
    show y (inl 0) = y' (inl 0) by linarith]

/-- **The period map**: the pairing of `y ∈ T` with the `(2,0)`-class `Ω = omegaProd τ τ` is
`(τ − τ̄)·conj(y₁₄ − y₁₂τ)`. So the isometry `T ≅ ℤ[τ]` is the period of the holomorphic
2-form, up to the constant `τ − τ̄ = 2i Im τ`. -/
theorem wedge_omegaProd_eq_period (hτ : τ.im ≠ 0) (h : τ ^ 2 + b * τ + c = 0) {y : L6}
    (hy : y ∈ trPrin b c) :
    wedgeWith (omegaProd τ τ) (latticeToComplex (Fin 3) y) = (τ - conj τ) * conj (periodPrin τ y) := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  have hs := add_conj_eq hτ h
  have hp := mul_conj_eq hτ h
  simp only [wedgeWith_apply, dualVec, omegaProd, pluckerSign, Fintype.sum_sum_type,
    Fin.sum_univ_three, latticeToComplex_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, periodPrin,
    map_sub, map_mul, map_intCast]
  rw [h1, h2, h3, h4]
  push_cast
  linear_combination (y (inl 0) : ℂ) * hp - (y (inl 2) : ℂ) * hs

/-! ### The glue: `Λ²ℤ⁴/(NS ⊕ T) ≅ T^∨/T ≅ NS^∨/NS` -/

/-- `x ↦ x·y`, as a linear form. -/
def interL (y : L6) : L6 →ₗ[ℤ] ℤ where
  toFun x := inter x y
  map_add' x x' := inter_add_left x x' y
  map_smul' m x := inter_smul_left m x y

theorem interL_apply (x y : L6) : interL y x = inter x y := rfl

/-- The Gram matrix of `T`. -/
def trGram (b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![2, b; b, 2 * c]

/-- **The discriminant group of `T`**: `T^∨/T = ℤ²/[[2,b],[b,2c]]ℤ²` (in the dual basis). -/
abbrev discT (b c : ℤ) := (Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.toLin' (trGram b c))

/-- `x ↦ (x·tr1, x·tr2)`, the projection `Λ²ℤ⁴ → T^∨`. -/
def glueVec (b c : ℤ) : L6 →ₗ[ℤ] (Fin 2 → ℤ) := LinearMap.pi ![interL (tr1 b), interL (tr2 c)]

theorem glueVec_apply (x : L6) : glueVec b c x = ![inter x (tr1 b), inter x (tr2 c)] := by
  ext i
  fin_cases i <;> rfl

/-- **The glue map** `Λ²ℤ⁴ → T^∨/T`. -/
def gluePrin (b c : ℤ) : L6 →ₗ[ℤ] discT b c := (LinearMap.range _).mkQ ∘ₗ glueVec b c

theorem glueVec_tr (m n : ℤ) :
    glueVec b c (m • tr1 b + n • tr2 c) = Matrix.toLin' (trGram b c) ![m, n] := by
  ext i
  fin_cases i <;>
    simp [glueVec_apply, inter_apply, tr1, tr2, trGram, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

theorem glueVec_eq_zero_iff (x : L6) : glueVec b c x = 0 ↔ x ∈ nsPrin b c := by
  rw [mem_nsPrin]
  constructor
  · intro h0
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    simp [glueVec_apply, inter_tr1, inter_tr2] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;> simp [glueVec_apply, inter_tr1, inter_tr2, h1, h2] <;> ring

theorem glueVec_surjective : Function.Surjective (glueVec b c) := by
  intro v
  refine ⟨Sum.elim ![0, 0, v 0] ![-v 1, 0, 0], ?_⟩
  ext i
  fin_cases i <;> simp [glueVec_apply, inter_tr1, inter_tr2]

theorem gluePrin_surjective : Function.Surjective (gluePrin b c) :=
  (Submodule.mkQ_surjective _).comp glueVec_surjective

/-- **The kernel of the glue map is `NS ⊕ T`.** -/
theorem ker_gluePrin : LinearMap.ker (gluePrin b c) = nsPrin b c ⊔ trPrin b c := by
  ext x
  rw [LinearMap.mem_ker, gluePrin, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Submodule.mem_sup]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨x - (v 0 • tr1 b + v 1 • tr2 c), ?_, v 0 • tr1 b + v 1 • tr2 c,
      Submodule.add_mem _ (Submodule.smul_mem _ _ tr1_mem) (Submodule.smul_mem _ _ tr2_mem),
      sub_add_cancel _ _⟩
    rw [← glueVec_eq_zero_iff, map_sub, glueVec_tr, ← hv]
    have : (![v 0, v 1] : Fin 2 → ℤ) = v := by ext i; fin_cases i <;> rfl
    rw [this, sub_self]
  · rintro ⟨n, hn, t, ht, rfl⟩
    refine ⟨![t (inl 2), t (inl 0)], ?_⟩
    rw [map_add, (glueVec_eq_zero_iff n).mpr hn, zero_add, (mem_trPrin_iff t).mp ht, glueVec_tr]
    simp [tr1, tr2]

/-- **`Λ²ℤ⁴/(NS ⊕ T) ≅ T^∨/T`.** -/
noncomputable def glueEquivPrin (b c : ℤ) : (L6 ⧸ (nsPrin b c ⊔ trPrin b c)) ≃ₗ[ℤ] discT b c :=
  (Submodule.quotEquivOfEq _ _ ker_gluePrin.symm).trans
    ((gluePrin b c).quotKerEquivOfSurjective gluePrin_surjective)

/-- `[[2,b],[b,2c]]` is injective on `ℤ²` when `b² ≠ 4c`. -/
theorem trGram_injective (hD : b ^ 2 < 4 * c) : Function.Injective (Matrix.toLin' (trGram b c)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [trGram, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hne : 4 * c - b ^ 2 ≠ 0 := by linarith
  have hv1 : v 1 = 0 := by
    have : (4 * c - b ^ 2) * v 1 = 0 := by linear_combination 2 * h1 - b * h0
    exact (mul_eq_zero.mp this).resolve_left hne
  have hv0 : v 0 = 0 := by rw [hv1] at h0; linarith
  ext i; fin_cases i
  · exact hv0
  · exact hv1

/-- **`|T^∨/T| = 4c − b² = |D|`.** -/
theorem card_discT (hD : b ^ 2 < 4 * c) : Nat.card (discT b c) = (4 * c - b ^ 2).natAbs := by
  set N := LinearMap.range (Matrix.toLin' (trGram b c))
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective _ (trGram_injective hD)
  have h := Submodule.natAbs_det_equiv N e
  have hcomp : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin 2 → ℤ) →+ N) =
      Matrix.toLin' (trGram b c) := by
    apply LinearMap.ext
    intro v
    rfl
  rw [hcomp, LinearMap.det_toLin'] at h
  rw [← h, trGram, Matrix.det_fin_two_of]
  congr 1
  ring

/-- **`|Λ²ℤ⁴/(NS ⊕ T)| = |D|`.** -/
theorem card_glue_principal (hD : b ^ 2 < 4 * c) :
    Nat.card (L6 ⧸ (nsPrin b c ⊔ trPrin b c)) = (4 * c - b ^ 2).natAbs := by
  rw [Nat.card_congr (glueEquivPrin b c).toEquiv, card_discT hD]

/-- **`[Λ²ℤ⁴ : NS ⊕ T] = |D|`.** -/
theorem index_glue_principal (hD : b ^ 2 < 4 * c) :
    (nsPrin b c ⊔ trPrin b c).toAddSubgroup.index = (4 * c - b ^ 2).natAbs :=
  card_glue_principal hD

/-! ### The Néron–Severi side of the glue -/

/-- The Gram matrix of the four curves. -/
def nsGram (b c : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, c; 1, 0, 1, 1; 1, 1, 0, 1 + b + c; c, 1, 1 + b + c, 0]

/-- **The discriminant group of `NS`**: `NS^∨/NS = ℤ⁴/G_NS ℤ⁴`. -/
abbrev discNS (b c : ℤ) := (Fin 4 → ℤ) ⧸ LinearMap.range (Matrix.toLin' (nsGram b c))

/-- `x ↦ (x·f_i)_i`, the projection `Λ²ℤ⁴ → NS^∨`. -/
def glueNSVec (b c : ℤ) : L6 →ₗ[ℤ] (Fin 4 → ℤ) := LinearMap.pi fun i ↦ interL (fourCurves b c i)

/-- The glue map `Λ²ℤ⁴ → NS^∨/NS`. -/
def glueNSPrin (b c : ℤ) : L6 →ₗ[ℤ] discNS b c := (LinearMap.range _).mkQ ∘ₗ glueNSVec b c

theorem glueNSVec_apply (x : L6) :
    glueNSVec b c x = ![x (inr 1), x (inl 1), x (inl 1) + x (inr 1) - x (inl 2) - x (inr 2),
      x (inr 1) + c * x (inl 1) + x (inr 0) + c * x (inl 0) + b * x (inl 2)] := by
  ext i
  fin_cases i <;>
    simp [glueNSVec, interL_apply, fourCurves, inter_apply, classEx0_eq, class0xE_eq, classDiag_eq,
      classGraphTau_eq] <;> ring

theorem glueNSVec_combo (v : Fin 4 → ℤ) :
    glueNSVec b c (v 0 • classEx0 + v 1 • class0xE + v 2 • classDiag + v 3 • classGraphTau b c) =
      Matrix.toLin' (nsGram b c) v := by
  rw [glueNSVec_apply]
  ext i
  fin_cases i <;>
    simp [nsGram, Matrix.mulVec, dotProduct, Fin.sum_univ_four, classEx0_eq, class0xE_eq,
      classDiag_eq, classGraphTau_eq] <;> ring

/-- **The kernel of `x ↦ (x·f_i)` is `T`.** -/
theorem glueNSVec_eq_zero_iff (x : L6) : glueNSVec b c x = 0 ↔ x ∈ trPrin b c := by
  rw [glueNSVec_apply, mem_trPrin]
  constructor
  · intro h0
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    have h3 := congrFun h0 2
    have h4 := congrFun h0 3
    simp at h1 h2 h3 h4
    refine ⟨h2, h1, by linarith, by rw [h1, h2] at h4; linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    ext i
    fin_cases i <;> simp [h1, h2, h3, h4] <;> ring

theorem glueNSVec_surjective : Function.Surjective (glueNSVec b c) := by
  intro v
  -- preimages of the standard basis: `e₂₄ + e₂₃ − e₃₄`, `e₁₃ + e₂₃ − c e₃₄`, `−e₂₃`, `e₃₄`
  refine ⟨Sum.elim ![0, v 1, 0]
    ![-v 0 - c * v 1 + v 3, v 0, v 0 + v 1 - v 2], ?_⟩
  rw [glueNSVec_apply]
  ext i
  fin_cases i <;> simp <;> ring

theorem glueNSPrin_surjective : Function.Surjective (glueNSPrin b c) :=
  (Submodule.mkQ_surjective _).comp glueNSVec_surjective

/-- **The kernel of the `NS`-glue is again `NS ⊕ T`.** -/
theorem ker_glueNSPrin : LinearMap.ker (glueNSPrin b c) = nsPrin b c ⊔ trPrin b c := by
  ext x
  rw [LinearMap.mem_ker, glueNSPrin, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Submodule.mem_sup]
  constructor
  · rintro ⟨v, hv⟩
    set n := v 0 • classEx0 + v 1 • class0xE + v 2 • classDiag + v 3 • classGraphTau b c with hn
    have hnmem : n ∈ nsPrin b c := by
      rw [← span_fourCurves, hn, algPrin]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
    refine ⟨n, hnmem, x - n, ?_, add_sub_cancel _ _⟩
    rw [← glueNSVec_eq_zero_iff, map_sub, hn, glueNSVec_combo, hv, sub_self]
  · rintro ⟨n, hn, t, ht, rfl⟩
    rw [← span_fourCurves, algPrin, Submodule.mem_span_insert] at hn
    obtain ⟨a0, z0, hz0, rfl⟩ := hn
    rw [Submodule.mem_span_insert] at hz0
    obtain ⟨a1, z1, hz1, rfl⟩ := hz0
    rw [Submodule.mem_span_insert] at hz1
    obtain ⟨a2, z2, hz2, rfl⟩ := hz1
    rw [Submodule.mem_span_singleton] at hz2
    obtain ⟨a3, rfl⟩ := hz2
    refine ⟨![a0, a1, a2, a3], ?_⟩
    rw [map_add, (glueNSVec_eq_zero_iff t).mpr ht, add_zero, ← glueNSVec_combo]
    simp [add_assoc]

/-- **`Λ²ℤ⁴/(NS ⊕ T) ≅ NS^∨/NS`.** -/
noncomputable def glueNSEquivPrin (b c : ℤ) : (L6 ⧸ (nsPrin b c ⊔ trPrin b c)) ≃ₗ[ℤ] discNS b c :=
  (Submodule.quotEquivOfEq _ _ ker_glueNSPrin.symm).trans
    ((glueNSPrin b c).quotKerEquivOfSurjective glueNSPrin_surjective)

/-- **The discriminant groups match: `NS^∨/NS ≅ T^∨/T`** (Nikulin's gluing of a primitive sublattice
of the even unimodular `Λ²ℤ⁴` with its orthogonal complement). -/
noncomputable def discEquivPrin (b c : ℤ) : discNS b c ≃ₗ[ℤ] discT b c :=
  (glueNSEquivPrin b c).symm.trans (glueEquivPrin b c)

/-- **The isomorphism is induced by the two projections**: `x ↦ (x·f_i)` and `x ↦ (x·tr_k)`. -/
theorem discEquivPrin_glue (x : L6) : discEquivPrin b c (glueNSPrin b c x) = gluePrin b c x := by
  have h1 : (glueNSEquivPrin b c) (Submodule.Quotient.mk x) = glueNSPrin b c x := rfl
  have h2 : (glueEquivPrin b c) (Submodule.Quotient.mk x) = gluePrin b c x := rfl
  rw [discEquivPrin, LinearEquiv.trans_apply, ← h1, LinearEquiv.symm_apply_apply, h2]

theorem card_discNS (hD : b ^ 2 < 4 * c) : Nat.card (discNS b c) = (4 * c - b ^ 2).natAbs := by
  rw [Nat.card_congr (discEquivPrin b c).toEquiv, card_discT hD]

end TauTrack.Corners.FourCurves
