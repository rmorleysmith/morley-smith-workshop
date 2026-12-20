module

public import Mathlib.Algebra.Quaternion
public import TauTrack.Siegel.KleinQuadric

/-!
# The ternary split of `Λ²` of a quaternion algebra

Let `B = ℍ[R, c₁, 0, c₃]` over a commutative ring `R` (`i² = c₁`, `j² = c₃`, `k = ij = −ji`), with
reduced norm `qnrd q = q·q̄` and polar form `qpolar x y = re (x ȳ)`. For `x, y ∈ B` put

* `uL x y = x ȳ − y x̄ = 2·im (x ȳ)`, and
* `uR x y = x̄ y − ȳ x = 2·im (x̄ y)`.

Both have trace zero, and **`qnrd (uL x y) = qnrd (uR x y) = 4·(qnrd x · qnrd y − qpolar x y²)`**,
four times the Gram determinant of `(x, y)` (`qnrd_uL`, `qnrd_uR`).

Extending linearly to `Λ²` (`UL b p = ∑ₖ pₖ · uL (b_{iₖ}) (b_{jₖ})` on the Plücker coordinates `p` of
a basis `b`, in the order `01, 02, 03, 12, 13, 23` of `TauTrack.Siegel.KleinQuadric`):

* `UL_pluckerVec`: `UL b (X ∧ Y) = uL (∑ Xᵢ bᵢ) (∑ Yⱼ bⱼ)`.
* `UL_std`, `UR_std`: in the standard basis `1, i, j, k` the two maps are explicit, and the pair
  `(UL, UR)` is the split of `Λ²` into the two trace-zero spaces (the self-dual and anti-self-dual
  halves for `SO(4) = (SL₂ × SL₂)/±1`; for Hamilton's quaternions they are the `±1` eigenspaces of
  the Hodge star).
* `qnrd_UL_add_UR_std`: `N + N′ = 8·(Λ² Gram)(p)`, and `qnrd_UL_sub_UR_std`:
  `N − N′ = 16 c₁ c₃ · pf p`, with `N = qnrd ∘ UL`, `N′ = qnrd ∘ UR`.
* `qnrd_UL_add_UR`, `qnrd_UL_sub_UR`: the same for any family `b` of four elements, with the
  Gram matrix `gramOf b` of `qpolar` and the coordinate matrix `coordMat b`:
  `N + N′ = 8·pᵀ (Λ² gramOf b) p` and `N − N′ = 16 c₁ c₃ · det (coordMat b) · pf p`.
* `qnrd_UL_eq_UR_of_pf`: a vector with `pf p = 0` has `N = N′`; conversely
  (`pf_eq_zero_of_qnrd_UL_eq_UR`) over a domain of characteristic `≠ 2` with `c₁ c₃ det ≠ 0`.

The identities are classical: `Λ²` of a quaternary quadratic space splits through
`SO(4) = (SL₂ × SL₂)/±1`, and for a quaternion algebra the two factors act on the trace-zero
spaces by `x ↦ g x ḡ` on the left and on the right. No novelty is claimed; the use made of them is
the ternary factorisation of genus-2 orbital sums (`TernarySplit/Count.lean`, `Glue37.lean`).
-/

@[expose] public section

open Quaternion Matrix
open TauTrack.Siegel.KleinQuadric

namespace TauTrack.TernarySplit

variable {R : Type*} [CommRing R] {c₁ c₃ : R}

/-! ## Reduced norm and polar form -/

/-- The reduced norm `t² − c₁x² − c₃y² + c₁c₃z²` of `ℍ[R, c₁, 0, c₃]`. -/
def qnrd (q : ℍ[R, c₁, 0, c₃]) : R :=
  q.re ^ 2 - c₁ * q.imI ^ 2 - c₃ * q.imJ ^ 2 + c₁ * c₃ * q.imK ^ 2

/-- The polar form `re (x ȳ)` of the reduced norm. -/
def qpolar (x y : ℍ[R, c₁, 0, c₃]) : R := (x * star y).re

theorem mul_star_eq_qnrd (q : ℍ[R, c₁, 0, c₃]) : q * star q = ((qnrd q : R) : ℍ[R, c₁, 0, c₃]) := by
  ext <;> simp <;> (try unfold qnrd) <;> ring

theorem star_mul_eq_qnrd (q : ℍ[R, c₁, 0, c₃]) : star q * q = ((qnrd q : R) : ℍ[R, c₁, 0, c₃]) := by
  ext <;> simp <;> (try unfold qnrd) <;> ring

theorem qnrd_mul (x y : ℍ[R, c₁, 0, c₃]) : qnrd (x * y) = qnrd x * qnrd y := by
  simp [qnrd]
  ring

theorem qnrd_star (x : ℍ[R, c₁, 0, c₃]) : qnrd (star x) = qnrd x := by
  simp [qnrd]

theorem qnrd_smul (r : R) (x : ℍ[R, c₁, 0, c₃]) : qnrd (r • x) = r ^ 2 * qnrd x := by
  simp [qnrd]
  ring

theorem qpolar_self (x : ℍ[R, c₁, 0, c₃]) : qpolar x x = qnrd x := by
  simp [qpolar, qnrd]
  ring

theorem qpolar_comm (x y : ℍ[R, c₁, 0, c₃]) : qpolar x y = qpolar y x := by
  simp [qpolar]
  ring

theorem qnrd_add (x y : ℍ[R, c₁, 0, c₃]) : qnrd (x + y) = qnrd x + qnrd y + 2 * qpolar x y := by
  simp [qnrd, qpolar]
  ring

/-- The trace is cyclic: `re (x̄ y) = re (x ȳ)`. -/
theorem re_star_mul (x y : ℍ[R, c₁, 0, c₃]) : (star x * y).re = qpolar x y := by
  simp [qpolar]

/-! ## The two trace-zero vectors of a pair -/

/-- `uL x y = x ȳ − y x̄`, the trace-zero part of `2 x ȳ`; it lies in the left order. -/
def uL (x y : ℍ[R, c₁, 0, c₃]) : ℍ[R, c₁, 0, c₃] := x * star y - y * star x

/-- `uR x y = x̄ y − ȳ x`, the trace-zero part of `2 x̄ y`; it lies in the right order. -/
def uR (x y : ℍ[R, c₁, 0, c₃]) : ℍ[R, c₁, 0, c₃] := star x * y - star y * x

/-- **`uL` has trace zero.** -/
theorem re_uL (x y : ℍ[R, c₁, 0, c₃]) : (uL x y).re = 0 := by
  simp [uL]
  ring

/-- **`uR` has trace zero.** -/
theorem re_uR (x y : ℍ[R, c₁, 0, c₃]) : (uR x y).re = 0 := by
  simp [uR]
  ring

/-- `uL x y = 2·im (x ȳ)`. -/
theorem uL_eq_two_smul_im (x y : ℍ[R, c₁, 0, c₃]) : uL x y = (2 : R) • (x * star y).im := by
  ext <;> simp [uL] <;> ring

/-- `uR x y = 2·im (x̄ y)`. -/
theorem uR_eq_two_smul_im (x y : ℍ[R, c₁, 0, c₃]) : uR x y = (2 : R) • (star x * y).im := by
  ext <;> simp [uR] <;> ring

theorem uL_swap (x y : ℍ[R, c₁, 0, c₃]) : uL y x = -uL x y := by
  simp [uL]

theorem uR_swap (x y : ℍ[R, c₁, 0, c₃]) : uR y x = -uR x y := by
  simp [uR]

/-- **`nrd (x ȳ − y x̄) = 4·(nrd x · nrd y − re (x ȳ)²)`**, four times the Gram determinant. -/
theorem qnrd_uL (x y : ℍ[R, c₁, 0, c₃]) :
    qnrd (uL x y) = 4 * (qnrd x * qnrd y - qpolar x y ^ 2) := by
  simp [qnrd, qpolar, uL]
  ring

/-- **`nrd (x̄ y − ȳ x) = 4·(nrd x · nrd y − re (x ȳ)²)`**, the same Gram determinant. -/
theorem qnrd_uR (x y : ℍ[R, c₁, 0, c₃]) :
    qnrd (uR x y) = 4 * (qnrd x * qnrd y - qpolar x y ^ 2) := by
  simp [qnrd, qpolar, uR]
  ring

/-- **Decomposable vectors have `N = N′`.** -/
theorem qnrd_uL_eq_qnrd_uR (x y : ℍ[R, c₁, 0, c₃]) : qnrd (uL x y) = qnrd (uR x y) := by
  rw [qnrd_uL, qnrd_uR]

/-! ## The linear extension to `Λ²` -/

/-- The standard basis `1, i, j, k`. -/
def stdBasis : Fin 4 → ℍ[R, c₁, 0, c₃] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- `UL b p = ∑ₖ pₖ · uL (b_{iₖ}) (b_{jₖ})`: the linear extension of `uL` to `Λ²`, in the Plücker
coordinates `p` of the basis `b`. -/
def UL (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (p : Fin 6 → R) : ℍ[R, c₁, 0, c₃] :=
  ∑ k, p k • uL (b (pI k)) (b (pJ k))

/-- The linear extension of `uR` to `Λ²`. -/
def UR (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (p : Fin 6 → R) : ℍ[R, c₁, 0, c₃] :=
  ∑ k, p k • uR (b (pI k)) (b (pJ k))

/-- The element with coordinates `x` in the family `b`. -/
def combo (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (x : Fin 4 → R) : ℍ[R, c₁, 0, c₃] := ∑ i, x i • b i

theorem re_UL (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (p : Fin 6 → R) : (UL b p).re = 0 := by
  simp [UL, uL, Fin.sum_univ_six]
  ring

theorem re_UR (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (p : Fin 6 → R) : (UR b p).re = 0 := by
  simp [UR, uR, Fin.sum_univ_six]
  ring

/-- **`UL` extends `uL`**: `UL b (X ∧ Y) = uL (∑ Xᵢ bᵢ) (∑ Yⱼ bⱼ)`. -/
theorem UL_pluckerVec (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (X Y : Fin 4 → R) :
    UL b (pluckerVec X Y) = uL (combo b X) (combo b Y) := by
  ext <;>
    simp [UL, uL, combo, pluckerVec, Fin.sum_univ_six, Fin.sum_univ_four, pI, pJ] <;> ring

/-- **`UR` extends `uR`**. -/
theorem UR_pluckerVec (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (X Y : Fin 4 → R) :
    UR b (pluckerVec X Y) = uR (combo b X) (combo b Y) := by
  ext <;>
    simp [UR, uR, combo, pluckerVec, Fin.sum_univ_six, Fin.sum_univ_four, pI, pJ] <;> ring

/-- `UL` in the standard basis. -/
theorem UL_std (p : Fin 6 → R) :
    UL (stdBasis (c₁ := c₁) (c₃ := c₃)) p =
      ⟨0, 2 * (c₃ * p 5 - p 0), -2 * (p 1 + c₁ * p 4), -2 * (p 2 + p 3)⟩ := by
  ext <;> simp [UL, uL, stdBasis, Fin.sum_univ_six, pI, pJ] <;> ring

/-- `UR` in the standard basis. -/
theorem UR_std (p : Fin 6 → R) :
    UR (stdBasis (c₁ := c₁) (c₃ := c₃)) p =
      ⟨0, 2 * (p 0 + c₃ * p 5), 2 * (p 1 - c₁ * p 4), 2 * (p 2 - p 3)⟩ := by
  ext <;> simp [UR, uR, stdBasis, Fin.sum_univ_six, pI, pJ] <;> ring

/-- The Gram matrix `diag (1, −c₁, −c₃, c₁c₃)` of `qpolar` on the standard basis. -/
def gramStd (c₁ c₃ : R) : Matrix (Fin 4) (Fin 4) R := Matrix.diagonal ![1, -c₁, -c₃, c₁ * c₃]

/-- **`N + N′ = 8·(Λ² Gram)` in the standard basis.** -/
theorem qnrd_UL_add_UR_std (p : Fin 6 → R) :
    qnrd (UL (stdBasis (c₁ := c₁) (c₃ := c₃)) p) + qnrd (UR (stdBasis (c₁ := c₁) (c₃ := c₃)) p) =
      8 * (p ⬝ᵥ (wedge2 (gramStd c₁ c₃) *ᵥ p)) := by
  rw [UL_std, UR_std]
  simp [qnrd, gramStd, wedge2, pI, pJ, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
    Matrix.diagonal_apply]
  ring

/-- **`N − N′ = 16 c₁ c₃ · pf` in the standard basis.** -/
theorem qnrd_UL_sub_UR_std (p : Fin 6 → R) :
    qnrd (UL (stdBasis (c₁ := c₁) (c₃ := c₃)) p) - qnrd (UR (stdBasis (c₁ := c₁) (c₃ := c₃)) p) =
      16 * c₁ * c₃ * pf p := by
  rw [UL_std, UR_std]
  simp [qnrd, pf]
  ring

/-- **The split is an isomorphism onto pairs of trace-zero vectors**: over a field of
characteristic `≠ 2` with `c₁ c₃ ≠ 0`, `p ↦ (UL p, UR p)` is injective from `Λ²` (dimension 6)
into the product of the two trace-zero spaces (dimension 3 + 3), hence bijective onto it. -/
theorem UL_UR_std_injective {K : Type*} [Field K] {c₁ c₃ : K} (h2 : (2 : K) ≠ 0)
    (hc₁ : c₁ ≠ 0) (hc₃ : c₃ ≠ 0) {p p' : Fin 6 → K}
    (hL : UL (stdBasis (c₁ := c₁) (c₃ := c₃)) p = UL stdBasis p')
    (hR : UR (stdBasis (c₁ := c₁) (c₃ := c₃)) p = UR stdBasis p') : p = p' := by
  rw [UL_std, UL_std] at hL
  rw [UR_std, UR_std] at hR
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  simp only [QuaternionAlgebra.mk.injEq] at hL hR
  obtain ⟨-, l1, l2, l3⟩ := hL
  obtain ⟨-, r1, r2, r3⟩ := hR
  have e0 : 4 * (p 0 - p' 0) = 0 := by linear_combination r1 - l1
  have e5 : 4 * c₃ * (p 5 - p' 5) = 0 := by linear_combination r1 + l1
  have e1 : 4 * (p 1 - p' 1) = 0 := by linear_combination r2 - l2
  have e4 : 4 * c₁ * (p 4 - p' 4) = 0 := by linear_combination -(r2 + l2)
  have e2 : 4 * (p 2 - p' 2) = 0 := by linear_combination r3 - l3
  have e3 : 4 * (p 3 - p' 3) = 0 := by linear_combination -(r3 + l3)
  have s0 := sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_left h4)
  have s1 := sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left h4)
  have s2 := sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left h4)
  have s3 := sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left h4)
  have s4 := sub_eq_zero.mp ((mul_eq_zero.mp e4).resolve_left (mul_ne_zero h4 hc₁))
  have s5 := sub_eq_zero.mp ((mul_eq_zero.mp e5).resolve_left (mul_ne_zero h4 hc₃))
  funext k
  fin_cases k <;> assumption

/-! ## Any basis -/

/-- The coordinate matrix of a family `b`: row `i` is `(re, imI, imJ, imK)` of `b i`. -/
def coordMat (b : Fin 4 → ℍ[R, c₁, 0, c₃]) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i r ↦ ![(b i).re, (b i).imI, (b i).imJ, (b i).imK] r

/-- The Gram matrix of the polar form `re (x ȳ)` on a family `b`. -/
def gramOf (b : Fin 4 → ℍ[R, c₁, 0, c₃]) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ qpolar (b i) (b j)

set_option maxHeartbeats 1000000 in
/-- Change of basis: `UL b p = UL std ((Λ² Bᵀ) p)` with `B = coordMat b`. -/
theorem UL_eq_std (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (p : Fin 6 → R) :
    UL b p = UL stdBasis (wedge2 (coordMat b)ᵀ *ᵥ p) := by
  rw [UL_std]
  ext <;>
    simp [UL, uL, coordMat, wedge2, pI, pJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

set_option maxHeartbeats 1000000 in
/-- Change of basis: `UR b p = UR std ((Λ² Bᵀ) p)` with `B = coordMat b`. -/
theorem UR_eq_std (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (p : Fin 6 → R) :
    UR b p = UR stdBasis (wedge2 (coordMat b)ᵀ *ᵥ p) := by
  rw [UR_std]
  ext <;>
    simp [UR, uR, coordMat, wedge2, pI, pJ, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

/-- **`N − N′ = 16 c₁ c₃ · det B · pf`** for the family `b` with coordinate matrix `B`. -/
theorem qnrd_UL_sub_UR (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (p : Fin 6 → R) :
    qnrd (UL b p) - qnrd (UR b p) = 16 * c₁ * c₃ * (coordMat b).det * pf p := by
  rw [UL_eq_std, UR_eq_std, qnrd_UL_sub_UR_std, ← act_eq, pf_act, Matrix.det_transpose]
  ring

/-- `Λ²` is multiplicative: `Λ²(g h) = Λ²g · Λ²h`. -/
theorem wedge2_mul (g h : Matrix (Fin 4) (Fin 4) R) : wedge2 (g * h) = wedge2 g * wedge2 h := by
  have key : ∀ a : Fin 6 → R, wedge2 (g * h) *ᵥ a = (wedge2 g * wedge2 h) *ᵥ a := by
    intro a
    rw [← Matrix.mulVec_mulVec, ← act_eq, ← act_eq, ← act_eq, act_mul]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

/-- `Λ²` commutes with transposition. -/
theorem wedge2_transpose (g : Matrix (Fin 4) (Fin 4) R) : wedge2 gᵀ = (wedge2 g)ᵀ := by
  ext i j
  simp only [wedge2, Matrix.of_apply, Matrix.transpose_apply]
  ring

/-- The Gram matrix of `b` is `B · diag (1, −c₁, −c₃, c₁c₃) · Bᵀ`. -/
theorem gramOf_eq (b : Fin 4 → ℍ[R, c₁, 0, c₃]) :
    gramOf b = coordMat b * gramStd c₁ c₃ * (coordMat b)ᵀ := by
  ext i j
  simp only [gramOf, qpolar, coordMat, gramStd, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp
  ring

/-- `(Aᵀ p)ᵀ M (Aᵀ p) = pᵀ (A M Aᵀ) p`. -/
theorem dotProduct_conj {n : Type*} [Fintype n] (A M : Matrix n n R) (p : n → R) :
    (Aᵀ *ᵥ p) ⬝ᵥ (M *ᵥ (Aᵀ *ᵥ p)) = p ⬝ᵥ ((A * M * Aᵀ) *ᵥ p) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec p A,
    Matrix.mulVec_transpose]

/-- **`N + N′ = 8 · pᵀ (Λ² Gram) p`** for the family `b`, with `Gram = gramOf b`. -/
theorem qnrd_UL_add_UR (b : Fin 4 → ℍ[R, c₁, 0, c₃]) (p : Fin 6 → R) :
    qnrd (UL b p) + qnrd (UR b p) = 8 * (p ⬝ᵥ (wedge2 (gramOf b) *ᵥ p)) := by
  rw [UL_eq_std, UR_eq_std, qnrd_UL_add_UR_std, gramOf_eq, wedge2_mul, wedge2_mul,
    wedge2_transpose, dotProduct_conj]

/-- **Decomposable (`pf = 0`) vectors have `N = N′`**, in any basis. -/
theorem qnrd_UL_eq_UR_of_pf (b : Fin 4 → ℍ[R, c₁, 0, c₃]) {p : Fin 6 → R} (hp : pf p = 0) :
    qnrd (UL b p) = qnrd (UR b p) := by
  have h := qnrd_UL_sub_UR b p
  rw [hp, mul_zero] at h
  exact sub_eq_zero.mp h

/-- **Conversely, `N = N′` forces `pf = 0`** when `16 c₁ c₃ det B` is a non-zero-divisor. -/
theorem pf_eq_zero_of_qnrd_UL_eq_UR [IsDomain R] (b : Fin 4 → ℍ[R, c₁, 0, c₃])
    (hb : 16 * c₁ * c₃ * (coordMat b).det ≠ 0) {p : Fin 6 → R}
    (h : qnrd (UL b p) = qnrd (UR b p)) : pf p = 0 := by
  have h' := qnrd_UL_sub_UR b p
  rw [h, sub_self] at h'
  exact (mul_eq_zero.mp h'.symm).resolve_left hb

end TauTrack.TernarySplit
