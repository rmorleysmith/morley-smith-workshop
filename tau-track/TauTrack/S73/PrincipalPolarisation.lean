import TauTrack.S73.HermitianNS

/-!
# `E_i × E_i` has one principal polarisation up to automorphism

S73 (`docs/S73-PLAN.md` §8.18). In `HermitianNS.lean`, `NS(E_i × E_i) ≅ Herm₂(ℤ[i])` with
`L²/2 = det H`, and `End(A) = M₂(ℤ[i])` acts by `H ↦ g H gᴴ`. A principal polarisation is an ample
class with `L² = 2`: a positive definite Hermitian matrix of determinant `1`.

* `shear_herm`, `swap_herm`: the shear `(z, w) ↦ (z, tz + w)` moves `φ` to `φ + αt`, and the swap
  exchanges `α` and `β`.
* `exists_isUnit_herm_eq_one`: **every positive definite binary Hermitian form over `ℤ[i]` of
  determinant `1` is `GL₂(ℤ[i])`-equivalent to the identity**. Reduction: a shear puts
  `|Re φ|, |Im φ| ≤ α/2`, so `N(φ) ≤ α²/2`; then `αβ = 1 + N(φ)` forces `β < α` unless `α = 1`,
  and a swap lowers `α`.
* `principal_polarisation`: **every class `L` with `L² = 2` and `L · [0 × E] > 0` is the image of
  the product polarisation `[E × 0] + [0 × E]` under an automorphism of `A`**.

Reading. On an abelian surface a class with `L² > 0` and `L · C > 0` for one curve `C` is ample
(the ample cone is a component of the positive cone; `[memory]`). So `E_i × E_i` has exactly one
principal polarisation up to automorphism, the product one, whose theta divisor
`E × 0 + 0 × E` is reducible. Hence `E_i × E_i` is not the Jacobian of a smooth curve of genus two
(Weil: a principally polarised abelian surface with irreducible theta divisor is a Jacobian, and
conversely `[memory]`). This is the case `m = 1` of Hayashida–Nishi (1965): `E × E` with `E` having
CM by the maximal order of `ℚ(√−m)` contains a smooth genus-two curve exactly when
`m ∉ {1, 3, 7, 15}` `[memory]`. On `ℍ₂`: every period matrix of `E_i × E_i` is
`Sp₄(ℤ)`-equivalent to `i·1₂`, on the diagonal, where `χ₁₀` vanishes (§7.1,
`DiagonalOrderTwo`) `[hand]`. The class number one of these Hermitian forms is classical (the
unimodular Hermitian lattices over `ℤ[i]` of rank `2`; `[memory]`).
-/

open TauTrack.S41.Wedge TauTrack.S73.HermitianNS Matrix

namespace TauTrack.S73.PrincipalPolarisation

/-- The shear `(z, w) ↦ (z, tz + w)`. -/
def shear (t : GaussianInt) : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 0; t, 1]

/-- The swap `(z, w) ↦ (w, z)`. -/
def swap : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, 1; 1, 0]

theorem isUnit_det_shear (t : GaussianInt) : IsUnit (shear t).det := by
  simp [shear, det_fin_two_of]

theorem isUnit_det_swap : IsUnit swap.det := by
  simp [swap, det_fin_two_of]

/-- **The shear moves `φ` to `φ + αt`.** -/
theorem shear_herm (t : GaussianInt) (α β : ℤ) (φ : GaussianInt) :
    shear t * herm α β φ * (shear t).conjTranspose =
      herm α (β + α * t.norm + 2 * (φ * star t).re) (φ + α * t) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [shear, herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Zsqrtd.re_mul,
      Zsqrtd.im_mul, Zsqrtd.norm_def] <;> ring

/-- **The swap exchanges `α` and `β`.** -/
theorem swap_herm (α β : ℤ) (φ : GaussianInt) :
    swap * herm α β φ * swap.conjTranspose = herm β α (star φ) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [swap, herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem herm_one_one_zero : herm 1 1 0 = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [herm]

/-- Rounding: some `k` has `4(r + αk)² ≤ α²`. -/
theorem exists_sq_le (r α : ℤ) (hα : 0 < α) : ∃ k : ℤ, 4 * (r + α * k) ^ 2 ≤ α ^ 2 := by
  refine ⟨-((2 * r + α) / (2 * α)), ?_⟩
  have h := Int.mul_ediv_add_emod (2 * r + α) (2 * α)
  have h0 := Int.emod_nonneg (2 * r + α) (by omega : 2 * α ≠ 0)
  have h1 := Int.emod_lt_of_pos (2 * r + α) (by omega : 0 < 2 * α)
  set m := (2 * r + α) % (2 * α)
  set q := (2 * r + α) / (2 * α)
  have e : 2 * (r + α * -q) = m - α := by linarith
  nlinarith

/-- Rounding in `ℤ[i]`: some `t` has `2 N(φ + αt) ≤ α²`. -/
theorem exists_norm_le (φ : GaussianInt) {α : ℤ} (hα : 0 < α) :
    ∃ t : GaussianInt, 2 * (φ + α * t).norm ≤ α ^ 2 := by
  obtain ⟨k, hk⟩ := exists_sq_le φ.re α hα
  obtain ⟨l, hl⟩ := exists_sq_le φ.im α hα
  refine ⟨⟨k, l⟩, ?_⟩
  simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  nlinarith

/-- **Unimodular positive definite binary Hermitian forms over `ℤ[i]` are all equivalent to
the identity.** -/
theorem exists_isUnit_herm_eq_one :
    ∀ (n : ℕ) (α β : ℤ) (φ : GaussianInt), α = n → 0 < α → α * β - φ.norm = 1 →
      ∃ g : Matrix (Fin 2) (Fin 2) GaussianInt, IsUnit g.det ∧
        g * herm α β φ * g.conjTranspose = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α β φ hn hα hdet
  obtain ⟨t, ht⟩ := exists_norm_le φ hα
  set φ' := φ + α * t with hφ'
  set β' := β + α * t.norm + 2 * (φ * star t).re with hβ'
  have hdet' : α * β' - φ'.norm = 1 := by
    have h0 := hdet
    simp only [hβ', hφ', Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul,
      Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_star, Zsqrtd.im_star] at h0 ⊢
    linear_combination h0
  have hN : 0 ≤ φ'.norm := Zsqrtd.norm_nonneg (by norm_num) φ'
  have hβpos : 0 < β' := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le (not_lt.mp h)]
  have hS := shear_herm t α β φ
  rcases (show α = 1 ∨ 2 ≤ α by omega) with h1 | h2
  · -- `α = 1`: then `φ′ = 0` and `β′ = 1`
    have hN0 : φ'.norm = 0 := by
      rw [h1] at ht
      omega
    have hφ0 : φ' = 0 := (Zsqrtd.norm_eq_zero_iff (by norm_num) φ').1 hN0
    have hβ1 : β' = 1 := by
      rw [h1, hN0] at hdet'
      linarith
    refine ⟨shear t, isUnit_det_shear t, ?_⟩
    rw [hS, ← hβ', ← hφ', hφ0, hβ1, h1, herm_one_one_zero]
  · -- `α ≥ 2`: then `β′ < α`, swap and descend
    have hlt : β' < α := by
      by_contra h
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp h) hα.le]
    have hdet'' : β' * α - (star φ').norm = 1 := by
      have h0 := hdet'
      simp only [Zsqrtd.norm_def, Zsqrtd.re_star, Zsqrtd.im_star] at h0 ⊢
      linear_combination h0
    obtain ⟨g', hg', hg'H⟩ := ih β'.toNat (by omega) β' α (star φ') (by omega) hβpos hdet''
    refine ⟨g' * swap * shear t, ?_, ?_⟩
    · rw [det_mul, det_mul]
      exact (hg'.mul isUnit_det_swap).mul (isUnit_det_shear t)
    · have e : g' * swap * shear t * herm α β φ * (g' * swap * shear t).conjTranspose =
          g' * (swap * (shear t * herm α β φ * (shear t).conjTranspose) * swap.conjTranspose) *
            g'.conjTranspose := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [e, hS, ← hβ', ← hφ', swap_herm, hg'H]

/-- The product polarisation `[E × 0] + [0 × E]` is `[[1, 0], [0, 1]]`. -/
theorem curveClass_add_curveClass : curveClass 1 0 + curveClass 0 1 = nsClass 1 1 0 := by
  funext k
  fin_cases k <;> simp [curveClass, nsClass, Zsqrtd.norm_def]

/-- **Every principal polarisation of `E_i × E_i` is the product polarisation, up to an
automorphism**: a class with `L² = 2` and `L · [0 × E] = α > 0` is carried to
`[E × 0] + [0 × E]` by some `g ∈ GL₂(ℤ[i])`. -/
theorem principal_polarisation {α β : ℤ} {φ : GaussianInt} (hα : 0 < α)
    (h : pf (nsClass α β φ) = 1) :
    ∃ g : Matrix (Fin 2) (Fin 2) GaussianInt, IsUnit g.det ∧
      act (realify g) (nsClass α β φ) = curveClass 1 0 + curveClass 0 1 := by
  rw [pf_nsClass] at h
  obtain ⟨g, hg, hgH⟩ := exists_isUnit_herm_eq_one α.toNat α β φ (by omega) hα h
  refine ⟨g, hg, ?_⟩
  rw [act_realify_nsClass, hgH, curveClass_add_curveClass]
  simp

/-- `L · [0 × E] = α`: the condition in `principal_polarisation` is positivity against a fibre. -/
theorem pfPair_nsClass_class0xE (α β : ℤ) (φ : GaussianInt) :
    pfPair (nsClass α β φ) (curveClass 0 1) = α := by
  simp [pfPair, nsClass, curveClass, Zsqrtd.norm_def]

end TauTrack.S73.PrincipalPolarisation
