import TauTrack.S73.PrincipalPolarisation
import TauCeti.NumberTheory.ModularForms.ThetaSeries.D4
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# A genus-two curve on `E × E` for `E = ℂ/ℤ[√−2]`

S73 (`docs/S73-PLAN.md` §8.19). The reduction of `PrincipalPolarisation.lean` (`m = 1`, one class)
run over `ℤ[√−d]` for any `d`, and closed for `d = −2`, where a second class appears.

**Hermitian forms over `ℤ[√d]`.** `hermD α β φ = [[α, φ̄], [φ, β]]`; the shear, swap and sign
change `shearD_hermD`, `swapD_hermD`, `negD_hermD`.

**`ℤ[√−2]`: two classes.** `exists_isUnit_hermD_eq`: **every positive definite binary Hermitian
form over `ℤ[√−2]` of determinant `1` is `GL₂(ℤ[√−2])`-equivalent to `1` or to
`H₂ = [[2, 1 − √−2], [1 + √−2, 2]]`**. Reduction: a shear puts `|Re φ|, |Im φ| ≤ α/2`, so
`N(φ) ≤ 3α²/4`; if `β ≥ α` then `α² ≤ 1 + N(φ)` forces `α ≤ 2`, and `α = 2` forces
`φ = ±1 ± √−2`, normalised by a swap and a sign. `re_mul_H₂_mul_conjTranspose`: every value
`x H₂ xᴴ` is even, so **`H₂` is not equivalent to `1`**, not even by a non-invertible `g`
(`mul_H₂_mul_conjTranspose_ne_one`).

**Geometry, any `d`.** `A = E × E` with `E = ℂ/ℤ[√d]`, `H₁(A) = ℤ[√d]² = ℤ⁴` in the basis
`(1, 0), (√d, 0), (0, 1), (0, √d)` (`vecD`), `End(A) ⊇ M₂(ℤ[√d])` acting by `realifyD`.
* `curveClassD p q = u ∧ √d·u` for `u = (p, q)`, the class of the elliptic curve
  `z ↦ (pz, qz)`; `curveClassD_eq`: it is `nsClassD (N p) (N q) (p̄q)`.
* `act_realifyD_curveClassD`: `g` carries the curve `(p, q)` to the curve `g(p, q)`;
  `act_realifyD_nsClassD`: on classes, `H ↦ g H gᴴ`.
* `act_omegaD_iff`: `√d ∧ √d` acts on `Λ²H₁` with eigenvalue `−d` exactly on the `nsClassD`
  (`IsNSD`), and `d` on the rest. Read: on `H₁ ⊗ ℂ = T ⊕ T̄`, `√d` is `i√|d|` on `T` and `−i√|d|`
  on `T̄`, so it acts by `|d| = −d` on `T ⊗ T̄ ⊇ H^{1,1}` and by `d` on `Λ²T ⊕ Λ²T̄`: `IsNSD` is
  the Néron–Severi lattice `[hand]`.
* `pf_nsClassD`, `pfPair_nsClassD`: `L² /2 = det H`, and `L · C = αN(q) + βN(p) − 2 Re(φ p q̄)`.

**`d = −2`.**
* `principal_polarisation_two`: **every class with `L² = 2` and `L · [0 × E] > 0` is carried to
  the product polarisation `[E × 0] + [0 × E]` or to `L₂ = nsClassD 2 2 (1 + √−2)`**.
* `not_act_realifyD_L₂`: no endomorphism carries `L₂` to the product polarisation.
* `pfPair_L₂_curveClassD_even`: **`L₂ · C` is even for every elliptic curve `z ↦ (pz, qz)`**, so
  never `1`; `L₂ · C = 2` for `E × 0`, `0 × E` and the diagonal.
* `polar_d4Vec`, `det_d4Mat`: the quadratic form `(p, q) ↦ L₂ · C_{p,q}` on `ℤ[√−2]² = ℤ⁴` is the
  **`D₄` root lattice** (Mathlib's `CartanMatrix.D 4`), with `E × 0` at the central node and
  `0 × E` at a leaf.
* `ncard_qL_eq`: `toD4` is an isometry onto TauCeti's `checkerboardLattice 4`, so **the maps
  `f : E → A` with `L₂ · f_*[E] = n` number `r_{D₄}(n)`**: `24` in degree `2` (`ncard_qL_two`),
  `24 σ_odd(m)` in degree `2m` (`ncard_qL_two_mul`), none in odd degree (`ncard_qL_odd`). The
  generating function is TauCeti's `Θ_{D₄} = 2 E₂(2τ) − E₂(τ)` on `Γ₀(2)`.
* `isNSD_neg_one_iff`, `nsClassD_neg_one`, `realifyD_neg_one`, `curveClassD_neg_one`: at `d = −1`
  this is the `ℤ[i]` layer of `HermitianNS.lean`, where `IsNS` is proved to be the Hodge condition.

Reading. A principal polarisation on an abelian surface is either a sum `E₁ + E₂` of elliptic
curves with `E₁ · E₂ = 1`, so `L · E₁ = 1`, or the theta divisor of a smooth genus-two curve whose
Jacobian it is (Weil; Torelli `[memory]`). `L₂ · C` is never `1`, so `(E × E, L₂) ≅ (Jac C, Θ)` for
a smooth genus-two curve `C`, and by the classification `C` is the only one up to isomorphism
(`[hand]`, from Torelli). This is the case `m = 2` of Hayashida–Nishi (1965) `[memory]`.
`Aut(A, L₂) = U(H₂)` has order `48` (`[script]`), which is `|GL₂(𝔽₃)|`; the genus-two curve with
`48` automorphisms is Bolza's `y² = x⁵ − x` `[memory]`, whose point counts match `E × E` at every
odd `p < 200` up to twist (`[script]`). The `24` maps of degree `2` (`ncard_qL_two`) are
primitive, hence embeddings, and give `12` elliptic curves with `L₂ · C = 2` up to sign; these
match the `12` non-hyperelliptic involutions of `GL₂(𝔽₃)`, each `σ` giving `C → C/σ` (`[hand]`).
-/

open TauTrack.S41.Wedge Matrix

namespace TauTrack.S73.GenusTwoCurve

/-! ## Hermitian forms over `ℤ[√d]` -/

section Forms

variable {d : ℤ}

/-- The Hermitian matrix `[[α, φ̄], [φ, β]]` over `ℤ[√d]`. -/
def hermD (α β : ℤ) (φ : Zsqrtd d) : Matrix (Fin 2) (Fin 2) (Zsqrtd d) :=
  !![(α : Zsqrtd d), star φ; φ, (β : Zsqrtd d)]

/-- The shear `(z, w) ↦ (z, tz + w)`. -/
def shearD (t : Zsqrtd d) : Matrix (Fin 2) (Fin 2) (Zsqrtd d) := !![1, 0; t, 1]

/-- The swap `(z, w) ↦ (w, z)`. -/
def swapD : Matrix (Fin 2) (Fin 2) (Zsqrtd d) := !![0, 1; 1, 0]

/-- The sign change `(z, w) ↦ (z, −w)`. -/
def negD : Matrix (Fin 2) (Fin 2) (Zsqrtd d) := !![1, 0; 0, -1]

theorem isUnit_det_shearD (t : Zsqrtd d) : IsUnit (shearD t).det := by
  simp [shearD, det_fin_two_of]

theorem isUnit_det_swapD : IsUnit (swapD : Matrix (Fin 2) (Fin 2) (Zsqrtd d)).det := by
  simp [swapD, det_fin_two_of]

theorem isUnit_det_negD : IsUnit (negD : Matrix (Fin 2) (Fin 2) (Zsqrtd d)).det := by
  simp [negD, det_fin_two_of]

/-- **The shear moves `φ` to `φ + αt`.** -/
theorem shearD_hermD (t : Zsqrtd d) (α β : ℤ) (φ : Zsqrtd d) :
    shearD t * hermD α β φ * (shearD t).conjTranspose =
      hermD α (β + α * t.norm + 2 * (φ * star t).re) (φ + (α : Zsqrtd d) * t) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [shearD, hermD, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Zsqrtd.re_mul,
      Zsqrtd.im_mul, Zsqrtd.norm_def] <;> ring

/-- **The swap exchanges `α` and `β`.** -/
theorem swapD_hermD (α β : ℤ) (φ : Zsqrtd d) :
    swapD * hermD α β φ * swapD.conjTranspose = hermD β α (star φ) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [swapD, hermD, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

/-- **The sign change negates `φ`.** -/
theorem negD_hermD (α β : ℤ) (φ : Zsqrtd d) :
    negD * hermD α β φ * negD.conjTranspose = hermD α β (-φ) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [negD, hermD, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem hermD_one_one_zero : hermD 1 1 (0 : Zsqrtd d) = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [hermD]

theorem conj_mul_assoc (g h H : Matrix (Fin 2) (Fin 2) (Zsqrtd d)) :
    g * h * H * (g * h).conjTranspose = g * (h * H * h.conjTranspose) * g.conjTranspose := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

end Forms

/-! ## `ℤ[√−2]`: the two unimodular forms -/

section RootTwo

/-- `φ₂ = 1 + √−2`, of norm `3`. -/
def φ₂ : Zsqrtd (-2) := ⟨1, 1⟩

/-- **The second unimodular form** `H₂ = [[2, 1 − √−2], [1 + √−2, 2]]`. -/
def H₂ : Matrix (Fin 2) (Fin 2) (Zsqrtd (-2)) := hermD 2 2 φ₂

theorem det_H₂ : (2 : ℤ) * 2 - φ₂.norm = 1 := by
  simp [φ₂, Zsqrtd.norm_def]

/-- Rounding in `ℤ[√−2]`: some `t` has `|Re(φ + αt)|, |Im(φ + αt)| ≤ α/2`. -/
theorem exists_round (φ : Zsqrtd (-2)) {α : ℤ} (hα : 0 < α) :
    ∃ t : Zsqrtd (-2), 4 * (φ + α * t).re ^ 2 ≤ α ^ 2 ∧ 4 * (φ + α * t).im ^ 2 ≤ α ^ 2 := by
  obtain ⟨k, hk⟩ := PrincipalPolarisation.exists_sq_le φ.re α hα
  obtain ⟨l, hl⟩ := PrincipalPolarisation.exists_sq_le φ.im α hα
  refine ⟨⟨k, l⟩, ?_, ?_⟩
  · simpa [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using hk
  · simpa [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using hl

/-- The last step: a reduced form with `β ≥ α` is `1` or `H₂`. -/
theorem reduced_eq (α β : ℤ) (φ : Zsqrtd (-2)) (hα : 0 < α) (hαβ : α ≤ β)
    (hre : 4 * φ.re ^ 2 ≤ α ^ 2) (him : 4 * φ.im ^ 2 ≤ α ^ 2) (hdet : α * β - φ.norm = 1) :
    ∃ g : Matrix (Fin 2) (Fin 2) (Zsqrtd (-2)), IsUnit g.det ∧
      (g * hermD α β φ * g.conjTranspose = 1 ∨ g * hermD α β φ * g.conjTranspose = H₂) := by
  obtain ⟨r, s⟩ := φ
  simp only [Zsqrtd.norm_def] at hre him hdet
  have hα2 : α ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hαβ hα.le, sq_nonneg r, sq_nonneg s]
  have hr : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith
  have hs : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hs0, hs1⟩ := hs
  interval_cases α <;> interval_cases r <;> interval_cases s
  all_goals norm_num at hre
  all_goals norm_num at him
  all_goals (try (norm_num at hdet; omega))
  · -- `α = 1`, `φ = 0`
    obtain rfl : β = 1 := by norm_num at hdet; omega
    exact ⟨1, by simp, Or.inl (by ext i j <;> fin_cases i <;> fin_cases j <;> simp [hermD])⟩
  · -- `φ = −1 − √−2`
    obtain rfl : β = 2 := by norm_num at hdet; omega
    refine ⟨negD, isUnit_det_negD, Or.inr ?_⟩
    rw [negD_hermD, H₂, φ₂]
    congr 1
  · -- `φ = −1 + √−2`
    obtain rfl : β = 2 := by norm_num at hdet; omega
    refine ⟨negD * swapD, ?_, Or.inr ?_⟩
    · rw [det_mul]
      exact isUnit_det_negD.mul isUnit_det_swapD
    · rw [conj_mul_assoc, swapD_hermD, negD_hermD, H₂, φ₂]
      congr 1
  · -- `φ = 1 − √−2`
    obtain rfl : β = 2 := by norm_num at hdet; omega
    refine ⟨swapD, isUnit_det_swapD, Or.inr ?_⟩
    rw [swapD_hermD, H₂, φ₂]
    congr 1
  · -- `φ = 1 + √−2`
    obtain rfl : β = 2 := by norm_num at hdet; omega
    exact ⟨1, by simp, Or.inr (by simp [H₂, φ₂])⟩

/-- **Unimodular positive definite binary Hermitian forms over `ℤ[√−2]` are equivalent to `1`
or to `H₂`.** -/
theorem exists_isUnit_hermD_eq :
    ∀ (n : ℕ) (α β : ℤ) (φ : Zsqrtd (-2)), α = n → 0 < α → α * β - φ.norm = 1 →
      ∃ g : Matrix (Fin 2) (Fin 2) (Zsqrtd (-2)), IsUnit g.det ∧
        (g * hermD α β φ * g.conjTranspose = 1 ∨ g * hermD α β φ * g.conjTranspose = H₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α β φ hn hα hdet
  obtain ⟨t, hre, him⟩ := exists_round φ hα
  set φ' := φ + α * t with hφ'
  set β' := β + α * t.norm + 2 * (φ * star t).re with hβ'
  have hdet' : α * β' - φ'.norm = 1 := by
    have h0 := hdet
    simp only [hβ', hφ', Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul,
      Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_star, Zsqrtd.im_star] at h0 ⊢
    linear_combination h0
  have hN : φ'.norm = φ'.re ^ 2 + 2 * φ'.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hβpos : 0 < β' := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le (not_lt.mp h), sq_nonneg φ'.re,
      sq_nonneg φ'.im]
  have hS := shearD_hermD t α β φ
  by_cases hlt : β' < α
  · -- `β′ < α`: swap and descend
    have hdet'' : β' * α - (star φ').norm = 1 := by
      have h0 := hdet'
      simp only [Zsqrtd.norm_def, Zsqrtd.re_star, Zsqrtd.im_star] at h0 ⊢
      linear_combination h0
    obtain ⟨g', hg', hg'H⟩ := ih β'.toNat (by omega) β' α (star φ') (by omega) hβpos hdet''
    refine ⟨g' * swapD * shearD t, ?_, ?_⟩
    · rw [det_mul, det_mul]
      exact (hg'.mul isUnit_det_swapD).mul (isUnit_det_shearD t)
    · rw [conj_mul_assoc, conj_mul_assoc, hS, ← hβ', ← hφ', swapD_hermD]
      exact hg'H
  · -- `β′ ≥ α`: reduced
    obtain ⟨g₀, hg₀, hg₀H⟩ := reduced_eq α β' φ' hα (not_lt.mp hlt) hre him hdet'
    refine ⟨g₀ * shearD t, ?_, ?_⟩
    · rw [det_mul]
      exact hg₀.mul (isUnit_det_shearD t)
    · rw [conj_mul_assoc, hS, ← hβ', ← hφ']
      exact hg₀H

/-- **Every value of `H₂` is even**: the `(0, 0)` entry of `g H₂ gᴴ` is
`2 (N a + N b + Re(b φ₂ ā))` for the first row `(a, b)` of `g`. -/
theorem re_mul_H₂_mul_conjTranspose (g : Matrix (Fin 2) (Fin 2) (Zsqrtd (-2))) :
    ((g * H₂ * g.conjTranspose) 0 0).re =
      2 * ((g 0 0).norm + (g 0 1).norm + (g 0 1 * φ₂ * star (g 0 0)).re) := by
  simp [H₂, hermD, φ₂, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Zsqrtd.re_mul,
    Zsqrtd.im_mul, Zsqrtd.norm_def]
  ring

/-- **`H₂` is not equivalent to `1`**, not even by a non-invertible `g`. -/
theorem mul_H₂_mul_conjTranspose_ne_one (g : Matrix (Fin 2) (Fin 2) (Zsqrtd (-2))) :
    g * H₂ * g.conjTranspose ≠ 1 := by
  intro h
  have h0 := re_mul_H₂_mul_conjTranspose g
  rw [h] at h0
  simp at h0
  omega

end RootTwo

/-! ## Geometry: `NS(E × E)` for `E = ℂ/ℤ[√d]` -/

section Geometry

variable {d : ℤ}

/-- The coordinates of `(p, q) ∈ ℤ[√d]²` in the basis `(1, 0), (√d, 0), (0, 1), (0, √d)`. -/
def vecD (p q : Zsqrtd d) : Fin 4 → ℤ := ![p.re, p.im, q.re, q.im]

/-- `M₂(ℤ[√d])` acting on `ℤ[√d]² = ℤ⁴`: each entry `z` becomes `[[Re z, d Im z], [Im z, Re z]]`. -/
def realifyD (g : Matrix (Fin 2) (Fin 2) (Zsqrtd d)) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![(g 0 0).re, d * (g 0 0).im, (g 0 1).re, d * (g 0 1).im;
    (g 0 0).im, (g 0 0).re, (g 0 1).im, (g 0 1).re;
    (g 1 0).re, d * (g 1 0).im, (g 1 1).re, d * (g 1 1).im;
    (g 1 0).im, (g 1 0).re, (g 1 1).im, (g 1 1).re]

theorem realifyD_mulVec_vecD (g : Matrix (Fin 2) (Fin 2) (Zsqrtd d)) (p q : Zsqrtd d) :
    realifyD g *ᵥ vecD p q = vecD (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) := by
  funext k
  fin_cases k <;>
    simp [realifyD, vecD, mulVec, dotProduct, Fin.sum_univ_four, Zsqrtd.re_mul, Zsqrtd.im_mul] <;>
    ring

/-- The Plücker vector `u ∧ v`, in the coordinates `(12, 13, 14, 23, 24, 34)` of S41. -/
def wedge {R : Type*} [CommRing R] (u v : Fin 4 → R) : Fin 6 → R :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
    u 1 * v 2 - u 2 * v 1, u 1 * v 3 - u 3 * v 1, u 2 * v 3 - u 3 * v 2]

/-- `g (u ∧ v) = gu ∧ gv`. -/
theorem act_wedge {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (u v : Fin 4 → R) :
    act M (wedge u v) = wedge (M *ᵥ u) (M *ᵥ v) := by
  funext k
  fin_cases k <;>
    simp [act, coords, antisym, wedge, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- The class `α [E × 0]^∨ … `: the Hermitian matrix `[[α, φ̄], [φ, β]]` as a class in `Λ²ℤ⁴`. -/
def nsClassD (d : ℤ) (α β : ℤ) (φ : Zsqrtd d) : Fin 6 → ℤ :=
  ![α, d * φ.im, φ.re, -φ.re, -φ.im, β]

/-- **The class of the elliptic curve `z ↦ (pz, qz)`**: `u ∧ √d·u` for `u = (p, q)`. -/
def curveClassD (d : ℤ) (p q : Zsqrtd d) : Fin 6 → ℤ :=
  wedge (vecD p q) (vecD (Zsqrtd.sqrtd * p) (Zsqrtd.sqrtd * q))

theorem curveClassD_eq (p q : Zsqrtd d) :
    curveClassD d p q = nsClassD d p.norm q.norm (star p * q) := by
  funext k
  fin_cases k <;>
    simp [curveClassD, nsClassD, wedge, vecD, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.norm_def] <;>
    ring

/-- **`g` carries the curve `(p, q)` to the curve `g (p, q)`.** -/
theorem act_realifyD_curveClassD (g : Matrix (Fin 2) (Fin 2) (Zsqrtd d)) (p q : Zsqrtd d) :
    act (realifyD g) (curveClassD d p q) =
      curveClassD d (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) := by
  rw [curveClassD, act_wedge, realifyD_mulVec_vecD, realifyD_mulVec_vecD, curveClassD,
    show g 0 0 * (Zsqrtd.sqrtd * p) + g 0 1 * (Zsqrtd.sqrtd * q) =
      Zsqrtd.sqrtd * (g 0 0 * p + g 0 1 * q) by ring,
    show g 1 0 * (Zsqrtd.sqrtd * p) + g 1 1 * (Zsqrtd.sqrtd * q) =
      Zsqrtd.sqrtd * (g 1 0 * p + g 1 1 * q) by ring]

/-- **On classes, `g` acts by `H ↦ g H gᴴ`.** -/
theorem act_realifyD_nsClassD (g : Matrix (Fin 2) (Fin 2) (Zsqrtd d)) (α β : ℤ) (φ : Zsqrtd d) :
    act (realifyD g) (nsClassD d α β φ) =
      nsClassD d ((g * hermD α β φ * g.conjTranspose) 0 0).re
        ((g * hermD α β φ * g.conjTranspose) 1 1).re ((g * hermD α β φ * g.conjTranspose) 1 0) := by
  funext k
  fin_cases k <;>
    simp [act, coords, antisym, realifyD, nsClassD, hermD, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_four, conjTranspose_apply, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- `L² / 2 = det H`. -/
theorem pf_nsClassD (α β : ℤ) (φ : Zsqrtd d) : pf (nsClassD d α β φ) = α * β - φ.norm := by
  simp [pf, nsClassD, Zsqrtd.norm_def]
  ring

/-- The intersection form on classes. -/
theorem pfPair_nsClassD (α β α' β' : ℤ) (φ φ' : Zsqrtd d) :
    pfPair (nsClassD d α β φ) (nsClassD d α' β' φ') = α * β' + β * α' - 2 * (φ * star φ').re := by
  simp [pfPair, nsClassD, Zsqrtd.re_mul]
  ring

/-- **`L · C = α N(q) + β N(p) − 2 Re(φ p q̄)`.** -/
theorem pfPair_nsClassD_curveClassD (α β : ℤ) (φ p q : Zsqrtd d) :
    pfPair (nsClassD d α β φ) (curveClassD d p q) =
      α * q.norm + β * p.norm - 2 * (φ * p * star q).re := by
  rw [curveClassD_eq, pfPair_nsClassD]
  simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

/-- **The Néron–Severi condition**: eigenvalue `−d` of `√d ∧ √d`. -/
def IsNSD (d : ℤ) (a : Fin 6 → ℤ) : Prop := a 1 + d * a 4 = 0 ∧ a 2 + a 3 = 0

/-- Multiplication by `√d` on both factors. -/
def omegaD : Matrix (Fin 2) (Fin 2) (Zsqrtd d) := !![Zsqrtd.sqrtd, 0; 0, Zsqrtd.sqrtd]

theorem act_omegaD (a : Fin 6 → ℤ) :
    act (realifyD (omegaD : Matrix (Fin 2) (Fin 2) (Zsqrtd d))) a =
      ![-d * a 0, d ^ 2 * a 4, d * a 3, d * a 2, a 1, -d * a 5] := by
  funext k
  fin_cases k <;>
    simp [act, coords, antisym, realifyD, omegaD, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- **`IsNSD` is the `−d`-eigenspace of `√d ∧ √d`**. -/
theorem act_omegaD_iff (hd : d ≠ 0) (a : Fin 6 → ℤ) :
    act (realifyD (omegaD : Matrix (Fin 2) (Fin 2) (Zsqrtd d))) a = -d • a ↔ IsNSD d a := by
  rw [act_omegaD, IsNSD]
  constructor
  · intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h1 h2
    refine ⟨?_, ?_⟩
    · have : d * (a 1 + d * a 4) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 this).resolve_left hd
    · have : d * (a 2 + a 3) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left hd
  · rintro ⟨h1, h2⟩
    funext k
    fin_cases k <;> simp <;>
      first
        | linear_combination d * h1
        | linear_combination d * h2
        | linear_combination h1

theorem isNSD_nsClassD (α β : ℤ) (φ : Zsqrtd d) : IsNSD d (nsClassD d α β φ) := by
  simp [IsNSD, nsClassD]

theorem eq_nsClassD_of_isNSD {a : Fin 6 → ℤ} (ha : IsNSD d a) :
    a = nsClassD d (a 0) (a 5) ⟨a 2, -a 4⟩ := by
  obtain ⟨h1, h2⟩ := ha
  funext k
  fin_cases k <;> simp [nsClassD] <;> linarith

theorem isNSD_curveClassD (p q : Zsqrtd d) : IsNSD d (curveClassD d p q) := by
  rw [curveClassD_eq]
  exact isNSD_nsClassD _ _ _

/-! ### `d = −1` is S73's `ℤ[i]` layer -/

/-- At `d = −1`, `IsNSD` is `IsNS`, which is the Hodge condition (`mem_hodgeClasses_iff`). -/
theorem isNSD_neg_one_iff (a : Fin 6 → ℤ) : IsNSD (-1) a ↔ HermitianNS.IsNS a := by
  simp only [IsNSD, HermitianNS.IsNS]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

theorem nsClassD_neg_one (α β : ℤ) (φ : GaussianInt) :
    nsClassD (-1) α β φ = HermitianNS.nsClass α β φ := by
  funext k
  fin_cases k <;> simp [nsClassD, HermitianNS.nsClass]

theorem realifyD_neg_one (g : Matrix (Fin 2) (Fin 2) GaussianInt) :
    realifyD g = HermitianNS.realify g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realifyD, HermitianNS.realify]

theorem curveClassD_neg_one (p q : GaussianInt) :
    curveClassD (-1) p q = HermitianNS.curveClass p q := by
  rw [curveClassD_eq, nsClassD_neg_one]
  rfl

end Geometry

/-! ## `d = −2`: the genus-two curve -/

section GenusTwo

/-- **The product polarisation** `[E × 0] + [0 × E]`. -/
def productD : Fin 6 → ℤ := nsClassD (-2) 1 1 0

theorem curveClassD_add_curveClassD :
    curveClassD (-2) 1 0 + curveClassD (-2) 0 1 = productD := by
  rw [curveClassD_eq, curveClassD_eq]
  funext k
  fin_cases k <;> simp [productD, nsClassD, Zsqrtd.norm_def]

/-- **The second principal polarisation** `L₂`, of matrix `H₂`. -/
def L₂ : Fin 6 → ℤ := nsClassD (-2) 2 2 φ₂

theorem pf_L₂ : pf L₂ = 1 := by
  rw [L₂, pf_nsClassD]
  exact det_H₂

theorem isNSD_L₂ : IsNSD (-2) L₂ := isNSD_nsClassD _ _ _

/-- `L₂ · C = 2 (N p + N q − Re(φ₂ p q̄))`. -/
theorem pfPair_L₂_curveClassD (p q : Zsqrtd (-2)) :
    pfPair L₂ (curveClassD (-2) p q) = 2 * (p.norm + q.norm - (φ₂ * p * star q).re) := by
  rw [L₂, pfPair_nsClassD_curveClassD]
  ring

/-- **`L₂ · C` is even for every elliptic curve `z ↦ (pz, qz)`.** -/
theorem pfPair_L₂_curveClassD_even (p q : Zsqrtd (-2)) :
    Even (pfPair L₂ (curveClassD (-2) p q)) := by
  rw [pfPair_L₂_curveClassD]
  exact even_two_mul _

/-- **No elliptic curve meets `L₂` once.** -/
theorem pfPair_L₂_curveClassD_ne_one (p q : Zsqrtd (-2)) :
    pfPair L₂ (curveClassD (-2) p q) ≠ 1 := by
  rw [pfPair_L₂_curveClassD]
  omega

/-- `L₂ · [E × 0] = L₂ · [0 × E] = L₂ · Δ = 2`: degree-two elliptic curves. -/
theorem pfPair_L₂_three_curves :
    pfPair L₂ (curveClassD (-2) 1 0) = 2 ∧ pfPair L₂ (curveClassD (-2) 0 1) = 2 ∧
      pfPair L₂ (curveClassD (-2) 1 1) = 2 := by
  simp only [pfPair_L₂_curveClassD]
  refine ⟨?_, ?_, ?_⟩ <;> simp [φ₂, Zsqrtd.norm_def]

/-- The product polarisation meets `E × 0` once. -/
theorem pfPair_productD_curveClassD :
    pfPair productD (curveClassD (-2) 1 0) = 1 := by
  rw [productD, pfPair_nsClassD_curveClassD]
  simp [Zsqrtd.norm_def]

/-- `L · [0 × E] = α`. -/
theorem pfPair_nsClassD_curveClassD_zero_one (α β : ℤ) (φ : Zsqrtd (-2)) :
    pfPair (nsClassD (-2) α β φ) (curveClassD (-2) 0 1) = α := by
  rw [pfPair_nsClassD_curveClassD]
  simp [Zsqrtd.norm_def]

/-- **Every principal polarisation of `E × E` is the product one or `L₂`, up to an automorphism**:
a Néron–Severi class with `L² = 2` and `L · [0 × E] > 0` is carried to `[E × 0] + [0 × E]` or to
`L₂` by some `g ∈ GL₂(ℤ[√−2])`. -/
theorem principal_polarisation_two {a : Fin 6 → ℤ} (ha : IsNSD (-2) a) (h1 : pf a = 1)
    (hpos : 0 < pfPair a (curveClassD (-2) 0 1)) :
    ∃ g : Matrix (Fin 2) (Fin 2) (Zsqrtd (-2)), IsUnit g.det ∧
      (act (realifyD g) a = productD ∨ act (realifyD g) a = L₂) := by
  rw [eq_nsClassD_of_isNSD ha] at h1 hpos ⊢
  rw [pf_nsClassD] at h1
  rw [pfPair_nsClassD_curveClassD_zero_one] at hpos
  obtain ⟨g, hg, hgH⟩ := exists_isUnit_hermD_eq (a 0).toNat (a 0) (a 5) ⟨a 2, -a 4⟩ (by omega)
    hpos h1
  refine ⟨g, hg, ?_⟩
  rw [act_realifyD_nsClassD]
  rcases hgH with h | h
  · left
    rw [h]
    funext k
    fin_cases k <;> simp [productD, nsClassD]
  · right
    rw [h]
    funext k
    fin_cases k <;> simp [L₂, H₂, hermD, nsClassD]

/-- **No endomorphism carries `L₂` to the product polarisation.** -/
theorem not_act_realifyD_L₂ (g : Matrix (Fin 2) (Fin 2) (Zsqrtd (-2))) :
    act (realifyD g) L₂ ≠ productD := by
  intro h
  rw [L₂, act_realifyD_nsClassD] at h
  have h0 := congrFun h 0
  simp only [nsClassD, productD] at h0
  have he := re_mul_H₂_mul_conjTranspose g
  rw [H₂] at he
  simp at h0
  omega

/-- Witness: `L₂` and the product polarisation satisfy the hypotheses of
`principal_polarisation_two`. -/
theorem principal_polarisation_two_witness :
    (IsNSD (-2) L₂ ∧ pf L₂ = 1 ∧ 0 < pfPair L₂ (curveClassD (-2) 0 1)) ∧
      (IsNSD (-2) productD ∧ pf productD = 1 ∧ 0 < pfPair productD (curveClassD (-2) 0 1)) := by
  refine ⟨⟨isNSD_L₂, pf_L₂, ?_⟩, ⟨isNSD_nsClassD _ _ _, ?_, ?_⟩⟩
  · rw [L₂, pfPair_nsClassD_curveClassD_zero_one]
    norm_num
  · rw [productD, pf_nsClassD]
    simp [Zsqrtd.norm_def]
  · rw [productD, pfPair_nsClassD_curveClassD_zero_one]
    norm_num

/-! ### The `D₄` lattice of elliptic curves -/

/-- The quadratic form `(p, q) ↦ L₂ · C_{p,q}` on `Hom(E, A) = ℤ[√−2]²`. -/
def qL (x : Zsqrtd (-2) × Zsqrtd (-2)) : ℤ := pfPair L₂ (curveClassD (-2) x.1 x.2)

/-- Four roots: `(−√−2, 1)`, `E × 0`, `0 × E`, `(√−2, −1 + √−2)`. -/
def d4Vec : Fin 4 → Zsqrtd (-2) × Zsqrtd (-2) :=
  ![(⟨0, -1⟩, 1), (1, 0), (0, 1), (⟨0, 1⟩, ⟨-1, 1⟩)]

/-- **The polar form of `qL` on the four roots is twice the `D₄` Cartan matrix** (Mathlib's
`CartanMatrix.D 4`, central node `1`). -/
theorem polar_d4Vec (i j : Fin 4) :
    qL (d4Vec i + d4Vec j) - qL (d4Vec i) - qL (d4Vec j) = 2 * CartanMatrix.D 4 i j := by
  simp only [qL, pfPair_L₂_curveClassD, CartanMatrix.D_four]
  fin_cases i <;> fin_cases j <;>
    simp [d4Vec, φ₂, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul]

/-- Their coordinates in `ℤ⁴`. -/
def d4Mat : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i => vecD (d4Vec i).1 (d4Vec i).2

/-- **They are a `ℤ`-basis of `ℤ[√−2]²`.** -/
theorem det_d4Mat : d4Mat.det = 1 := by
  simp [d4Mat, d4Vec, vecD, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  decide

/-! ### Counting maps `E → A` by degree: the theta series of `D₄` -/

open TauCeti TauCeti.IntegralLattice

/-- The coordinates of `(p, q)` in Conway–Sloane's `D₄ ⊂ ℤ⁴` (integer vectors of even sum). -/
def toD4Z (x : Zsqrtd (-2) × Zsqrtd (-2)) : Fin 4 → ℤ :=
  ![x.2.im - x.1.im, x.1.re + x.1.im - x.2.im, -x.1.re + x.1.im + x.2.re + x.2.im,
    -x.1.im - x.2.re + x.2.im]

/-- The same vector in `ℚ⁴`. -/
def toD4 (x : Zsqrtd (-2) × Zsqrtd (-2)) : Fin 4 → ℚ := fun i => (toD4Z x i : ℚ)

theorem toD4_mem (x : Zsqrtd (-2) × Zsqrtd (-2)) : toD4 x ∈ checkerboardCarrier 4 :=
  mem_checkerboardCarrier_of_even_sum (toD4Z x) (fun _ => rfl)
    ⟨x.2.im, by simp [Fin.sum_univ_four, toD4Z]; ring⟩

/-- **`L₂ · C_{p,q}` is the `D₄` norm of `toD4 (p, q)`.** -/
theorem norm_toD4 (x : Zsqrtd (-2) × Zsqrtd (-2)) :
    (checkerboardLattice 4).norm (toD4 x) = (qL x : ℚ) := by
  rw [norm_apply, checkerboardLattice_form_apply, qL, pfPair_L₂_curveClassD]
  simp [Fin.sum_univ_four, toD4, toD4Z, φ₂, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

theorem toD4_injective : Function.Injective toD4 := by
  rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ ⟨⟨a', b'⟩, ⟨c', e'⟩⟩ h
  have hZ : ∀ i, toD4Z (⟨a, b⟩, ⟨c, e⟩) i = toD4Z (⟨a', b'⟩, ⟨c', e'⟩) i :=
    fun i => Int.cast_injective (α := ℚ) (congrFun h i)
  have h0 := hZ 0
  have h1 := hZ 1
  have h2 := hZ 2
  have h3 := hZ 3
  simp [toD4Z] at h0 h1 h2 h3
  have he : e = e' := by omega
  have hb : b = b' := by omega
  have ha : a = a' := by omega
  have hc : c = c' := by omega
  subst ha hb hc he
  rfl

theorem exists_toD4_eq {y : Fin 4 → ℚ} (hy : y ∈ checkerboardCarrier 4) :
    ∃ x, toD4 x = y := by
  obtain ⟨hz, m, hm⟩ := (mem_checkerboardCarrier_iff y).1 hy
  choose z hz using hz
  have hsum : z 0 + z 1 + z 2 + z 3 = 2 * m := by
    have := hm
    simp only [Fin.sum_univ_four, hz] at this
    exact_mod_cast this
  have hZ : toD4Z (⟨z 0 + z 1, m - z 0⟩, ⟨z 0 - z 3, m⟩) = z := by
    funext i
    fin_cases i <;> simp [toD4Z] <;> omega
  exact ⟨_, funext fun i => by rw [toD4, hZ, hz]⟩

/-- `toD4` as a map into the lattice. -/
def toD4L (x : Zsqrtd (-2) × Zsqrtd (-2)) : checkerboardLattice 4 :=
  ⟨toD4 x, by rw [checkerboardLattice_carrier]; exact toD4_mem x⟩

theorem toD4L_injective : Function.Injective toD4L :=
  fun _ _ h => toD4_injective (congrArg Subtype.val h)

/-- **`Hom(E, A) = ℤ[√−2]²` with `f ↦ L₂ · f_*[E]` is the lattice `D₄`**: the maps of each
degree are counted by the representation numbers of `D₄`. -/
theorem ncard_qL_eq (n : ℤ) :
    {x | qL x = n}.ncard = (checkerboardLattice 4).representationNumber n := by
  rw [representationNumber_def, ← Set.ncard_image_of_injective _ toD4L_injective]
  congr 1
  ext ⟨y, hy⟩
  rw [mem_vectorsOfNorm, Set.mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [← hxy]
    change (checkerboardLattice 4).norm (toD4 x) = n
    rw [norm_toD4, show qL x = n from hx]
  · intro hyn
    rw [checkerboardLattice_carrier] at hy
    obtain ⟨x, rfl⟩ := exists_toD4_eq hy
    refine ⟨x, ?_, rfl⟩
    change (checkerboardLattice 4).norm (toD4 x) = n at hyn
    rw [norm_toD4] at hyn
    exact_mod_cast hyn

/-- **`24` maps `E → A` meet `L₂` in degree `2`**: `12` elliptic curves up to sign, the `24`
roots of `D₄`. -/
theorem ncard_qL_two : {x | qL x = 2}.ncard = 24 := by
  have h := ncard_qL_eq 2
  push_cast at h
  rw [h, representationNumber_checkerboardLattice_four_two]

/-- **The maps of degree `2m` number `24 σ_odd(m)`**, the `q^m` coefficient of
`2 E₂(2τ) − E₂(τ)` (TauCeti `thetaFormRealModelCheckerboardLatticeFour_eq_neg_correctedE2`). -/
theorem ncard_qL_two_mul {m : ℕ} (hm : m ≠ 0) :
    {x | qL x = 2 * m}.ncard = 24 * ∑ d ∈ m.divisors with Odd d, d := by
  have h := ncard_qL_eq (2 * m)
  push_cast at h
  rw [h, representationNumber_checkerboardLattice_four_two_mul hm]

/-- No map has odd degree. -/
theorem ncard_qL_odd (n : ℤ) (hn : Odd n) : {x | qL x = n}.ncard = 0 := by
  have h : {x | qL x = n} = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have he := pfPair_L₂_curveClassD_even x.1 x.2
    rw [← qL, show qL x = n from hx] at he
    exact (Int.not_even_iff_odd.2 hn) he
  rw [h, Set.ncard_empty]

end GenusTwo

end TauTrack.S73.GenusTwoCurve
