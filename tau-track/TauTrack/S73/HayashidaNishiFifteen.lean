import TauTrack.S73.HayashidaNishi
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hayashida–Nishi at `m = 15`

S73 (`docs/S73-PLAN.md` §8.30). `E = ℂ/O₁₅` for the maximal order `O₁₅ = ℤ[ω]`, `ω² = ω − 4`,
`ω = (1 + √−15)/2`, of class number `2`. **Every principal polarisation `L` of `E × E` meets some
elliptic curve once**, so `E × E` carries no smooth genus-two curve: the second exception of
Hayashida–Nishi (1965, `[memory]`).

The elliptic curves on `E × E` are `E` and `E_𝔞 = ℂ/𝔞` (`h = 2`). Curves isomorphic to `E_𝔟` come
from vectors `(p, q) ∈ 𝔟̄²`, with `L · C = deg(p, q) / N(𝔟)` (`HayashidaNishi.lean`, `[hand]`).
The ideals of norm `≤ 3` are `𝔞 = (2, ω)` (`2 ∣ Re`), `𝔞̄ = (2, 1 − ω)` (`2 ∣ Re + Im`) and
`𝔭₃ = (3, 1 + ω)` (`3 ∣ Re − Im`), all in the non-trivial class.

**Minkowski.** `four_mul_deg`: `4α · deg(p, q) = 4 N(αq − φp) + 4 N(p)`, a sum of four squares in
the coordinates of `p` and `αq − φp`. `exists_deg_le_three`: the ellipsoid `deg < 7/2` in `ℝ⁴`
has volume `49π²/30 > 2⁴` against the lattice `ℤ⁴` (Mathlib's
`exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`, the ball volume
`volume_ball_of_dim_even`), so **some curve `(p, q) ≠ 0` has `deg ≤ 3`**.

**The content.** Let `I = (p, q)`.
* `I = O₁₅`: Bézout puts `(p, q)` in a basis, `forms_coprime`. Degree `3` is impossible, since
  `3β − N(φ) = 1` has no solution (`N ≢ 2 (mod 3)`, `not_three_mul_sub_norm`). Degree `2` forces
  `φ ≡ 1 (mod 2)`, and the shear to `φ = 1` leaves `β = 1`: a curve of degree `1`.
* `I ⊆ 𝔪` maximal: `deg(p, q) ∈ 𝔪` (`intCast_deg_mem`), so the residue field has
  characteristic `deg ∈ {2, 3}`. In characteristic `2`, `ω(ω − 1) = 0` there, so `𝔪 = 𝔞` or
  `𝔞̄`; in characteristic `3`, `(ω + 1)² = 0`, so `𝔪 = 𝔭₃` (`mem_of_char_two`,
  `mem_of_char_three`). The curve `(p, q)` comes from `E_𝔪`, with `L · C = deg / N(𝔪) = 1`.

`degree_one_fifteen` collects the four cases; `principal_polarisation_fifteen` states it for
Néron–Severi classes.
-/

open TauTrack.S41.Wedge Matrix TauTrack.S73.GenusTwoCurve TauTrack.S73.HayashidaNishi
open scoped QuadraticAlgebra

namespace TauTrack.S73.HayashidaNishiFifteen

/-- `O₁₅ = ℤ[ω]`, `ω² = ω − 4`: the maximal order of `ℚ(√−15)`. -/
abbrev O₁₅ : Type := QuadraticAlgebra ℤ (-4) 1

/-- **The degree `L · C`** of the curve `(p, q)` for `L = [[α, φ̄], [φ, β]]`. -/
def deg (α β : ℤ) (φ p q : O₁₅) : ℤ :=
  α * QuadraticAlgebra.norm q + β * QuadraticAlgebra.norm p -
    QuadraticAlgebra.trace (φ * p * star q)

theorem pfPair_eq_deg (α β : ℤ) (φ p q : O₁₅) :
    pfPair (nsClassQ (-4) 1 α β φ) (curveClassQ p q) = deg α β φ p q :=
  pfPair_nsClassQ_curveClassQ α β φ p q

theorem norm_fifteen (z : O₁₅) :
    4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 15 * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-! ## The four squares -/

/-- The coordinates `X, Y` of `αq − φp`. -/
def cX (α : ℤ) (φ p q : O₁₅) : ℤ := α * q.re - φ.re * p.re + 4 * φ.im * p.im

def cY (α : ℤ) (φ p q : O₁₅) : ℤ := α * q.im - φ.im * p.re - (φ.re + φ.im) * p.im

/-- **`4α · deg = 4 N(αq − φp) + 4 N(p)`**, as four squares. -/
theorem four_mul_deg (α β : ℤ) (φ p q : O₁₅) (hdet : α * β - QuadraticAlgebra.norm φ = 1) :
    4 * α * deg α β φ p q =
      (2 * cX α φ p q + cY α φ p q) ^ 2 + 15 * cY α φ p q ^ 2 + (2 * p.re + p.im) ^ 2 +
        15 * p.im ^ 2 := by
  simp only [deg, cX, cY, QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star] at hdet ⊢
  linear_combination (4 * (p.re * p.re + p.re * p.im + 4 * p.im * p.im)) * hdet

/-- **A non-zero curve has positive degree.** -/
theorem deg_pos {α β : ℤ} {φ p q : O₁₅} (hα : 0 < α) (hdet : α * β - QuadraticAlgebra.norm φ = 1)
    (hv : p ≠ 0 ∨ q ≠ 0) : 0 < deg α β φ p q := by
  by_contra hle
  push Not at hle
  have key := four_mul_deg α β φ p q hdet
  have h4 : 4 * α * deg α β φ p q ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) hle
  have h1 : p.im ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * cX α φ p q + cY α φ p q), sq_nonneg (cY α φ p q),
      sq_nonneg (2 * p.re + p.im), sq_nonneg p.im]
  have h2 : (2 * p.re + p.im) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * cX α φ p q + cY α φ p q), sq_nonneg (cY α φ p q),
      sq_nonneg (2 * p.re + p.im), sq_nonneg p.im]
  have h3 : cY α φ p q ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * cX α φ p q + cY α φ p q), sq_nonneg (cY α φ p q),
      sq_nonneg (2 * p.re + p.im), sq_nonneg p.im]
  have h5 : (2 * cX α φ p q + cY α φ p q) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * cX α φ p q + cY α φ p q), sq_nonneg (cY α φ p q),
      sq_nonneg (2 * p.re + p.im), sq_nonneg p.im]
  simp only [pow_eq_zero_iff two_ne_zero] at h1 h2 h3 h5
  have hpre : p.re = 0 := by omega
  have hp : p = 0 := QuadraticAlgebra.ext hpre h1
  simp only [cX, cY] at h3 h5
  rw [hpre, h1] at h3 h5
  have h3' : α * q.im = 0 := by linarith
  have hqim : q.im = 0 := (mul_eq_zero.1 h3').resolve_left hα.ne'
  rw [hqim] at h5
  have h5' : α * q.re = 0 := by linarith
  have hqre : q.re = 0 := (mul_eq_zero.1 h5').resolve_left hα.ne'
  have hq : q = 0 := QuadraticAlgebra.ext hqre hqim
  rcases hv with hv | hv <;> contradiction

/-! ## Minkowski: a curve of degree at most `3` -/

section Minkowski

open MeasureTheory Module

/-- The integer matrix of `v ↦ (2X + Y, Y, 2 Re p + Im p, Im p)`. -/
noncomputable def cMat (α : ℤ) (φ : O₁₅) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2 * φ.re - φ.im, 7 * φ.im - φ.re, 2 * α, α;
    -φ.im, -(φ.re + φ.im), 0, α;
    2, 1, 0, 0;
    0, 1, 0, 0]

theorem det_cMat (α : ℤ) (φ : O₁₅) : (cMat α φ).det = 4 * (α : ℝ) ^ 2 := by
  rw [cMat, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix, Fin.succ, Fin.castSucc,
    Fin.castAdd, Fin.castLE]
  ring

/-- The scaling `diag(1, √15, 1, √15) / √(14α)`. -/
noncomputable def dVec (α : ℤ) : Fin 4 → ℝ :=
  ![1 / √(14 * α), √15 / √(14 * α), 1 / √(14 * α), √15 / √(14 * α)]

/-- The linear map with `‖T v‖² = (2/7) deg v`. -/
noncomputable def tMat (α : ℤ) (φ : O₁₅) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (dVec α) * cMat α φ

theorem det_tMat {α : ℤ} (hα : 0 < α) (φ : O₁₅) : (tMat α φ).det = 15 / 49 := by
  have h14 : (0 : ℝ) < 14 * α := by positivity
  have hs : √(14 * (α : ℝ)) ^ 2 = 14 * α := Real.sq_sqrt h14.le
  have hs0 : √(14 * (α : ℝ)) ≠ 0 := (Real.sqrt_pos.2 h14).ne'
  have h15 : √(15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hα0 : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  rw [tMat, det_mul, det_cMat, det_diagonal, Fin.prod_univ_four]
  simp only [dVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  rw [show √(14 * (α : ℝ)) ^ 4 = (√(14 * (α : ℝ)) ^ 2) ^ 2 by ring, hs,
    show √(15 : ℝ) ^ 2 = 15 from h15]
  ring

/-- The lattice point of `(p, q)`. -/
noncomputable def vecR (p q : O₁₅) : Fin 4 → ℝ := ![p.re, p.im, q.re, q.im]

theorem cMat_mulVec (α : ℤ) (φ p q : O₁₅) :
    cMat α φ *ᵥ vecR p q =
      ![((2 * cX α φ p q + cY α φ p q : ℤ) : ℝ), ((cY α φ p q : ℤ) : ℝ),
        ((2 * p.re + p.im : ℤ) : ℝ), ((p.im : ℤ) : ℝ)] := by
  funext k
  fin_cases k <;>
    simp [cMat, vecR, cX, cY, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- **`‖T v‖² = (2/7) deg v`.** -/
theorem sum_sq_tMat {α β : ℤ} (hα : 0 < α) {φ : O₁₅}
    (hdet : α * β - QuadraticAlgebra.norm φ = 1) (p q : O₁₅) :
    ∑ i, (tMat α φ *ᵥ vecR p q) i ^ 2 = 2 / 7 * (deg α β φ p q : ℝ) := by
  have h14 : (0 : ℝ) < 14 * α := by positivity
  have hs : √(14 * (α : ℝ)) ^ 2 = 14 * α := Real.sq_sqrt h14.le
  have hs0 : √(14 * (α : ℝ)) ≠ 0 := (Real.sqrt_pos.2 h14).ne'
  have h15 : √(15 : ℝ) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hα0 : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  have key : (4 * α * deg α β φ p q : ℤ) =
      (2 * cX α φ p q + cY α φ p q) ^ 2 + 15 * cY α φ p q ^ 2 + (2 * p.re + p.im) ^ 2 +
        15 * p.im ^ 2 := four_mul_deg α β φ p q hdet
  have keyR : (4 * α * deg α β φ p q : ℝ) =
      ((2 * cX α φ p q + cY α φ p q : ℤ) : ℝ) ^ 2 + 15 * ((cY α φ p q : ℤ) : ℝ) ^ 2 +
        ((2 * p.re + p.im : ℤ) : ℝ) ^ 2 + 15 * ((p.im : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast key
  rw [tMat, ← mulVec_mulVec, cMat_mulVec, Fin.sum_univ_four]
  simp only [mulVec_diagonal, dVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [mul_pow, div_pow, one_pow, hs, h15]
  field_simp
  linear_combination (-7) * keyR

/-- **Minkowski: some curve `(p, q) ≠ 0` has degree at most `3`.** -/
theorem exists_deg_le_three {α β : ℤ} (hα : 0 < α) {φ : O₁₅}
    (hdet : α * β - QuadraticAlgebra.norm φ = 1) :
    ∃ p q : O₁₅, (p ≠ 0 ∨ q ≠ 0) ∧ deg α β φ p q ≤ 3 := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  set T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Matrix.toEuclideanLin (tMat α φ)
  set s : Set (EuclideanSpace ℝ (Fin 4)) := T ⁻¹' Metric.ball 0 1
  have hdetT : LinearMap.det T = 15 / 49 := by
    rw [show T = Matrix.toLin b b (tMat α φ) from rfl, LinearMap.det_toLin, det_tMat hα]
  have h_fund := ZSpan.isAddFundamentalDomain' b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b volume),
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]
  have hs_vol : volume s = ENNReal.ofReal (49 / 15) * ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [Measure.addHaar_preimage_linearMap volume (by rw [hdetT]; norm_num),
      InnerProductSpace.volume_ball_of_dim_even (k := 2) (by rw [finrank_euclideanSpace_fin]) 0 1,
      hdetT]
    norm_num
  have h_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simpa [s] using hx
  have h_conv : Convex ℝ s := (convex_ball (0 : EuclideanSpace ℝ (Fin 4)) 1).linear_preimage T
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin 4)) <
      volume s := by
    rw [hF, hs_vol, finrank_euclideanSpace_fin, one_mul, ← ENNReal.ofReal_mul (by norm_num)]
    rw [show (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 by norm_num]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    nlinarith [Real.pi_gt_d2]
  obtain ⟨⟨x, hxL⟩, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure h_fund h_symm h_conv hlt
  rw [Submodule.mem_toAddSubgroup, b.mem_span_iff_repr_mem ℤ] at hxL
  choose n hn using hxL
  simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    algebraMap_int_eq, eq_intCast] at hn
  refine ⟨⟨n 0, n 1⟩, ⟨n 2, n 3⟩, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    apply hx0
    ext i
    simp only [ZeroMemClass.coe_zero, PiLp.zero_apply]
    rw [← hn i]
    fin_cases i
    · exact_mod_cast congrArg QuadraticAlgebra.re h1
    · exact_mod_cast congrArg QuadraticAlgebra.im h1
    · exact_mod_cast congrArg QuadraticAlgebra.re h2
    · exact_mod_cast congrArg QuadraticAlgebra.im h2
  · have hxv : WithLp.ofLp x = vecR ⟨n 0, n 1⟩ ⟨n 2, n 3⟩ := by
      funext i
      rw [← hn i]
      fin_cases i <;> rfl
    have hnorm : ‖T x‖ < 1 := by simpa [s] using hxs
    have hsq : ‖T x‖ ^ 2 < 1 := by nlinarith [norm_nonneg (T x)]
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    have hT : ∀ i, (T x) i = (tMat α φ *ᵥ vecR ⟨n 0, n 1⟩ ⟨n 2, n 3⟩) i := by
      intro i
      simp [T, Matrix.toLpLin_apply, hxv]
    simp only [hT] at hsq
    rw [sum_sq_tMat hα hdet] at hsq
    have : (deg α β φ ⟨n 0, n 1⟩ ⟨n 2, n 3⟩ : ℝ) < 7 / 2 := by linarith
    have h4 : (deg α β φ ⟨n 0, n 1⟩ ⟨n 2, n 3⟩ : ℝ) < 4 := by linarith
    have h4' : deg α β φ ⟨n 0, n 1⟩ ⟨n 2, n 3⟩ < 4 := by exact_mod_cast h4
    omega

end Minkowski

/-! ## The content of a short curve -/

section Content

theorem intCast_norm (z : O₁₅) : ((QuadraticAlgebra.norm z : ℤ) : O₁₅) = z * star z := by
  ext <;> simp [QuadraticAlgebra.norm_def] <;> ring

theorem intCast_trace (z : O₁₅) : ((QuadraticAlgebra.trace z : ℤ) : O₁₅) = z + star z := by
  ext <;> simp [QuadraticAlgebra.trace_def]
  ring

/-- `deg(p, q) = α q q̄ + β p p̄ − (φ p q̄ + φ̄ p̄ q)` in `O₁₅`. -/
theorem intCast_deg (α β : ℤ) (φ p q : O₁₅) :
    ((deg α β φ p q : ℤ) : O₁₅) =
      α * (q * star q) + β * (p * star p) - (φ * p * star q + star (φ * p * star q)) := by
  simp only [deg, Int.cast_sub, Int.cast_add, Int.cast_mul, intCast_norm, intCast_trace]

/-- **The degree of a curve in `I²` lies in `I`.** -/
theorem intCast_deg_mem {α β : ℤ} {φ p q : O₁₅} {I : Ideal O₁₅} (hp : p ∈ I) (hq : q ∈ I) :
    ((deg α β φ p q : ℤ) : O₁₅) ∈ I := by
  rw [intCast_deg]
  refine I.sub_mem (I.add_mem (I.mul_mem_left _ (I.mul_mem_right _ hq))
    (I.mul_mem_left _ (I.mul_mem_right _ hp))) (I.add_mem ?_ ?_)
  · exact I.mul_mem_right _ (I.mul_mem_left _ hp)
  · rw [star_mul, star_star]
    exact I.mul_mem_right _ hq

theorem eq_re_add_im (z : O₁₅) : z = (z.re : O₁₅) + (z.im : O₁₅) * ⟨0, 1⟩ := by
  ext <;> simp

/-- `ω² = ω − 4`. -/
theorem omega_mul_omega : (⟨0, 1⟩ : O₁₅) * ⟨0, 1⟩ = ⟨0, 1⟩ - 4 := by
  ext <;> simp

theorem deg_zero_one (α β : ℤ) (φ : O₁₅) : deg α β φ 0 1 = α := by
  simp [deg, QuadraticAlgebra.norm_def]

variable {F : Type*} [Field F]

theorem two_dvd_of_cast (h2 : (2 : F) = 0) {n : ℤ} (hn : (n : F) = 0) : 2 ∣ n := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · exact ⟨k, rfl⟩
  · exfalso
    push_cast at hn
    rw [h2, zero_mul, zero_add] at hn
    exact one_ne_zero hn

theorem three_dvd_of_cast (h3 : (3 : F) = 0) {n : ℤ} (hn : (n : F) = 0) : 3 ∣ n := by
  have h := Int.emod_add_mul_ediv n 3
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · exact Int.dvd_of_emod_eq_zero hr
  · exfalso
    rw [← h, hr] at hn
    push_cast at hn
    rw [h3, zero_mul, add_zero] at hn
    exact one_ne_zero hn
  · exfalso
    rw [← h, hr] at hn
    push_cast at hn
    rw [h3, zero_mul, add_zero] at hn
    have h1 : (1 : F) = 0 := by linear_combination h3 - hn
    exact one_ne_zero h1

/-- The image of `z ∈ 𝔪` in the residue field. -/
theorem mk_eq_zero {𝔪 : Ideal O₁₅} {z : O₁₅} (hz : z ∈ 𝔪) :
    ((z.re : ℤ) : O₁₅ ⧸ 𝔪) + (z.im : O₁₅ ⧸ 𝔪) * Ideal.Quotient.mk 𝔪 ⟨0, 1⟩ = 0 := by
  have h := congrArg (Ideal.Quotient.mk 𝔪) (eq_re_add_im z)
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hz, map_add, map_mul, map_intCast, map_intCast] at h
  exact h.symm

/-- **Characteristic two**: a curve of degree `2` in `𝔪²` has `𝔪 = 𝔞` or `𝔞̄`. -/
theorem mem_of_char_two {α β : ℤ} {φ p q : O₁₅} {𝔪 : Ideal O₁₅} (h𝔪 : 𝔪.IsMaximal)
    (hp : p ∈ 𝔪) (hq : q ∈ 𝔪) (h2 : deg α β φ p q = 2) :
    (2 ∣ p.re ∧ 2 ∣ q.re) ∨ (2 ∣ p.re + p.im ∧ 2 ∣ q.re + q.im) := by
  let _ : Field (O₁₅ ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hd := Ideal.Quotient.eq_zero_iff_mem.2 (intCast_deg_mem (φ := φ) (α := α) (β := β) hp hq)
  rw [h2, map_intCast] at hd
  have h2F : (2 : O₁₅ ⧸ 𝔪) = 0 := by exact_mod_cast hd
  have hpm := mk_eq_zero hp
  have hqm := mk_eq_zero hq
  set w := Ideal.Quotient.mk 𝔪 (⟨0, 1⟩ : O₁₅)
  have hw : w * w = w - 4 := by
    rw [← map_mul, omega_mul_omega, map_sub, map_ofNat]
  have hw2 : w * (w - 1) = 0 := by linear_combination hw - 2 * h2F
  rcases mul_eq_zero.1 hw2 with hw0 | hw1
  · rw [hw0, mul_zero, add_zero] at hpm hqm
    exact Or.inl ⟨two_dvd_of_cast h2F hpm, two_dvd_of_cast h2F hqm⟩
  · have hw1' : w = 1 := by linear_combination hw1
    rw [hw1', mul_one] at hpm hqm
    exact Or.inr ⟨two_dvd_of_cast h2F (by push_cast; exact hpm),
      two_dvd_of_cast h2F (by push_cast; exact hqm)⟩

/-- **Characteristic three**: a curve of degree `3` in `𝔪²` has `𝔪 = 𝔭₃`. -/
theorem mem_of_char_three {α β : ℤ} {φ p q : O₁₅} {𝔪 : Ideal O₁₅} (h𝔪 : 𝔪.IsMaximal)
    (hp : p ∈ 𝔪) (hq : q ∈ 𝔪) (h3 : deg α β φ p q = 3) :
    3 ∣ p.re - p.im ∧ 3 ∣ q.re - q.im := by
  let _ : Field (O₁₅ ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hd := Ideal.Quotient.eq_zero_iff_mem.2 (intCast_deg_mem (φ := φ) (α := α) (β := β) hp hq)
  rw [h3, map_intCast] at hd
  have h3F : (3 : O₁₅ ⧸ 𝔪) = 0 := by exact_mod_cast hd
  have hpm := mk_eq_zero hp
  have hqm := mk_eq_zero hq
  set w := Ideal.Quotient.mk 𝔪 (⟨0, 1⟩ : O₁₅)
  have hw : w * w = w - 4 := by
    rw [← map_mul, omega_mul_omega, map_sub, map_ofNat]
  have hw2 : (w + 1) ^ 2 = 0 := by linear_combination hw + (w - 1) * h3F
  have hw1 : w = -1 := by linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 hw2
  rw [hw1] at hpm hqm
  exact ⟨three_dvd_of_cast h3F (by push_cast; linear_combination hpm),
    three_dvd_of_cast h3F (by push_cast; linear_combination hqm)⟩

end Content

/-! ## A coprime curve of degree `2` or `3` -/

section Coprime

theorem herm_conj_eq (g : Matrix (Fin 2) (Fin 2) O₁₅) (α β : ℤ) (φ : O₁₅) :
    g * herm α β φ * g.conjTranspose =
      herm ((g * herm α β φ * g.conjTranspose) 0 0).re ((g * herm α β φ * g.conjTranspose) 1 1).re
        ((g * herm α β φ * g.conjTranspose) 1 0) := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;> ring

theorem det_herm (α β : ℤ) (φ : O₁₅) :
    (herm α β φ).det = ((α * β - QuadraticAlgebra.norm φ : ℤ) : O₁₅) := by
  rw [herm, det_fin_two_of]
  ext <;> simp [QuadraticAlgebra.norm_def] <;> ring

/-- The `(1, 1)` entry of `g H gᴴ` is the degree of the curve `(−g₁₁, g₁₀)`. -/
theorem re_mul_herm_mul_conjTranspose_one_one (g : Matrix (Fin 2) (Fin 2) O₁₅) (α β : ℤ)
    (φ : O₁₅) :
    ((g * herm α β φ * g.conjTranspose) 1 1).re = deg α β φ (-g 1 1) (g 1 0) := by
  simp [deg, herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
    QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def]
  ring

/-- **`3β − N(φ) = 1` has no solution**: `N ≢ 2 (mod 3)` on `O₁₅`. -/
theorem not_three_mul_sub_norm (β : ℤ) (φ : O₁₅) : 3 * β - QuadraticAlgebra.norm φ ≠ 1 := by
  intro h
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h
  simp only [QuadraticAlgebra.norm_def] at h'
  push_cast at h'
  generalize (φ.re : ZMod 3) = r at h'
  generalize (φ.im : ZMod 3) = s at h'
  generalize (β : ZMod 3) = t at h'
  revert r s t
  decide

/-- **`2β − N(φ) = 1` forces `φ ≡ 1 (mod 2)`.** -/
theorem norm_odd {β : ℤ} {φ : O₁₅} (h : 2 * β - QuadraticAlgebra.norm φ = 1) :
    2 ∣ φ.re - 1 ∧ 2 ∣ φ.im := by
  have h' := congrArg (Int.cast : ℤ → ZMod 2) h
  simp only [QuadraticAlgebra.norm_def] at h'
  push_cast at h'
  have key : ∀ r s t : ZMod 2, 2 * t - (r * r + 1 * r * s - -4 * s * s) = 1 → r = 1 ∧ s = 0 := by
    decide
  obtain ⟨hr, hs⟩ := key _ _ _ h'
  constructor
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (φ.re - 1) 2).1 (by push_cast; rw [hr]; ring)
    exact_mod_cast this
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd φ.im 2).1 hs
    exact_mod_cast this

/-- **A coprime curve of degree `2` or `3`** (`cp + dq = 1`): `(p, q)` is the first vector of a
basis. Degree `3` is impossible; degree `2` shears to a curve of degree `1`. -/
theorem coprime_case {α β : ℤ} {φ p q c d : O₁₅}
    (hdet : α * β - QuadraticAlgebra.norm φ = 1) (hcd : c * p + d * q = 1)
    (h23 : deg α β φ p q = 2 ∨ deg α β φ p q = 3) : ∃ p' q' : O₁₅, deg α β φ p' q' = 1 := by
  let g : Matrix (Fin 2) (Fin 2) O₁₅ := !![q, -p; c, d]
  have hg : g.det = 1 := by
    simp only [g, det_fin_two_of]
    linear_combination hcd
  have hH := herm_conj_eq g α β φ
  have hα' : ((g * herm α β φ * g.conjTranspose) 0 0).re = deg α β φ p q := by
    rw [re_mul_herm_mul_conjTranspose, pfPair_eq_deg]
    simp [g]
  have hdet' : ((g * herm α β φ * g.conjTranspose) 0 0).re *
      ((g * herm α β φ * g.conjTranspose) 1 1).re -
      QuadraticAlgebra.norm ((g * herm α β φ * g.conjTranspose) 1 0) = 1 := by
    have h1 : (g * herm α β φ * g.conjTranspose).det = 1 := by
      rw [det_mul, det_mul, det_conjTranspose, hg, det_herm, hdet]
      simp
    rw [hH, det_herm] at h1
    have h1' := congrArg QuadraticAlgebra.re h1
    simpa using h1'
  rw [hα'] at hdet'
  rcases h23 with h2 | h3
  · rw [h2] at hdet'
    set β' := ((g * herm α β φ * g.conjTranspose) 1 1).re with hβ'
    set φ' := (g * herm α β φ * g.conjTranspose) 1 0 with hφ'
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := norm_odd hdet'
    let t : O₁₅ := ⟨-u, -v⟩
    have hφ1 : φ' + ((2 : ℤ) : O₁₅) * t = 1 := by
      ext
      · simp [t]
        omega
      · simp [t]
        omega
    have hS := shear_herm t 2 β' φ'
    rw [hφ1] at hS
    have hdet'' : 2 * (β' + 2 * QuadraticAlgebra.norm t + QuadraticAlgebra.trace (φ' * star t)) -
        QuadraticAlgebra.norm (φ' + ((2 : ℤ) : O₁₅) * t) = 1 := by
      have h0 := hdet'
      simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def,
        QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at h0 ⊢
      linear_combination h0
    rw [hφ1] at hdet''
    have hN1 : QuadraticAlgebra.norm (1 : O₁₅) = 1 := by simp [QuadraticAlgebra.norm_def]
    have hβ1 : β' + 2 * QuadraticAlgebra.norm t + QuadraticAlgebra.trace (φ' * star t) = 1 := by
      rw [hN1] at hdet''
      omega
    refine ⟨-(shear t * g) 1 1, (shear t * g) 1 0, ?_⟩
    rw [← re_mul_herm_mul_conjTranspose_one_one, conj_mul_assocQ, hH, hα', h2, hS, hβ1]
    simp [herm]
  · rw [h3] at hdet'
    exact absurd hdet' (not_three_mul_sub_norm _ _)

end Coprime

/-! ## The theorem -/

/-- **Every principal polarisation of `E × E`, `E = ℂ/O₁₅`, meets an elliptic curve once**: a
curve from `E` of degree `1`, or a curve from `E_𝔞` given by `p, q ∈ 𝔞`, `𝔞̄` or `𝔭₃` of
degree `N(𝔪) = 2, 2, 3`. -/
theorem degree_one_fifteen {α β : ℤ} (hα : 0 < α) {φ : O₁₅}
    (hdet : α * β - QuadraticAlgebra.norm φ = 1) :
    (∃ p q : O₁₅, deg α β φ p q = 1) ∨
      (∃ p q : O₁₅, 2 ∣ p.re ∧ 2 ∣ q.re ∧ deg α β φ p q = 2) ∨
      (∃ p q : O₁₅, 2 ∣ p.re + p.im ∧ 2 ∣ q.re + q.im ∧ deg α β φ p q = 2) ∨
      (∃ p q : O₁₅, 3 ∣ p.re - p.im ∧ 3 ∣ q.re - q.im ∧ deg α β φ p q = 3) := by
  obtain ⟨p, q, hv, hle⟩ := exists_deg_le_three hα hdet
  have hpos := deg_pos hα hdet hv
  have hcases : deg α β φ p q = 1 ∨ deg α β φ p q = 2 ∨ deg α β φ p q = 3 := by omega
  rcases hcases with h1 | h23
  · exact Or.inl ⟨p, q, h1⟩
  by_cases hI : Ideal.span ({p, q} : Set O₁₅) = ⊤
  · have h1 : (1 : O₁₅) ∈ Ideal.span ({p, q} : Set O₁₅) := by
      rw [hI]
      trivial
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 h1
    exact Or.inl (coprime_case hdet hcd h23)
  · obtain ⟨𝔪, h𝔪, hle𝔪⟩ := Ideal.exists_le_maximal _ hI
    have hp : p ∈ 𝔪 := hle𝔪 (Ideal.subset_span (by simp))
    have hq : q ∈ 𝔪 := hle𝔪 (Ideal.subset_span (by simp))
    rcases h23 with h2 | h3
    · rcases mem_of_char_two h𝔪 hp hq h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr (Or.inl ⟨p, q, ha, hb, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p, q, ha, hb, h2⟩))
    · obtain ⟨ha, hb⟩ := mem_of_char_three h𝔪 hp hq h3
      exact Or.inr (Or.inr (Or.inr ⟨p, q, ha, hb, h3⟩))

/-- **Every principal polarisation of `E × E`, `E = ℂ/O₁₅`, is a sum of elliptic curves**: for a
Néron–Severi class with `L² = 2` and `L · [0 × E] > 0`, some elliptic curve has `L · C = 1`. So
`E × E` is not the Jacobian of a smooth genus-two curve: the exception `m = 15` of
Hayashida–Nishi. -/
theorem principal_polarisation_fifteen {x : Fin 6 → ℤ} (hx : IsNSQ (-4) 1 x) (h1 : pf x = 1)
    (hpos : 0 < pfPair x (curveClassQ (0 : O₁₅) 1)) :
    (∃ p q : O₁₅, pfPair x (curveClassQ p q) = 1) ∨
      (∃ p q : O₁₅, 2 ∣ p.re ∧ 2 ∣ q.re ∧ pfPair x (curveClassQ p q) = 2) ∨
      (∃ p q : O₁₅, 2 ∣ p.re + p.im ∧ 2 ∣ q.re + q.im ∧ pfPair x (curveClassQ p q) = 2) ∨
      (∃ p q : O₁₅, 3 ∣ p.re - p.im ∧ 3 ∣ q.re - q.im ∧ pfPair x (curveClassQ p q) = 3) := by
  rw [eq_nsClassQ_of_isNSQ hx] at h1 hpos ⊢
  rw [pf_nsClassQ] at h1
  rw [pfPair_eq_deg, deg_zero_one] at hpos
  simp only [pfPair_eq_deg]
  exact degree_one_fifteen hpos h1

/-! ## The second product polarisation -/

/-- `φ' = −1 + 2ω = √−15`, of norm `15`. -/
def φ' : O₁₅ := ⟨-1, 2⟩

/-- **The polarisation `[[4, φ̄'], [φ', 4]]`**: no curve from `E` meets it once, but the curve
`(−2, −ω)` from `E_𝔞` does (`deg = 2 = N(𝔞)`). It is the product polarisation of
`E_𝔞 × E_𝔞 ≅ E × E` `[hand]`, so the curves from `E_𝔞` in `degree_one_fifteen` are needed. -/
theorem second_product_fifteen :
    4 * 4 - QuadraticAlgebra.norm φ' = 1 ∧ (∀ p q : O₁₅, deg 4 4 φ' p q ≠ 1) ∧
      deg 4 4 φ' ⟨-2, 0⟩ ⟨0, -1⟩ = 2 := by
  refine ⟨by simp [φ', QuadraticAlgebra.norm_def], fun p q h => ?_, by
    simp [deg, φ', QuadraticAlgebra.norm_def, QuadraticAlgebra.trace_def]⟩
  have key := four_mul_deg 4 4 φ' p q (by simp [φ', QuadraticAlgebra.norm_def])
  rw [h] at key
  simp only [cX, cY, φ'] at key
  set A := 2 * (4 * q.re - -1 * p.re + 4 * 2 * p.im) + (4 * q.im - 2 * p.re - (-1 + 2) * p.im)
    with hA
  set B := 4 * q.im - 2 * p.re - (-1 + 2) * p.im with hB
  set C := 2 * p.re + p.im with hC
  have hB1 : B ^ 2 ≤ 1 := by nlinarith [sq_nonneg A, sq_nonneg C, sq_nonneg p.im]
  have hD1 : p.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg A, sq_nonneg C, sq_nonneg B]
  have hBb : -1 ≤ B ∧ B ≤ 1 := by constructor <;> nlinarith
  have hDb : -1 ≤ p.im ∧ p.im ≤ 1 := by constructor <;> nlinarith
  have hAb : -4 ≤ A ∧ A ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg C, sq_nonneg B, sq_nonneg p.im]
  have hCb : -4 ≤ C ∧ C ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg p.im]
  obtain ⟨hB0, hB1'⟩ := hBb
  obtain ⟨hD0, hD1'⟩ := hDb
  obtain ⟨hA0, hA1⟩ := hAb
  obtain ⟨hC0, hC1⟩ := hCb
  generalize hb : B = b at *
  generalize ha : A = a at *
  generalize hc : C = c at *
  generalize hd : p.im = e at *
  interval_cases b <;> interval_cases e <;> interval_cases a <;> interval_cases c <;> omega

end TauTrack.S73.HayashidaNishiFifteen
