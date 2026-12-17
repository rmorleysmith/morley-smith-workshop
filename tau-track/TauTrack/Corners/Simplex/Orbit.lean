/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Simplex.GrossLine
import TauTrack.TernarySplit.BrandtEigenline
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Real.Irrational

/-!
# Brandt eigenvectors over a Hecke field, and the hyperplanes of a Galois orbit

A Galois orbit of newforms of prime level `p` has a Hecke field `K = ℚ[y]/(P)`, `P` monic of degree
`d`, and its Brandt eigenvector has coordinates in `K`. Writing it in the basis `1, y, …, y^{d−1}`,

  `ψ(y) = Σ_k y^k v_k`,  `v_k ∈ ℤ^h`  (`psiAt v α` at a root `α` of `P`),

the newforms of the orbit are indexed by the roots `α` of `P` (the embeddings `K → ℝ`; Hecke fields
of weight-2 newforms are totally real), and the eigenvector of the newform at `α` is `ψ(α)`.

* `psiAt_dotProduct`: for a rational vector `e`, `⟨ψ(α), e⟩ = Σ_k α^k ⟨v_k, e⟩`.
* `forall_psiAt_dotProduct_eq_zero_iff`: **`⟨ψ(α), e⟩ = 0` at every root `α` (every newform of the
  orbit) iff `⟨v_k, e⟩ = 0` for every `k`** (the Vandermonde determinant of `d` distinct roots).
* `sum_sq_psiAt_dotProduct_eq_zero_iff`: the same for the trace form `Σ_α ⟨ψ(α), e⟩²`.
* `psiAt_dotProduct_eq_zero_iff_of_irrational`: for `d = 2` one irrational root suffices (Galois
  conjugation).
* `degZero_le_span_of_cert`: a finite certificate that integer vectors span the degree-zero space;
  `mem_span_psiAt`: each `v_k` is a combination of the `ψ(α)` (Vandermonde again).
* `bQ_mulVec_eq_of_rows`: integer row identities give the Brandt eigen-equation `B(ℓ) φ = a φ`,
  `φ_j = w_j ψ_j`, over `ℝ`.
* `orbitForm`: the normalised theta series `φ_{a₀}⁻¹ Σ_j (φ_j / 2w_j) θ_{L_{a₀ j}}` of `ψ(α)`, a cusp
  form on `Γ₀(N)`; `coeff_orbitForm`: its coefficients are `(B(m) φ)_{a₀}/φ_{a₀}`.
* `GrossFormulaReal`: Gross's formula for a newform with real coefficients, in the corpus's shape
  (`GrossPrime.Formula`); `mul_eq_zero_iff_of_grossFormulaReal`: with it, `L(g, 1) L(g ⊗ χ_D, 1) = 0`
  iff `⟨ψ, e(D)⟩ = 0`.

Classical links (recalled): M. Eichler (1955) for Brandt eigenvectors and theta series; B. Gross,
*Heights and the special values of L-series* (1987), Prop. 11.2 and Cor. 11.6, for every newform of
prime level; G. Shimura (1977) for the Galois equivariance of the central values. No novelty is
claimed.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Simplex

open TauTrack.Corners.Trace TauTrack.GrossPrime TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.TernarySplit.ThetaBrandt
open TauTrack.S75.TwistFricke (chiD)
open Matrix

/-! ### The eigenvector at a root -/

section Comb

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- **The eigenvector at a root**: `ψ(α)_j = Σ_k v_{k j} α^k`. -/
def psiAt {R : Type*} [CommRing R] (v : Fin d → ι → ℤ) (α : R) : ι → R :=
  fun j ↦ ∑ k, (v k j : R) * α ^ (k : ℕ)

/-- Expand the dot product, `psiAt`, and sums over `Fin n` of explicit vectors and matrices
(`![…]`, `!![…]`) into polynomial expressions; used before `ring` and `linear_combination`. -/
syntax "orbit_expand" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| orbit_expand $[$loc]?) =>
    `(tactic| simp only [_root_.dotProduct, TauTrack.Corners.Simplex.psiAt, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] $[$loc]?)

/-- The rational amplitudes `⟨v_k, e⟩`. -/
def ampVec (v : Fin d → ι → ℤ) (e : ι → ℚ) : Fin d → ℚ :=
  fun k ↦ (fun j ↦ (v k j : ℚ)) ⬝ᵥ e

/-- `⟨ψ(α), e⟩ = Σ_k α^k ⟨v_k, e⟩`. -/
theorem psiAt_dotProduct (v : Fin d → ι → ℤ) (α : ℝ) (e : ι → ℚ) :
    psiAt v α ⬝ᵥ (fun j ↦ (e j : ℝ)) = ∑ k, (ampVec v e k : ℝ) * α ^ (k : ℕ) := by
  simp only [psiAt, ampVec, dotProduct, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_intCast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `ψ(α)` has degree zero when every `v_k` does. -/
theorem sum_psiAt {R : Type*} [CommRing R] (v : Fin d → ι → ℤ) (hv : ∀ k, ∑ j, v k j = 0)
    (α : R) : ∑ j, psiAt v α j = 0 := by
  simp only [psiAt]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_mul]
  rw [← Int.cast_sum, hv k, Int.cast_zero, zero_mul]

/-- **A polynomial of degree `< d` vanishing at `d` distinct points is zero** (Vandermonde). -/
theorem eq_zero_of_forall_root {α : Fin d → ℝ} (hα : Function.Injective α) {c : Fin d → ℝ}
    (h : ∀ m, ∑ k, c k * α m ^ (k : ℕ) = 0) : c = 0 := by
  have hdet : (Matrix.vandermonde α).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hα
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  funext m
  simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
  rw [← h m]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Every newform of the orbit**: `⟨ψ(α), e⟩ = 0` at every root iff `⟨v_k, e⟩ = 0` for all `k`. -/
theorem forall_psiAt_dotProduct_eq_zero_iff (v : Fin d → ι → ℤ) {α : Fin d → ℝ}
    (hα : Function.Injective α) (e : ι → ℚ) :
    (∀ m, psiAt v (α m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) ↔ ∀ k, (fun j ↦ (v k j : ℚ)) ⬝ᵥ e = 0 := by
  constructor
  · intro h k
    have hc := eq_zero_of_forall_root hα (c := fun k ↦ (ampVec v e k : ℝ))
      (fun m ↦ by rw [← psiAt_dotProduct]; exact h m)
    have := congrFun hc k
    simp only [Pi.zero_apply, Rat.cast_eq_zero] at this
    exact this
  · intro h m
    rw [psiAt_dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show ampVec v e k = 0 from h k, Rat.cast_zero, zero_mul]

/-- **The trace form**: `Σ_α ⟨ψ(α), e⟩² = 0` iff `⟨v_k, e⟩ = 0` for all `k`. -/
theorem sum_sq_psiAt_dotProduct_eq_zero_iff (v : Fin d → ι → ℤ) {α : Fin d → ℝ}
    (hα : Function.Injective α) (e : ι → ℚ) :
    ∑ m, (psiAt v (α m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔
      ∀ k, (fun j ↦ (v k j : ℚ)) ⬝ᵥ e = 0 := by
  rw [← forall_psiAt_dotProduct_eq_zero_iff v hα e,
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff]

/-- **One conjugate suffices when `d = 2`**: at an irrational root, `⟨ψ(α), e⟩ = 0` iff
`⟨v_0, e⟩ = ⟨v_1, e⟩ = 0`. -/
theorem psiAt_dotProduct_eq_zero_iff_of_irrational (v : Fin 2 → ι → ℤ) {α : ℝ} (hα : Irrational α)
    (e : ι → ℚ) :
    psiAt v α ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 ↔ ∀ k, (fun j ↦ (v k j : ℚ)) ⬝ᵥ e = 0 := by
  rw [psiAt_dotProduct, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]
  constructor
  · intro h
    have h1 : ampVec v e 1 = 0 := by
      by_contra h1
      apply hα
      refine ⟨-ampVec v e 0 / ampVec v e 1, ?_⟩
      have h1' : (ampVec v e 1 : ℝ) ≠ 0 := by exact_mod_cast h1
      push_cast
      field_simp
      linarith
    have h0 : ampVec v e 0 = 0 := by
      rw [h1, Rat.cast_zero, zero_mul, add_zero] at h
      exact_mod_cast h
    intro k
    fin_cases k
    · exact h0
    · exact h1
  · intro h
    rw [show ampVec v e 0 = 0 from h 0, show ampVec v e 1 = 0 from h 1]
    simp

/-- `⟨v_k, e⟩` over `ℚ` is the integer `Σ_j v_{kj} e_j`. -/
theorem natCast_dotProduct_eq_zero_iff (u : ι → ℤ) (e : ι → ℕ) :
    (fun j ↦ (u j : ℚ)) ⬝ᵥ (fun j ↦ (e j : ℚ)) = 0 ↔ ∑ j, u j * (e j : ℤ) = 0 := by
  simp only [dotProduct]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- **Every newform of the orbit, on natural-number data**: `⟨ψ(α), e⟩ = 0` at every root iff
`Σ_j v_{kj} e_j = 0` in `ℤ` for every `k`. -/
theorem forall_psiAt_natCast_eq_zero_iff (v : Fin d → ι → ℤ) {α : Fin d → ℝ}
    (hα : Function.Injective α) (e : ι → ℕ) :
    (∀ m, psiAt v (α m) ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0) ↔ ∀ k, ∑ j, v k j * (e j : ℤ) = 0 := by
  have h := forall_psiAt_dotProduct_eq_zero_iff v hα (fun j ↦ (e j : ℚ))
  simp only [Rat.cast_natCast] at h
  rw [h]
  exact forall_congr' fun k ↦ natCast_dotProduct_eq_zero_iff (v k) e

/-- **The trace form, on natural-number data.** -/
theorem sum_sq_psiAt_natCast_eq_zero_iff (v : Fin d → ι → ℤ) {α : Fin d → ℝ}
    (hα : Function.Injective α) (e : ι → ℕ) :
    ∑ m, (psiAt v (α m) ⬝ᵥ (fun j ↦ (e j : ℝ))) ^ 2 = 0 ↔ ∀ k, ∑ j, v k j * (e j : ℤ) = 0 := by
  have h := sum_sq_psiAt_dotProduct_eq_zero_iff v hα (fun j ↦ (e j : ℚ))
  simp only [Rat.cast_natCast] at h
  rw [h]
  exact forall_congr' fun k ↦ natCast_dotProduct_eq_zero_iff (v k) e

/-- **One conjugate suffices when `d = 2`, on natural-number data.** -/
theorem psiAt_natCast_eq_zero_iff_of_irrational (v : Fin 2 → ι → ℤ) {α : ℝ} (hα : Irrational α)
    (e : ι → ℕ) :
    psiAt v α ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 ↔ ∀ k, ∑ j, v k j * (e j : ℤ) = 0 := by
  have h := psiAt_dotProduct_eq_zero_iff_of_irrational v hα (fun j ↦ (e j : ℚ))
  simp only [Rat.cast_natCast] at h
  rw [h]
  exact forall_congr' fun k ↦ natCast_dotProduct_eq_zero_iff (v k) e

omit [Fintype ι] in
/-- `ψ(α)` is nonzero when one coordinate is. -/
theorem psiAt_ne_zero {R : Type*} [CommRing R] (v : Fin d → ι → ℤ) (α : R) {a₀ : ι}
    (h : psiAt v α a₀ ≠ 0) : psiAt v α ≠ 0 := fun h' ↦ h (congrFun h' a₀)

omit [Fintype ι] in
/-- **Integer coordinate identities give the eigen-rows at a root.** If `a · x^k = Σ_t M_{tk} x^t`
(the matrix of multiplication by `a` in the basis `1, x, …, x^{d−1}`) and
`Σ_j R_ij (v_t)_j = 2 w_i Σ_k M_{tk} (v_k)_i` in `ℤ`, then `Σ_j R_ij ψ(x)_j = 2 w_i a ψ(x)_i`. -/
theorem rows_of_coords {n : ℕ} (R : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℕ)
    (v : Fin d → Fin n → ℤ) (M : Matrix (Fin d) (Fin d) ℤ) (x a : ℝ)
    (hM : ∀ k : Fin d, a * x ^ (k : ℕ) = ∑ t, (M t k : ℝ) * x ^ (t : ℕ))
    (hcoord : ∀ i t, ∑ j, R i j * v t j = 2 * (w i : ℤ) * ∑ k, M t k * v k i) (i : Fin n) :
    ∑ j, (R i j : ℝ) * psiAt v x j = 2 * w i * a * psiAt v x i := by
  have hc : ∀ t, ∑ j, (R i j : ℝ) * (v t j : ℝ) =
      2 * (w i : ℝ) * ∑ k, (M t k : ℝ) * (v k i : ℝ) := by
    intro t
    exact_mod_cast hcoord i t
  calc ∑ j, (R i j : ℝ) * psiAt v x j
      = ∑ t, (∑ j, (R i j : ℝ) * (v t j : ℝ)) * x ^ (t : ℕ) := by
        simp only [psiAt, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ t, (2 * (w i : ℝ) * ∑ k, (M t k : ℝ) * (v k i : ℝ)) * x ^ (t : ℕ) := by
        simp only [hc]
    _ = 2 * w i * ∑ k, (v k i : ℝ) * ∑ t, (M t k : ℝ) * x ^ (t : ℕ) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    _ = 2 * w i * a * psiAt v x i := by
        simp only [← hM, psiAt, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **An odd vector pairs to zero with an even one**: if `σ` is an involution, `u ∘ σ = −u` and
`e ∘ σ = e`, then `Σ_j u_j e_j = 0`. -/
theorem sum_mul_eq_zero_of_odd {σ : ι → ι} (hσ : Function.Involutive σ) (u : ι → ℤ)
    (hu : ∀ j, u (σ j) = -u j) (e : ι → ℕ) (he : e ∘ σ = e) : ∑ j, u j * (e j : ℤ) = 0 := by
  have he' : ∀ j, e (σ j) = e j := fun j ↦ congrFun he j
  have h : ∑ j, u (σ j) * (e (σ j) : ℤ) = ∑ j, u j * (e j : ℤ) :=
    Fintype.sum_bijective σ hσ.bijective _ _ (fun _ ↦ rfl)
  simp only [hu, he', neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-- **An odd orbit vanishes on even data**: if every `v_k` is odd under the involution `σ` and
`e ∘ σ = e`, then `⟨ψ(α), e⟩ = 0` at every root. -/
theorem psiAt_natCast_eq_zero_of_odd (v : Fin d → ι → ℤ) {σ : ι → ι} (hσ : Function.Involutive σ)
    (hv : ∀ k j, v k (σ j) = -v k j) (e : ι → ℕ) (he : e ∘ σ = e) (α : ℝ) :
    psiAt v α ⬝ᵥ (fun j ↦ (e j : ℝ)) = 0 := by
  have h := psiAt_dotProduct v α (fun j ↦ (e j : ℚ))
  simp only [Rat.cast_natCast] at h
  rw [h]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : ampVec v (fun j ↦ (e j : ℚ)) k = 0 :=
    (natCast_dotProduct_eq_zero_iff (v k) e).mpr (sum_mul_eq_zero_of_odd hσ (v k) (hv k) e he)
  rw [hk, Rat.cast_zero, zero_mul]

end Comb

/-! ### Real roots -/

section Roots

/-- **The two real roots `(c ± √Δ)/2`** of `y² − c y + (c² − Δ)/4`. -/
noncomputable def quadRoots (c : ℤ) (Δ : ℕ) : Fin 2 → ℝ :=
  ![((c : ℝ) + √(Δ : ℝ)) / 2, ((c : ℝ) - √(Δ : ℝ)) / 2]

theorem quadRoots_eq (c : ℤ) (Δ : ℕ) (m : Fin 2) :
    quadRoots c Δ m ^ 2 - c * quadRoots c Δ m + ((c : ℝ) ^ 2 - Δ) / 4 = 0 := by
  have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) Δ)
  fin_cases m <;> simp only [quadRoots, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linear_combination (1 / 4 : ℝ) * h

/-- The roots in integer form: if `c² − Δ = 4e`, then `x² − c x + e = 0`. -/
theorem quadRoots_eq_int (c : ℤ) (Δ : ℕ) (e : ℤ) (h : c ^ 2 - Δ = 4 * e) (m : Fin 2) :
    quadRoots c Δ m ^ 2 - c * quadRoots c Δ m + e = 0 := by
  have h' : ((c : ℝ) ^ 2 - Δ) / 4 = e := by
    have : ((c : ℝ) ^ 2 - Δ) = 4 * e := by exact_mod_cast h
    rw [this]
    ring
  rw [← h']
  exact quadRoots_eq c Δ m

/-- A natural number strictly between consecutive squares is not a square. -/
theorem not_isSquare_of_lt {n : ℕ} (k : ℕ) (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) :
    ¬IsSquare n := by
  rintro ⟨r, rfl⟩
  have a := Nat.mul_self_lt_mul_self_iff.mp h1
  have b := Nat.mul_self_lt_mul_self_iff.mp h2
  omega

theorem quadRoots_injective (c : ℤ) {Δ : ℕ} (hΔ : 0 < Δ) : Function.Injective (quadRoots c Δ) := by
  have hs : 0 < √(Δ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hΔ)
  intro m m' h
  fin_cases m <;> fin_cases m' <;> simp only [quadRoots, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢ <;> linarith

/-- **The roots are irrational** when `Δ` is not a square. -/
theorem irrational_quadRoots (c : ℤ) {Δ : ℕ} (hΔ : ¬IsSquare Δ) (m : Fin 2) :
    Irrational (quadRoots c Δ m) := by
  have hs : Irrational √(Δ : ℝ) := irrational_sqrt_natCast_iff.mpr hΔ
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  fin_cases m
  · have := (hs.intCast_add c).div_natCast (m := 2) two_ne_zero
    simpa [quadRoots, h2] using this
  · have := (hs.neg.intCast_add c).div_natCast (m := 2) two_ne_zero
    simpa [quadRoots, h2, sub_eq_add_neg] using this

/-- A sign change of a continuous function on `[a, b]` gives a root in `(a, b)`. -/
theorem exists_root_of_sign_change {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases lt_or_gt_of_ne (show f a ≠ 0 by rintro h0; simp [h0] at h) with ha | ha
  · have hb : 0 < f b := by nlinarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hab hf.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx, hfx⟩
  · have hb : f b < 0 := by nlinarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hab hf.continuousOn ⟨hb, ha⟩
    exact ⟨x, hx, hfx⟩

/-- **The root isolated in `(a, b)`** by a sign change. -/
noncomputable def isolatedRoot {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : f a * f b < 0) : ℝ :=
  Classical.choose (exists_root_of_sign_change hf hab h)

theorem isolatedRoot_mem {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : f a * f b < 0) : isolatedRoot hf hab h ∈ Set.Ioo a b :=
  (Classical.choose_spec (exists_root_of_sign_change hf hab h)).1

theorem isolatedRoot_eq {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : f a * f b < 0) : f (isolatedRoot hf hab h) = 0 :=
  (Classical.choose_spec (exists_root_of_sign_change hf hab h)).2

/-- Roots in increasing disjoint intervals are distinct. -/
theorem injective_of_isolating {d : ℕ} (r a b : Fin (d + 1) → ℝ) (hr : ∀ m, r m ∈ Set.Ioo (a m) (b m))
    (hab : ∀ m : Fin d, b m.castSucc ≤ a m.succ) : Function.Injective r := by
  refine StrictMono.injective (Fin.strictMono_iff_lt_succ.mpr fun m ↦ ?_)
  exact lt_trans (hr m.castSucc).2 (lt_of_le_of_lt (hab m) (hr m.succ).1)

end Roots

/-! ### Spanning -/

section Span

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {K : Type*} [Field K] [CharZero K]

/-- **A spanning certificate**: if `Σ_k X_{ik} ψ_k = den · (δ_i − δ_{i₀})` for every `i` (integer
identities), the `ψ_k` span the degree-zero space over any field of characteristic zero. -/
theorem degZero_le_span_of_cert (ψs : κ → ι → ℤ) (i₀ : ι) (X : ι → κ → ℤ) (den : ℤ)
    (hden : den ≠ 0)
    (hX : ∀ i j, ∑ k, X i k * ψs k j = den * ((if j = i then 1 else 0) - if j = i₀ then 1 else 0)) :
    (degZero : Submodule K (ι → K)) ≤ Submodule.span K (Set.range fun k j ↦ (ψs k j : K)) := by
  intro ψ hψ
  rw [mem_degZero] at hψ
  set S := Submodule.span K (Set.range fun k j ↦ (ψs k j : K))
  have hden' : (den : K) ≠ 0 := by exact_mod_cast hden
  have hbasic : ∀ i, (Pi.single i (1 : K) - Pi.single i₀ 1 : ι → K) ∈ S := by
    intro i
    have e : (Pi.single i (1 : K) - Pi.single i₀ 1 : ι → K) =
        (den : K)⁻¹ • ∑ k, (X i k : K) • fun j ↦ (ψs k j : K) := by
      funext j
      have hj := hX i j
      have hj' : ∑ k, (X i k : K) * (ψs k j : K) =
          (den : K) * ((if j = i then 1 else 0) - if j = i₀ then 1 else 0) := by
        exact_mod_cast hj
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [hj']
      by_cases h1 : j = i <;> by_cases h2 : j = i₀ <;> simp [h1, h2, Pi.single_apply, hden']
    rw [e]
    refine S.smul_mem _ (S.sum_mem fun k _ ↦ S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
  have e : ψ = ∑ i, ψ i • (Pi.single i (1 : K) - Pi.single i₀ 1 : ι → K) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases h : j = i₀
    · subst h
      simp [hψ]
    · simp [h]
  rw [e]
  exact S.sum_mem fun i _ ↦ S.smul_mem _ (hbasic i)

/-- The spanning certificate for any family `F` whose span contains the integer vectors. -/
theorem degZero_le_span_of_cert_of_mem {μ : Type*} (F : μ → ι → K) (ψs : κ → ι → ℤ) (i₀ : ι)
    (X : ι → κ → ℤ) (den : ℤ) (hden : den ≠ 0)
    (hX : ∀ i j, ∑ k, X i k * ψs k j = den * ((if j = i then 1 else 0) - if j = i₀ then 1 else 0))
    (hmem : ∀ k, (fun j ↦ (ψs k j : K)) ∈ Submodule.span K (Set.range F)) :
    (degZero : Submodule K (ι → K)) ≤ Submodule.span K (Set.range F) :=
  (degZero_le_span_of_cert ψs i₀ X den hden hX).trans
    (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hmem k))

omit [DecidableEq ι] [CharZero K] in
/-- A subspace containing the degree-zero space and one vector of nonzero degree is everything. -/
theorem eq_top_of_degZero_le {S : Submodule K (ι → K)} (hS : (degZero : Submodule K (ι → K)) ≤ S)
    {u : ι → K} (hu : u ∈ S) (hdeg : ∑ i, u i ≠ 0) : S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x - ((∑ i, x i) / ∑ i, u i) • u ∈ (degZero : Submodule K (ι → K)) := by
    rw [mem_degZero]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    ring
  have := S.add_mem (hS hx) (S.smul_mem ((∑ i, x i) / ∑ i, u i) hu)
  rwa [sub_add_cancel] at this

end Span

section SpanRoots

variable {ι : Type*} {d : ℕ}

/-- **Each `v_k` is a real combination of the conjugate eigenvectors `ψ(α_m)`.** -/
theorem mem_span_psiAt [Fintype ι] (v : Fin d → ι → ℤ) {α : Fin d → ℝ} (hα : Function.Injective α) (k : Fin d) :
    (fun j ↦ (v k j : ℝ)) ∈ Submodule.span ℝ (Set.range fun m ↦ psiAt v (α m)) := by
  set V := Matrix.vandermonde α
  have hdet : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hα).isUnit
  have e : (fun j ↦ (v k j : ℝ)) = ∑ m, (V⁻¹ k m) • psiAt v (α m) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, psiAt, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet
    have : ∀ k' : Fin d, ∑ m, V⁻¹ k m * ((v k' j : ℝ) * α m ^ (k' : ℕ)) =
        (V⁻¹ * V) k k' * (v k' j : ℝ) := by
      intro k'
      simp only [Matrix.mul_apply, Finset.sum_mul, V, Matrix.vandermonde_apply]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp only [this, hinv, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [e]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

end SpanRoots

/-! ### Brandt matrices over `ℝ` -/

section Brandt

variable {N n : ℕ} (D : ThetaBrandtData N (Fin n))

/-- **Integer row identities give the Brandt eigen-equation over `ℝ`**: if
`Σ_j r_ij(2ℓ) ψ_j = 2 w_i a ψ_i` for every row, then `B(ℓ) φ = a φ` with `φ_j = w_j ψ_j`. -/
theorem bQ_mulVec_eq_of_rows (ℓ : ℕ) (R : Matrix (Fin n) (Fin n) ℤ)
    (hR : ∀ i j, (r2 (D.L i j) ℓ : ℤ) = R i j) (ψ : Fin n → ℝ) (a : ℝ)
    (hrow : ∀ i, ∑ j, (R i j : ℝ) * ψ j = 2 * D.w i * a * ψ i) (i : Fin n) :
    ∑ j, ((D.bQ ℓ i j : ℚ) : ℝ) * (D.w j * ψ j) = a * (D.w i * ψ i) := by
  have e : ∀ j, ((D.bQ ℓ i j : ℚ) : ℝ) * (D.w j * ψ j) = (R i j : ℝ) * ψ j / 2 := by
    intro j
    have hw : (D.w j : ℝ) ≠ 0 := by exact_mod_cast (D.w_pos j).ne'
    have hr : ((r2 (D.L i j) ℓ : ℕ) : ℝ) = (R i j : ℝ) := by exact_mod_cast hR i j
    simp only [ThetaBrandtData.bQ]
    push_cast
    rw [hr]
    field_simp
  simp only [e, ← Finset.sum_div, hrow i]
  ring

/-- **`B(1)` is the identity** when `r_ij(2) = 2 w_j δ_ij` (the units of `O_i`). -/
theorem bQ_one_of_rows (hR : ∀ i j, (r2 (D.L i j) 1 : ℤ) = if i = j then 2 * (D.w j : ℤ) else 0) :
    D.bQ 1 = 1 := by
  ext i j
  have hw : (D.w j : ℚ) ≠ 0 := by exact_mod_cast (D.w_pos j).ne'
  have hr : ((r2 (D.L i j) 1 : ℕ) : ℚ) = if i = j then 2 * (D.w j : ℚ) else 0 := by
    have := hR i j
    split_ifs at this ⊢ with h
    · exact_mod_cast this
    · exact_mod_cast this
  simp only [ThetaBrandtData.bQ, hr, Matrix.one_apply]
  split_ifs <;> simp [hw]

end Brandt

/-! ### The theta series of an orbit eigenvector -/

section Form

variable {N n : ℕ} [NeZero N] (D : ThetaBrandtData N (Fin n)) (hN : N.Prime) {d : ℕ}
  (v : Fin d → Fin n → ℤ) (hv : ∀ k, ∑ j, v k j = 0) (a₀ : Fin n)

omit [NeZero N] in
/-- The coefficients of a finite sum of cusp forms on `Γ₀(N)`. -/
theorem qExpansion_coeff_sum {κ : Type*} (s : Finset κ)
    (f : κ → CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (m : ℕ) :
    (qExpansion 1 ⇑(∑ k ∈ s, f k)).coeff m = ∑ k ∈ s, (qExpansion 1 ⇑(f k)).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      show ⇑(0 : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) = 0 from rfl, qExpansion_zero, map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
      show ⇑(f a + ∑ k ∈ s, f k) = ⇑(f a) + ⇑(∑ k ∈ s, f k) from rfl,
      ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma0_map N), map_add]

omit [NeZero N] in
/-- The coefficients of a scalar multiple of a cusp form on `Γ₀(N)`. -/
theorem qExpansion_coeff_smul (c : ℂ) (F : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (m : ℕ) :
    (qExpansion 1 ⇑(c • F)).coeff m = c * (qExpansion 1 ⇑F).coeff m := by
  rw [show ⇑(c • F) = c • ⇑F from rfl,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma0_map N), PowerSeries.coeff_smul,
    smul_eq_mul]

/-- **The normalised theta series of `ψ(α)`**: `φ_{a₀}⁻¹ Σ_k α^k · ½ Σ_j (v_k)_j θ_{L_{a₀ j}}`. -/
noncomputable def orbitForm (α : ℝ) : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  (((D.w a₀ : ℝ) * psiAt v α a₀ : ℝ) : ℂ)⁻¹ •
    ∑ k : Fin d, ((α ^ (k : ℕ) : ℝ) : ℂ) • D.rowForm hN (v k) (hv k) a₀

/-- **The coefficients of the orbit form are `(B(m) φ)_{a₀}/φ_{a₀}`**, `φ_j = w_j ψ(α)_j`. -/
theorem coeff_orbitForm (α : ℝ) (m : ℕ) :
    (qExpansion 1 (orbitForm D hN v hv a₀ α)).coeff m =
      (((∑ j, ((D.bQ m a₀ j : ℚ) : ℝ) * (D.w j * psiAt v α j)) /
        ((D.w a₀ : ℝ) * psiAt v α a₀) : ℝ) : ℂ) := by
  rw [orbitForm, qExpansion_coeff_smul, qExpansion_coeff_sum]
  simp only [qExpansion_coeff_smul, D.coeff_rowForm]
  simp only [Matrix.mulVec, dotProduct, ThetaBrandtData.phiOf, psiAt]
  push_cast
  rw [div_eq_inv_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- If `B(1)` is the identity, the orbit form is normalised: its first coefficient is `1`. -/
theorem coeff_one_orbitForm (hB1 : D.bQ 1 = 1) (α : ℝ)
    (h0 : psiAt v α a₀ ≠ 0) : (qExpansion 1 (orbitForm D hN v hv a₀ α)).coeff 1 = 1 := by
  rw [coeff_orbitForm]
  have hw : (D.w a₀ : ℝ) ≠ 0 := by exact_mod_cast (D.w_pos a₀).ne'
  have hs : ∑ j, ((D.bQ 1 a₀ j : ℚ) : ℝ) * (D.w j * psiAt v α j) = D.w a₀ * psiAt v α a₀ := by
    rw [hB1]
    simp only [Matrix.one_apply]
    rw [Finset.sum_eq_single a₀ (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    simp
  rw [hs, div_self (mul_ne_zero hw h0)]
  simp

/-- The orbit form is nonzero when `B(1)` is the identity and `ψ(α)_{a₀} ≠ 0`. -/
theorem orbitForm_ne_zero (hB1 : D.bQ 1 = 1) (α : ℝ)
    (h0 : psiAt v α a₀ ≠ 0) : orbitForm D hN v hv a₀ α ≠ 0 := by
  intro h
  have h1 := coeff_one_orbitForm D hN v hv a₀ hB1 α h0
  rw [h, show ⇑(0 : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) = 0 from rfl, qExpansion_zero,
    map_zero] at h1
  exact zero_ne_one h1

/-- **At a Brandt eigen-equation the coefficient is the eigenvalue**: if
`B(ℓ) φ = a φ` then the `ℓ`-th coefficient of the orbit form is `a`. -/
theorem coeff_orbitForm_of_eigen (ℓ : ℕ) (α a : ℝ) (h0 : psiAt v α a₀ ≠ 0)
    (heig : ∑ j, ((D.bQ ℓ a₀ j : ℚ) : ℝ) * (D.w j * psiAt v α j) =
      a * (D.w a₀ * psiAt v α a₀)) :
    (qExpansion 1 (orbitForm D hN v hv a₀ α)).coeff ℓ = (a : ℂ) := by
  rw [coeff_orbitForm, heig]
  have hw : (D.w a₀ : ℝ) ≠ 0 := by exact_mod_cast (D.w_pos a₀).ne'
  rw [mul_div_assoc, div_self (mul_ne_zero hw h0), mul_one]

end Form

/-! ### Gross's formula with real coefficients -/

section Gross

variable {N : ℕ} [NeZero N]

/-- **Gross's formula for a newform with real coefficients**, in the corpus's uniform shape
(`GrossPrime.Formula`, `GrossPrime.Agree`): for the newform `g` with Brandt eigenvector `ψ`
(real, `φ_j = w_j ψ_j`), `√|D| L(g, 1) L(g ⊗ χ_D, 1) = 2π² ⟨g, g⟩ ⟨ψ, e(D)⟩² / Σ_i w_i ψ_i²`.
B. Gross, *Heights and the special values of L-series* (1987), Prop. 11.2 and Cor. 11.6, for every
newform of prime level `N` and every negative fundamental `D` with `χ_D(N) = −1`; the corpus proves
this shape for the rational newforms (`GrossPrime.gross_formula`). -/
def GrossFormulaReal (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) {ι : Type*} [Fintype ι] (w : ι → ℕ) (ψ : ι → ℝ)
    (e : ι → ℕ) : Prop :=
  (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos g 1 *
      ModularForm.L two_pos (twistChiD N hD_fund g) 1 =
    2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF g (CuspForm.toModularFormₗ g) *
      ((((∑ i, ψ i * e i) ^ 2 / ∑ i, (w i : ℝ) * ψ i ^ 2 : ℝ)) : ℂ)

/-- **Central vanishing is the hyperplane, for real coefficients**: from Gross's formula,
`L(g, 1) L(g ⊗ χ_D, 1) = 0` iff `⟨ψ, e(D)⟩ = 0`. -/
theorem mul_eq_zero_iff_of_grossFormulaReal {g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}
    (hg : g ≠ 0) {D : ℤ} [NeZero D.natAbs] (hD : D ≠ 0) {hD_fund : Int.IsFundamentalDiscr D}
    {ι : Type*} [Fintype ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i) {ψ : ι → ℝ} (hψ : ψ ≠ 0) {e : ι → ℕ}
    (h : GrossFormulaReal g hD_fund w ψ e) :
    ModularForm.L two_pos g 1 * ModularForm.L two_pos (twistChiD N hD_fund g) 1 = 0 ↔
      ψ ⬝ᵥ (fun i ↦ (e i : ℝ)) = 0 := by
  have hs : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact Real.sqrt_ne_zero'.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD)
  have hP : peterssonInnerCosetsMF g (CuspForm.toModularFormₗ g) ≠ 0 :=
    (TauTrack.GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos hg).1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hC : 2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF g (CuspForm.toModularFormₗ g) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hpi)) hP
  have hq : ∑ i, (w i : ℝ) * ψ i ^ 2 ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hψ
    have hpos : 0 < ∑ i, (w i : ℝ) * ψ i ^ 2 := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i ↦ (w i : ℝ) * ψ i ^ 2)
        (fun i _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) (Finset.mem_univ i₀))
      exact mul_pos (by exact_mod_cast hw i₀)
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi₀)))
    exact hpos.ne'
  rw [GrossFormulaReal] at h
  have hab : ModularForm.L two_pos g 1 * ModularForm.L two_pos (twistChiD N hD_fund g) 1 = 0 ↔
      (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos g 1 *
        ModularForm.L two_pos (twistChiD N hD_fund g) 1 = 0 := by
    rw [mul_assoc]
    exact ⟨fun h0 ↦ by rw [h0, mul_zero], fun h0 ↦ (mul_eq_zero.mp h0).resolve_left hs⟩
  rw [hab, h, mul_eq_zero, or_iff_right hC, Complex.ofReal_eq_zero, div_eq_zero_iff,
    or_iff_left hq, pow_eq_zero_iff two_ne_zero, dotProduct]

end Gross

end TauTrack.Corners.Simplex
