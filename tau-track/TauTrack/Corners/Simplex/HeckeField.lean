/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Simplex.Orbit
import TauTrack.Corners.Simplex.HeckeCoeff

/-!
# Brandt eigenlines and Hecke eigenforms over a Hecke field, from integer certificates

A Galois orbit of newforms of prime level `N` has a Hecke field `K = ℚ(α)`, `α` a root of a monic
`P ∈ ℤ[y]` of degree `d + 1`, `α^{d+1} = Σ_t p_t α^t`. Elements of `ℤ[α]` are written in the basis
`1, α, …, α^d` (`evalK c α = Σ_t c_t α^t`), and their products are computed in coordinates
(`mulK`, with the structure constants `structK p` of the powers `α^k`, `powK`). Every identity in
`ℤ[α]` used below is thus a finite integer check (`decide`), valid at every root `α` of `P`.

For the Brandt eigenvector `ψ(α) = Σ_k α^k v_k` of the orbit (`Simplex.Orbit`), with `φ_j = w_j ψ_j`:

* `psiAt_mul_eq_of_lineCertK`, `eigenline_of_lineCertK`: **the eigenline**. A certificate
  `C(y) N(y) = dd (ψ_{a₀}(y) I − ψ(y) e_{a₀}ᵀ)` in coordinates, `N_{kj} = r_{kj}(2m₀) − 2 w_k a(y) δ_{kj}`,
  shows that every solution of `B(m₀) x = a(α) x` over `ℝ` is a multiple of `φ(α)`.
* `exists_bQ_mulVec_eq_smul`: **`φ(α)` is an eigenvector of every `B(m)`**: `B(m)` commutes with
  `B(m₀)` (`ThetaBrandtData.commute_bQ`, from the finite `CommCheck m₀`), so it preserves the eigenline.
* `coeff_orbitForm_eq_of_row`: the coefficient `m` of the orbit form is then read on any row `i₀`
  with `ψ_{i₀}(α) ≠ 0`: `Σ_j r_{i₀ j}(2m) ψ_j = 2 w_{i₀} ψ_{i₀} a_m`.
* `isWeightTwoHeckeSeq_orbitForm`: **the orbit form is a normalised Hecke eigenform**, given a table
  `A(m) ∈ ℤ[α]` of its coefficients up to `M` (row checks against one row of theta series) on which
  the Hecke relations at the primes below Sturm's bound `S` hold in coordinates (`HeckeK`);
  through `CoeffEigen.isWeightTwoHeckeSeq`.

Classical background (recalled): M. Eichler (1955), the theta series of a Brandt eigenvector is a
Hecke eigenform; J. Sturm (1987). The statements here assume neither: they are proved from the
finite checks. No novelty is claimed.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Simplex

open TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossZagier.RankinSelbergOne
open Matrix

/-! ### Coordinates in `ℤ[α]` -/

section Coords

variable {d : ℕ}

/-- **Evaluation of integer coordinates** in the basis `1, α, …, α^d`. -/
def evalK (c : Fin (d + 1) → ℤ) (α : ℝ) : ℝ := ∑ t, (c t : ℝ) * α ^ (t : ℕ)

theorem psiAt_eq_evalK {n : ℕ} (v : Fin (d + 1) → Fin n → ℤ) (α : ℝ) (j : Fin n) :
    psiAt v α j = evalK (fun t ↦ v t j) α := rfl

/-- Multiplication by `α` in coordinates, `α^{d+1} = Σ_t p_t α^t`. -/
def mulX (p c : Fin (d + 1) → ℤ) : Fin (d + 1) → ℤ :=
  fun t ↦ (Fin.cons (0 : ℤ) (fun s : Fin d ↦ c s.castSucc) : Fin (d + 1) → ℤ) t + c (Fin.last d) * p t

/-- The coordinates of `α^k`. -/
def powK (p : Fin (d + 1) → ℤ) : ℕ → Fin (d + 1) → ℤ
  | 0 => fun t ↦ if (t : ℕ) = 0 then 1 else 0
  | k + 1 => mulX p (powK p k)

/-- The structure constants: `α^a α^b = α^{a+b}`. -/
def structK (p : Fin (d + 1) → ℤ) (a b : Fin (d + 1)) : Fin (d + 1) → ℤ :=
  powK p ((a : ℕ) + b)

/-- **Multiplication in coordinates.** -/
def mulK (p c c' : Fin (d + 1) → ℤ) : Fin (d + 1) → ℤ :=
  fun t ↦ ∑ a, ∑ b, c a * c' b * structK p a b t

/-- `α` is a root: `α^{d+1} = Σ_t p_t α^t`. -/
def IsRootK (p : Fin (d + 1) → ℤ) (α : ℝ) : Prop :=
  α ^ (d + 1) = ∑ t, (p t : ℝ) * α ^ (t : ℕ)

variable {p : Fin (d + 1) → ℤ} {α : ℝ}

theorem evalK_add (c c' : Fin (d + 1) → ℤ) :
    evalK (fun t ↦ c t + c' t) α = evalK c α + evalK c' α := by
  simp only [evalK, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem evalK_sub (c c' : Fin (d + 1) → ℤ) :
    evalK (fun t ↦ c t - c' t) α = evalK c α - evalK c' α := by
  simp only [evalK, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem evalK_mul_left (z : ℤ) (c : Fin (d + 1) → ℤ) :
    evalK (fun t ↦ z * c t) α = z * evalK c α := by
  simp only [evalK, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem evalK_sum {κ : Type*} (s : Finset κ) (f : κ → Fin (d + 1) → ℤ) :
    evalK (fun t ↦ ∑ k ∈ s, f k t) α = ∑ k ∈ s, evalK (f k) α := by
  simp only [evalK, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem evalK_zero : evalK (fun _ : Fin (d + 1) ↦ (0 : ℤ)) α = 0 := by
  simp [evalK]

theorem evalK_ite (P : Prop) [Decidable P] (c : Fin (d + 1) → ℤ) :
    evalK (fun t ↦ if P then c t else 0) α = if P then evalK c α else 0 := by
  split_ifs
  · rfl
  · exact evalK_zero

/-- The coordinate vector of an integer. -/
def constK (z : ℤ) : Fin (d + 1) → ℤ := fun t ↦ if (t : ℕ) = 0 then z else 0

theorem evalK_constK (z : ℤ) : evalK (constK (d := d) z) α = z := by
  rw [evalK, Fin.sum_univ_succ]
  simp [constK]

theorem evalK_mulX (hα : IsRootK p α) (c : Fin (d + 1) → ℤ) :
    evalK (mulX p c) α = α * evalK c α := by
  have e1 : evalK (mulX p c) α =
      evalK (Fin.cons (0 : ℤ) (fun s : Fin d ↦ c s.castSucc) : Fin (d + 1) → ℤ) α +
        c (Fin.last d) * α ^ (d + 1) := by
    unfold mulX
    rw [evalK_add, evalK_mul_left, hα]
    rfl
  rw [e1, evalK, evalK, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.cons_zero, Fin.cons_succ, Int.cast_zero, zero_mul, zero_add, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun s _ ↦ by ring
  · ring

theorem evalK_powK (hα : IsRootK p α) (k : ℕ) : evalK (powK p k) α = α ^ k := by
  induction k with
  | zero =>
    have : powK p 0 = constK 1 := rfl
    rw [this, evalK_constK]
    simp
  | succ k ih => rw [powK, evalK_mulX hα, ih, pow_succ, mul_comm]

/-- **Products in coordinates evaluate to products.** -/
theorem evalK_mulK (hα : IsRootK p α) (c c' : Fin (d + 1) → ℤ) :
    evalK (mulK p c c') α = evalK c α * evalK c' α := by
  have h1 : evalK (mulK p c c') α =
      ∑ a, ∑ b, (c a : ℝ) * c' b * evalK (structK p a b) α := by
    unfold mulK
    rw [evalK_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [evalK_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have := evalK_mul_left (α := α) (c a * c' b) (structK p a b)
    simp only [Int.cast_mul] at this
    rw [← this]
  rw [h1, evalK, evalK, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [structK, evalK_powK hα, pow_add]
  ring

end Coords

/-! ### The eigenline of `B(m₀)` from a certificate -/

section Line

variable {d n : ℕ} {p : Fin (d + 1) → ℤ} {α : ℝ}

/-- The coordinates of `N_{kj}(y) = r_{kj} − 2 w_k a(y) δ_{kj}`. -/
def eigNK (R : Fin n → Fin n → ℤ) (w : Fin n → ℕ) (ac : Fin (d + 1) → ℤ) (k j : Fin n) :
    Fin (d + 1) → ℤ :=
  fun t ↦ constK (R k j) t - if k = j then 2 * (w k : ℤ) * ac t else 0

/-- **A line certificate over the Hecke field**, in coordinates:
`Σ_k C_{ik}(y) N_{kj}(y) = dd (δ_{ij} ψ_{a₀}(y) − δ_{j a₀} ψ_i(y))`. -/
def LineCertK (p : Fin (d + 1) → ℤ) (Nk C : Fin n → Fin n → Fin (d + 1) → ℤ) (dd : ℤ)
    (v : Fin (d + 1) → Fin n → ℤ) (a₀ : Fin n) : Prop :=
  ∀ i j t, ∑ k, mulK p (C i k) (Nk k j) t =
    dd * ((if i = j then v t a₀ else 0) - if j = a₀ then v t i else 0)

instance (p : Fin (d + 1) → ℤ) (Nk C : Fin n → Fin n → Fin (d + 1) → ℤ) (dd : ℤ)
    (v : Fin (d + 1) → Fin n → ℤ) (a₀ : Fin n) : Decidable (LineCertK p Nk C dd v a₀) := by
  unfold LineCertK; infer_instance

/-- **The kernel of `N(α)` is the line of `ψ(α)`**, from a line certificate. -/
theorem psiAt_mul_eq_of_lineCertK (hα : IsRootK p α) {Nk C : Fin n → Fin n → Fin (d + 1) → ℤ}
    {dd : ℤ} {v : Fin (d + 1) → Fin n → ℤ} {a₀ : Fin n} (h : LineCertK p Nk C dd v a₀)
    (hdd : dd ≠ 0) (x : Fin n → ℝ) (hx : ∀ k, ∑ j, evalK (Nk k j) α * x j = 0) (i : Fin n) :
    psiAt v α a₀ * x i = psiAt v α i * x a₀ := by
  have key : ∑ k, evalK (C i k) α * ∑ j, evalK (Nk k j) α * x j = 0 := by simp [hx]
  have e : ∑ k, evalK (C i k) α * ∑ j, evalK (Nk k j) α * x j =
      ∑ j, evalK (fun t ↦ ∑ k, mulK p (C i k) (Nk k j) t) α * x j := by
    simp_rw [evalK_sum, evalK_mulK hα, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have e2 : ∀ j, evalK (fun t ↦ ∑ k, mulK p (C i k) (Nk k j) t) α =
      dd * ((if i = j then psiAt v α a₀ else 0) - if j = a₀ then psiAt v α i else 0) := by
    intro j
    rw [show (fun t ↦ ∑ k, mulK p (C i k) (Nk k j) t) = fun t ↦
        dd * ((if i = j then v t a₀ else 0) - if j = a₀ then v t i else 0) from funext (h i j),
      evalK_mul_left, evalK_sub, evalK_ite, evalK_ite]
    rfl
  rw [e] at key
  simp_rw [e2, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  have hdd' : (dd : ℝ) ≠ 0 := by exact_mod_cast hdd
  have := (mul_eq_zero.mp key).resolve_left hdd'
  linarith

variable {N : ℕ}

theorem evalK_eigNK (R : Fin n → Fin n → ℤ) (w : Fin n → ℕ) (ac : Fin (d + 1) → ℤ) (k j : Fin n) :
    evalK (eigNK R w ac k j) α = R k j - if k = j then 2 * (w k : ℝ) * evalK ac α else 0 := by
  unfold eigNK
  rw [evalK_sub, evalK_constK, evalK_ite]
  split_ifs
  · have := evalK_mul_left (α := α) (2 * (w k : ℤ)) ac
    push_cast at this ⊢
    rw [← this]
  · rfl

/-- **The `a(α)`-eigenspace of `B(m₀)` over `ℝ` is the line of `φ(α)`**, from a line certificate
for `N(y) = (r_{kj}(2m₀) − 2 w_k a(y) δ_{kj})`. -/
theorem eigenline_of_lineCertK (D : ThetaBrandtData N (Fin n)) (m₀ : ℕ) (R : Fin n → Fin n → ℤ)
    (hR : ∀ i j, (r2 (D.L i j) m₀ : ℤ) = R i j) (hα : IsRootK p α) (ac : Fin (d + 1) → ℤ)
    {C : Fin n → Fin n → Fin (d + 1) → ℤ} {dd : ℤ} {v : Fin (d + 1) → Fin n → ℤ} {a₀ : Fin n}
    (h : LineCertK p (eigNK R D.w ac) C dd v a₀) (hdd : dd ≠ 0) (ha₀ : psiAt v α a₀ ≠ 0)
    (x : Fin n → ℝ) (hx : ∀ k, ∑ j, ((D.bQ m₀ k j : ℚ) : ℝ) * x j = evalK ac α * x k) :
    ∃ c : ℝ, x = c • fun j ↦ (D.w j : ℝ) * psiAt v α j := by
  have hw : ∀ j, (D.w j : ℝ) ≠ 0 := fun j ↦ by exact_mod_cast (D.w_pos j).ne'
  have hu : ∀ k, ∑ j, evalK (eigNK R D.w ac k j) α * (x j / D.w j) = 0 := by
    intro k
    have hk := hx k
    have e : ∀ j, ((D.bQ m₀ k j : ℚ) : ℝ) * x j = (R k j : ℝ) * (x j / D.w j) / 2 := by
      intro j
      have hr : ((r2 (D.L k j) m₀ : ℕ) : ℝ) = (R k j : ℝ) := by exact_mod_cast hR k j
      simp only [ThetaBrandtData.bQ]
      push_cast
      rw [hr]
      field_simp [hw j]
    simp only [e, ← Finset.sum_div] at hk
    simp_rw [evalK_eigNK, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    field_simp [hw k] at hk ⊢
    linarith
  have hl := psiAt_mul_eq_of_lineCertK hα h hdd _ hu
  refine ⟨x a₀ / D.w a₀ / psiAt v α a₀, funext fun i ↦ ?_⟩
  have hi := hl i
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hw i, hw a₀, ha₀] at hi ⊢
  linear_combination hi

/-- The eigen-rows `Σ_j r_{kj} ψ_j(y) = 2 w_k ψ_k(y) a(y)` in coordinates, every row. -/
def EigRowsK (p : Fin (d + 1) → ℤ) (R : Fin n → Fin n → ℤ) (w : Fin n → ℕ)
    (v : Fin (d + 1) → Fin n → ℤ) (ac : Fin (d + 1) → ℤ) : Prop :=
  ∀ k t, ∑ j, R k j * v t j = 2 * (w k : ℤ) * mulK p (fun s ↦ v s k) ac t

instance (p : Fin (d + 1) → ℤ) (R : Fin n → Fin n → ℤ) (w : Fin n → ℕ)
    (v : Fin (d + 1) → Fin n → ℤ) (ac : Fin (d + 1) → ℤ) : Decidable (EigRowsK p R w v ac) := by
  unfold EigRowsK; infer_instance

/-- One row in coordinates gives the real row identity. -/
theorem row_of_coords (hα : IsRootK p α) (v : Fin (d + 1) → Fin n → ℤ) (r : Fin n → ℤ) (z : ℤ)
    (k : Fin n) (A : Fin (d + 1) → ℤ)
    (h : ∀ t, ∑ j, r j * v t j = 2 * z * mulK p (fun s ↦ v s k) A t) :
    ∑ j, (r j : ℝ) * psiAt v α j = 2 * z * psiAt v α k * evalK A α := by
  have e : ∑ j, (r j : ℝ) * psiAt v α j = evalK (fun t ↦ ∑ j, r j * v t j) α := by
    rw [evalK_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalK_mul_left, psiAt_eq_evalK]
  rw [e, show (fun t ↦ ∑ j, r j * v t j) = fun t ↦ (2 * z) * mulK p (fun s ↦ v s k) A t from
    funext h, evalK_mul_left, evalK_mulK hα, ← psiAt_eq_evalK]
  push_cast
  ring

/-- **The eigen-equation `B(m₀) φ = a(α) φ` over `ℝ`**, from the coordinate rows. -/
theorem bQ_eigen_of_eigRowsK (D : ThetaBrandtData N (Fin n)) (m₀ : ℕ) (R : Fin n → Fin n → ℤ)
    (hR : ∀ i j, (r2 (D.L i j) m₀ : ℤ) = R i j) (hα : IsRootK p α)
    {v : Fin (d + 1) → Fin n → ℤ} {ac : Fin (d + 1) → ℤ} (h : EigRowsK p R D.w v ac) (k : Fin n) :
    ∑ j, ((D.bQ m₀ k j : ℚ) : ℝ) * (D.w j * psiAt v α j) = evalK ac α * (D.w k * psiAt v α k) := by
  have hrow := row_of_coords hα v (R k) (D.w k) k ac (h k)
  have hw : ∀ j, (D.w j : ℝ) ≠ 0 := fun j ↦ by exact_mod_cast (D.w_pos j).ne'
  have e : ∀ j, ((D.bQ m₀ k j : ℚ) : ℝ) * (D.w j * psiAt v α j) = (R k j : ℝ) * psiAt v α j / 2 := by
    intro j
    have hr : ((r2 (D.L k j) m₀ : ℕ) : ℝ) = (R k j : ℝ) := by exact_mod_cast hR k j
    simp only [ThetaBrandtData.bQ]
    push_cast
    rw [hr]
    field_simp [hw j]
  simp only [e, ← Finset.sum_div, hrow]
  push_cast
  ring

/-- **`φ(α)` is an eigenvector of every `B(m)`**: `B(m)` commutes with `B(m₀)` (the finite check
`CommCheck m₀`), so `B(m) φ` lies in the `a`-eigenspace of `B(m₀)`, which is the line of `φ`. -/
theorem exists_bQ_mulVec_eq_smul (D : ThetaBrandtData N (Fin n)) (hN : N.Prime) {m₀ : ℕ}
    (hcomm : D.CommCheck m₀) (φ : Fin n → ℝ) (a : ℝ)
    (heig : ∀ k, ∑ j, ((D.bQ m₀ k j : ℚ) : ℝ) * φ j = a * φ k)
    (hline : ∀ x : Fin n → ℝ, (∀ k, ∑ j, ((D.bQ m₀ k j : ℚ) : ℝ) * x j = a * x k) →
      ∃ c : ℝ, x = c • φ) (m : ℕ) :
    ∃ c : ℝ, ∀ k, ∑ j, ((D.bQ m k j : ℚ) : ℝ) * φ j = c * φ k := by
  set B₀ := (D.bQ m₀).map (Rat.castHom ℝ) with hB₀
  set B := (D.bQ m).map (Rat.castHom ℝ) with hB
  have hc : Commute B₀ B := (ThetaBrandtData.commute_bQ hN hcomm m).map (Rat.castHom ℝ).mapMatrix
  have hmv : ∀ (X : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℝ) (k : Fin n),
      (X.map (Rat.castHom ℝ) *ᵥ y) k = ∑ j, ((X k j : ℚ) : ℝ) * y j := by
    intro X y k
    simp [Matrix.mulVec, dotProduct]
  have h0 : B₀ *ᵥ φ = a • φ := funext fun k ↦ by
    rw [hmv, heig k]
    rfl
  have h1 : B₀ *ᵥ (B *ᵥ φ) = a • (B *ᵥ φ) := by
    rw [Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_smul]
  obtain ⟨c, hcx⟩ := hline (B *ᵥ φ) fun k ↦ by
    rw [← hmv, h1]
    rfl
  refine ⟨c, fun k ↦ ?_⟩
  rw [← hmv, hcx]
  rfl

end Line

/-! ### The coefficients of the orbit form, and the Hecke relations -/

section Hecke

variable {N n d : ℕ} [NeZero N] (D : ThetaBrandtData N (Fin n)) (hN : N.Prime)
  (v : Fin (d + 1) → Fin n → ℤ) (hv : ∀ k, ∑ j, v k j = 0) (a₀ : Fin n)

/-- **The coefficient of the orbit form, read on a row `i₀`**: if `φ(α)` is an eigenvector of
`B(m)` and `Σ_j r_{i₀ j}(2m) ψ_j = 2 w_{i₀} ψ_{i₀} A`, the coefficient `m` is `A`. -/
theorem coeff_orbitForm_eq_of_row (α : ℝ) (h0 : psiAt v α a₀ ≠ 0) (i₀ : Fin n)
    (hi₀ : psiAt v α i₀ ≠ 0) (m : ℕ)
    (hall : ∃ c : ℝ, ∀ k, ∑ j, ((D.bQ m k j : ℚ) : ℝ) * (D.w j * psiAt v α j) =
      c * (D.w k * psiAt v α k)) (A : ℝ)
    (hrow : ∑ j, (r2 (D.L i₀ j) m : ℝ) * psiAt v α j = 2 * D.w i₀ * psiAt v α i₀ * A) :
    (qExpansion 1 (orbitForm D hN v hv a₀ α)).coeff m = (A : ℂ) := by
  obtain ⟨c, hc⟩ := hall
  rw [coeff_orbitForm_of_eigen D hN v hv a₀ m α c h0 (hc a₀)]
  have hw : ∀ j, (D.w j : ℝ) ≠ 0 := fun j ↦ by exact_mod_cast (D.w_pos j).ne'
  have h1 := hc i₀
  have e : ∀ j, ((D.bQ m i₀ j : ℚ) : ℝ) * (D.w j * psiAt v α j) =
      (r2 (D.L i₀ j) m : ℝ) * psiAt v α j / 2 := by
    intro j
    simp only [ThetaBrandtData.bQ]
    push_cast
    field_simp [hw j]
  simp only [e, ← Finset.sum_div, hrow] at h1
  have : c = A := by
    have hne : (D.w i₀ : ℝ) * psiAt v α i₀ ≠ 0 := mul_ne_zero (hw i₀) hi₀
    apply mul_right_cancel₀ hne
    linear_combination -h1
  rw [this]

/-- The Hecke relations at the primes `ps` below `S`, in coordinates. -/
def HeckeK (p : Fin (d + 1) → ℤ) (A : ℕ → Fin (d + 1) → ℤ) (ps : List ℕ) (S : ℕ) : Prop :=
  ∀ q ∈ ps, ∀ i < S, ∀ t,
    A (q * i) t + (if q ∣ i then (q : ℤ) * A (i / q) t else 0) = mulK p (A q) (A i) t

instance (p : Fin (d + 1) → ℤ) (A : ℕ → Fin (d + 1) → ℤ) (ps : List ℕ) (S : ℕ) :
    Decidable (HeckeK p A ps S) := by
  unfold HeckeK; infer_instance

/-- The coefficient rows `Σ_j r_{i₀ j}(2m) ψ_j(y) = 2 w_{i₀} ψ_{i₀}(y) A_m(y)` for `m ≤ M`. -/
def RowsK (p : Fin (d + 1) → ℤ) (v : Fin (d + 1) → Fin n → ℤ) (z : ℤ) (i₀ : Fin n)
    (r : Fin n → List ℕ) (A : ℕ → Fin (d + 1) → ℤ) (M : ℕ) : Prop :=
  ∀ m ≤ M, ∀ t, ∑ j, (((r j).getD m 0 : ℕ) : ℤ) * v t j = 2 * z * mulK p (fun s ↦ v s i₀) (A m) t

instance (p : Fin (d + 1) → ℤ) (v : Fin (d + 1) → Fin n → ℤ) (z : ℤ) (i₀ : Fin n)
    (r : Fin n → List ℕ) (A : ℕ → Fin (d + 1) → ℤ) (M : ℕ) :
    Decidable (RowsK p v z i₀ r A M) := by
  unfold RowsK; infer_instance

/-- **The coefficient rows by one pass** over the theta rows `rs` (one list per class `j`) and the
table `tab`, so that the kernel never searches a long list (`rowsK_of_rowsL`). -/
def rowsL (p : Fin (d + 1) → ℤ) (v : Fin (d + 1) → Fin n → ℤ) (z : ℤ) (i₀ : Fin n) :
    List (List ℕ) → List (List ℤ) → Bool
  | _, [] => true
  | rs, a :: as =>
    decide (∀ t, ∑ j : Fin n, (((rs.getD j []).headD 0 : ℕ) : ℤ) * v t j =
        2 * z * mulK p (fun s ↦ v s i₀) (fun t ↦ a.getD t 0) t) &&
      rowsL p v z i₀ (rs.map List.tail) as

omit [NeZero N] in
theorem getD_map_tail {β : Type*} (rs : List (List β)) (j : ℕ) :
    (rs.map List.tail).getD j [] = (rs.getD j []).tail := by
  induction rs generalizing j with
  | nil => simp only [List.map_nil, List.getD_nil, List.tail_nil]
  | cons r rs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih j

omit [NeZero N] in
theorem getD_succ_eq_tail {β : Type*} (l : List β) (m : ℕ) (b : β) :
    l.getD (m + 1) b = l.tail.getD m b := by
  cases l <;> simp

omit [NeZero N] in
theorem rowsL_spec {p : Fin (d + 1) → ℤ} {z : ℤ} {i₀ : Fin n} :
    ∀ (tab : List (List ℤ)) (rs : List (List ℕ)), rowsL p v z i₀ rs tab = true →
      ∀ m < tab.length, ∀ t, ∑ j : Fin n, (((rs.getD j []).getD m 0 : ℕ) : ℤ) * v t j =
        2 * z * mulK p (fun s ↦ v s i₀) (fun t ↦ (tab.getD m []).getD t 0) t
  | [], _, _, m, hm, _ => absurd hm (Nat.not_lt_zero _)
  | a :: as, rs, h, m, hm, t => by
    simp only [rowsL, Bool.and_eq_true, decide_eq_true_eq] at h
    cases m with
    | zero =>
      have e : ∀ l : List ℕ, l.getD 0 0 = l.headD 0 := fun l ↦ by cases l <;> rfl
      simpa only [e, List.getD_cons_zero] using h.1 t
    | succ m =>
      have := rowsL_spec as (rs.map List.tail) h.2 m (by simpa using hm) t
      simpa only [getD_map_tail, ← getD_succ_eq_tail, List.getD_cons_succ] using this

omit [NeZero N] in
/-- `RowsK` from the one-pass check. -/
theorem rowsK_of_rowsL {p : Fin (d + 1) → ℤ} {z : ℤ} {i₀ : Fin n} {r : Fin n → List ℕ}
    {rs : List (List ℕ)} (hrs : ∀ j : Fin n, rs.getD j [] = r j) {tab : List (List ℤ)} {M : ℕ}
    (hM : M < tab.length) (h : rowsL p v z i₀ rs tab = true) :
    RowsK p v z i₀ r (fun m t ↦ (tab.getD m []).getD t 0) M := by
  intro m hm t
  have := rowsL_spec v tab rs h m (by omega) t
  simpa only [hrs] using this

omit [NeZero N] in
/-- The coefficient rows over `ℝ`, from the coordinate check and a row of theta series. -/
theorem rows_of_rowsK {p : Fin (d + 1) → ℤ} {α : ℝ} (hα : IsRootK p α) {i₀ : Fin n}
    {r : Fin n → List ℕ} {A : ℕ → Fin (d + 1) → ℤ} {M : ℕ} (h : RowsK p v (D.w i₀) i₀ r A M)
    (hr : ∀ j, ∀ m ≤ M, r2 (D.L i₀ j) m = (r j).getD m 0) (m : ℕ) (hm : m ≤ M) :
    ∑ j, (r2 (D.L i₀ j) m : ℝ) * psiAt v α j = 2 * D.w i₀ * psiAt v α i₀ * evalK (A m) α := by
  have := row_of_coords hα v (fun j ↦ (((r j).getD m 0 : ℕ) : ℤ)) (D.w i₀) i₀ (A m) (h m hm)
  simp only [fun j ↦ hr j m hm]
  push_cast at this ⊢
  exact this

omit [NeZero N] in
/-- `ψ_{i₀}(α) ≠ 0` from an inverse certificate `ψ_{i₀}(y) u(y) = c ≠ 0` in coordinates. -/
theorem psiAt_ne_zero_of_inv {p : Fin (d + 1) → ℤ} {α : ℝ} (hα : IsRootK p α) (i₀ : Fin n)
    (u : Fin (d + 1) → ℤ) (c : ℤ) (hc : c ≠ 0)
    (h : mulK p (fun s ↦ v s i₀) u = constK c) : psiAt v α i₀ ≠ 0 := by
  intro h0
  have := congrArg (fun z ↦ evalK z α) h
  simp only [evalK_mulK hα, evalK_constK, ← psiAt_eq_evalK, h0, zero_mul] at this
  exact hc (by exact_mod_cast this.symm)

/-- **The orbit form with its Hecke relations below Sturm's bound**, from

* `hall`: `φ(α)` is an eigenvector of every `B(m)` (`exists_bQ_mulVec_eq_smul`);
* `hrow`: a row `i₀` of theta series up to `M` and a table `A(m) ∈ ℤ[α]`,
  `Σ_j r_{i₀ j}(2m) ψ_j(α) = 2 w_{i₀} ψ_{i₀}(α) A_m(α)`;
* `hheck`: the Hecke relations at the primes below `S` on the table, in coordinates, with
  `S` above Sturm's bound of `S₂(Γ₀(N))`. -/
noncomputable def coeffEigenOrbit {p : Fin (d + 1) → ℤ} {α : ℝ} (hα : IsRootK p α)
    (hB1 : D.bQ 1 = 1) (h0 : psiAt v α a₀ ≠ 0) (i₀ : Fin n) (hi₀ : psiAt v α i₀ ≠ 0)
    (hall : ∀ m, ∃ c : ℝ, ∀ k, ∑ j, ((D.bQ m k j : ℚ) : ℝ) * (D.w j * psiAt v α j) =
      c * (D.w k * psiAt v α k))
    (A : ℕ → Fin (d + 1) → ℤ) (M : ℕ)
    (hrow : ∀ m ≤ M, ∑ j, (r2 (D.L i₀ j) m : ℝ) * psiAt v α j =
      2 * D.w i₀ * psiAt v α i₀ * evalK (A m) α)
    (S : ℕ) (ps : List ℕ) (hps : ∀ q < S, q.Prime → q ∈ ps) (hSM : ∀ q ∈ ps, ∀ i < S, q * i ≤ M)
    (hheck : HeckeK p A ps S) (hsturm : ((2 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat / 12 < S)
    (hSN : S ≤ N) (h2 : 2 < S) : CoeffEigen N :=
  have hc : ∀ m ≤ M, (qExpansion 1 (orbitForm D hN v hv a₀ α)).coeff m = (evalK (A m) α : ℂ) :=
    fun m hm ↦ coeff_orbitForm_eq_of_row D hN v hv a₀ α h0 i₀ hi₀ m (hall m) _ (hrow m hm)
  have hiM : ∀ i < S, i ≤ M := fun i hi ↦
    le_trans (by omega) (hSM 2 (hps 2 h2 Nat.prime_two) i hi)
  { f := orbitForm D hN v hv a₀ α
    S := S
    prime := hN
    sturm := hsturm
    S_le := hSN
    two_lt := h2
    one := coeff_one_orbitForm D hN v hv a₀ hB1 α h0
    hecke := fun q hq hqp i hi ↦ by
      have hqs := hps q hq hqp
      have hqM : q * i ≤ M := hSM q hqs i hi
      have hq1 : q ≤ M := by
        have := hSM q hqs 1 (by omega)
        rwa [mul_one] at this
      rw [hc _ hqM, hc _ hq1, hc _ (hiM i hi)]
      have hk := congrArg (fun z ↦ evalK z α) (funext (hheck q hqs i hi))
      rw [evalK_mulK hα] at hk
      by_cases hd : q ∣ i
      · simp only [hd, ↓reduceIte] at hk ⊢
        rw [evalK_add, evalK_mul_left] at hk
        rw [hc _ (le_trans (Nat.div_le_self i q) (hiM i hi))]
        push_cast at hk ⊢
        exact_mod_cast congrArg (fun z : ℝ ↦ (z : ℂ)) hk
      · simp only [hd, ↓reduceIte, add_zero] at hk ⊢
        exact_mod_cast congrArg (fun z : ℝ ↦ (z : ℂ)) hk }

end Hecke

end TauTrack.Corners.Simplex
