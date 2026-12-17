/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Siegel.EvenQuatGram

/-!
# Shells of an even quaternary lattice, and the Gram matrices of regular polygons

For a maximal order `O_i` of the definite quaternion algebra of prime level, the corpus's lattice
`L_ii = I_i⁻¹ I_i` (`TernarySplit/Q{p}Pair*.lean`) carries the form `q = 2·nrd`, so the units of `O_i`
are the vectors with `q = 2`, and there are `2 w_i` of them. Their convex hull is a centrally
symmetric polygon: a segment (`w = 1`), a square (`w = 2`) or a regular hexagon (`w = 3`).

* `shell G n`: the integer vectors with `xᵀ G x = n`.
* `abs_le_of_qf_eq`: the box `|x_i| ≤ b_i` containing a shell, from `G · A = N` (Cauchy–Schwarz
  against a column of `G⁻¹`, `EvenQuatGram.coord_sq_le`).
* `shell_eq_range`: **a shell equals the range of an explicit list**, from one finite check over
  the box.
* `gram G u`: the Gram matrix `(u_k ᵀ G u_l)_{k,l}` of a list of vectors;
  `segmentGram`, `squareGram`, `hexagonGram`: the circulant Gram matrices of the vertices of a
  segment, a square and a regular hexagon centred at `0` with `q = 2`: `(2, −2)`, `(2, 0, −2, 0)`,
  `(2, 1, −1, −2, −1, 1)`.

Classical links (recalled): M. Eichler (1955) for `#O_i^× = 2 w_i` and the mass formula; the
unit groups of maximal orders of definite quaternion algebras over `ℚ` are cyclic of order 2, 4, 6
or the binary dihedral / tetrahedral groups at `p = 2, 3` (J. Voight, *Quaternion Algebras*,
GTM 288 (2021), §11.5 and §32.6). No novelty is claimed.
-/

open Matrix

namespace TauTrack.Corners.Simplex

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky

/-- The integer vectors `x` with `xᵀ G x = n`. -/
def shell (G : Matrix (Fin 4) (Fin 4) ℤ) (n : ℤ) : Set (Fin 4 → ℤ) :=
  {x | qf G (x 0) (x 1) (x 2) (x 3) = n}

/-- **The box**: `N x_i² ≤ Q(x) A_ii` for integer vectors. -/
theorem coord_sq_le_qf {N : ℕ} [NeZero N] (c : EvenQuatGram N) (x : Fin 4 → ℤ) (i : Fin 4) :
    (N : ℤ) * x i ^ 2 ≤ qf c.G (x 0) (x 1) (x 2) (x 3) * c.A i i := by
  have h := c.coord_sq_le (fun j ↦ (x j : ℚ)) i
  rw [c.form_lattice] at h
  have e : ∑ k, (x k : ℚ) * ∑ j, ((c.G k j : ℤ) : ℚ) * (x j : ℚ) =
      ((qf c.G (x 0) (x 1) (x 2) (x 3) : ℤ) : ℚ) := by
    rw [← dotProduct_mulVec_eq_qf]
    simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul]
  rw [e] at h
  exact_mod_cast h

/-- **The box containing a shell**: if `xᵀ G x = n` and `n A_ii < N (b + 1)²` then `|x_i| ≤ b`. -/
theorem abs_le_of_qf_eq {N : ℕ} [NeZero N] (c : EvenQuatGram N) {n : ℕ} {x : Fin 4 → ℤ}
    (hx : qf c.G (x 0) (x 1) (x 2) (x 3) = n) (i : Fin 4) {b : ℕ}
    (hb : (n : ℤ) * c.A i i < N * ((b : ℤ) + 1) ^ 2) : -(b : ℤ) ≤ x i ∧ x i ≤ b := by
  have h := coord_sq_le_qf c x i
  rw [hx] at h
  have hN1 : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hlt : x i ^ 2 < ((b : ℤ) + 1) ^ 2 := by
    by_contra hge
    have hge' := not_lt.mp hge
    nlinarith
  have habs := abs_lt_of_sq_lt_sq hlt (by positivity)
  rw [abs_lt] at habs
  constructor <;> omega

/-- **A shell is the range of an explicit list**, from the box bounds and one finite check. -/
theorem shell_eq_range {N : ℕ} [NeZero N] (c : EvenQuatGram N) (n : ℕ) {m : ℕ}
    (u : Fin m → Fin 4 → ℤ) (b0 b1 b2 b3 : ℕ)
    (h0 : (n : ℤ) * c.A 0 0 < N * ((b0 : ℤ) + 1) ^ 2)
    (h1 : (n : ℤ) * c.A 1 1 < N * ((b1 : ℤ) + 1) ^ 2)
    (h2 : (n : ℤ) * c.A 2 2 < N * ((b2 : ℤ) + 1) ^ 2)
    (h3 : (n : ℤ) * c.A 3 3 < N * ((b3 : ℤ) + 1) ^ 2)
    (hu : ∀ k, qf c.G (u k 0) (u k 1) (u k 2) (u k 3) = n)
    (hbox : ∀ a ∈ Finset.Icc (-(b0 : ℤ)) b0, ∀ b ∈ Finset.Icc (-(b1 : ℤ)) b1,
      ∀ c' ∈ Finset.Icc (-(b2 : ℤ)) b2, ∀ d ∈ Finset.Icc (-(b3 : ℤ)) b3,
        qf c.G a b c' d = n → ∃ k, u k = ![a, b, c', d]) :
    shell c.G n = Set.range u := by
  ext x
  constructor
  · intro hx
    have hx' : qf c.G (x 0) (x 1) (x 2) (x 3) = n := hx
    obtain ⟨k, hk⟩ := hbox (x 0) (Finset.mem_Icc.mpr (abs_le_of_qf_eq c hx' 0 h0))
      (x 1) (Finset.mem_Icc.mpr (abs_le_of_qf_eq c hx' 1 h1))
      (x 2) (Finset.mem_Icc.mpr (abs_le_of_qf_eq c hx' 2 h2))
      (x 3) (Finset.mem_Icc.mpr (abs_le_of_qf_eq c hx' 3 h3)) hx'
    refine ⟨k, ?_⟩
    rw [hk]
    funext i
    fin_cases i <;> rfl
  · rintro ⟨k, rfl⟩
    exact hu k

/-- A shell given by an injective list of `m` vectors has `m` elements. -/
theorem ncard_shell_of_eq_range {G : Matrix (Fin 4) (Fin 4) ℤ} {n : ℤ} {m : ℕ}
    {u : Fin m → Fin 4 → ℤ} (h : shell G n = Set.range u) (hinj : Function.Injective u) :
    (shell G n).ncard = m := by
  rw [h, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Gram matrix `(u_kᵀ G u_l)_{k,l}` of a list of vectors. -/
def gram (G : Matrix (Fin 4) (Fin 4) ℤ) {m : ℕ} (u : Fin m → Fin 4 → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun k l ↦ u k ⬝ᵥ (G *ᵥ u l)

/-- The Gram matrix of the two vertices `±u` of a segment, `q(u) = 2`. -/
def segmentGram : Matrix (Fin 2) (Fin 2) ℤ := circulant ![2, -2]

/-- The Gram matrix of the four vertices of a square, `q = 2`, in cyclic order. -/
def squareGram : Matrix (Fin 4) (Fin 4) ℤ := circulant ![2, 0, -2, 0]

/-- The Gram matrix of the six vertices of a regular hexagon, `q = 2`, in cyclic order. -/
def hexagonGram : Matrix (Fin 6) (Fin 6) ℤ := circulant ![2, 1, -1, -2, -1, 1]

end TauTrack.Corners.Simplex
