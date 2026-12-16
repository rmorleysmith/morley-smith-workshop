/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Monsky's matrix

For a squarefree `n` with odd part `p₁ ⋯ p_k`, Monsky's matrix `M_n ∈ M_{2k}(𝔽₂)` is built from the
additive Legendre symbols of the primes `p_i` (Monsky, appendix to Heath-Brown 1994, recalled).
The `2`-Selmer group of `E_n : y² = x³ - n²x` has `𝔽₂`-dimension `2 + 2k - rank M_n`
(STRUCTURES 1.301, task T015; checked against PARI for every squarefree `n < 1000` by
`scripts/monsky_matrix_check.py`).

This file only fixes the definitions shared by the descent side and the matrix side of T015.

* `legAdd a p ∈ ZMod 2` is the additive Legendre symbol `[a/p]`: `1` when `(a/p) = -1`, else `0`.
* `monskyA ps`: `A_ij = [p_j/p_i]` for `i ≠ j`, and `A_ii = Σ_{j ≠ i} A_ij`.
* `monskyD ps u = diag([u/p_i])`.
* `monskyMatrix ps false = [[A + D₂, D₂], [D₂, A + D₋₂]]` (odd `n`),
  `monskyMatrix ps true = [[D₂, A + D₂], [Aᵀ + D₂, D₋₁]]` (even `n`).
* `monskyN ps even = (2 if even, else 1) · ∏ p_i`, the `n` the matrix belongs to.
* `monskyCorank ps even = 2k - rank M_n`.
-/

namespace TauTrack.CongruentDescent

open Matrix

/-- The additive Legendre symbol `[a/p] ∈ 𝔽₂`: `1` exactly when the Jacobi symbol `(a/p)` is `-1`. -/
def legAdd (a : ℤ) (p : ℕ) : ZMod 2 :=
  if jacobiSym a p = -1 then 1 else 0

variable {k : ℕ} (ps : Fin k → ℕ)

/-- The Rédei part of Monsky's matrix: `A_ij = [p_j/p_i]` off the diagonal, row sums on it. -/
def monskyA : Matrix (Fin k) (Fin k) (ZMod 2) := fun i j =>
  if i = j then ∑ j' ∈ Finset.univ.erase i, legAdd (ps j') (ps i) else legAdd (ps j) (ps i)

/-- The diagonal matrix `diag([u/p_i])`. -/
def monskyD (u : ℤ) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.diagonal fun i => legAdd u (ps i)

/-- Monsky's matrix: `even = false` for odd `n = ∏ p_i`, `even = true` for `n = 2 ∏ p_i`. -/
def monskyMatrix (even : Bool) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod 2) :=
  if even then
    Matrix.fromBlocks (monskyD ps 2) (monskyA ps + monskyD ps 2)
      ((monskyA ps)ᵀ + monskyD ps 2) (monskyD ps (-1))
  else
    Matrix.fromBlocks (monskyA ps + monskyD ps 2) (monskyD ps 2)
      (monskyD ps 2) (monskyA ps + monskyD ps (-2))

/-- The squarefree `n` whose odd part is `∏ p_i`, doubled when `even`. -/
def monskyN (even : Bool) : ℕ :=
  (if even then 2 else 1) * ∏ i, ps i

/-- Monsky's corank `2k - rank M_n`; the predicted value of `dim Sel₂(E_n) - 2`. -/
noncomputable def monskyCorank (even : Bool) : ℕ :=
  2 * k - (monskyMatrix ps even).rank

/-- The hypotheses on `ps` used throughout: distinct odd primes. -/
structure OddPrimes : Prop where
  prime : ∀ i, (ps i).Prime
  ne_two : ∀ i, ps i ≠ 2
  injective : Function.Injective ps

theorem monskyMatrix_false :
    monskyMatrix ps false = Matrix.fromBlocks (monskyA ps + monskyD ps 2) (monskyD ps 2)
      (monskyD ps 2) (monskyA ps + monskyD ps (-2)) := rfl

theorem monskyMatrix_true :
    monskyMatrix ps true = Matrix.fromBlocks (monskyD ps 2) (monskyA ps + monskyD ps 2)
      ((monskyA ps)ᵀ + monskyD ps 2) (monskyD ps (-1)) := rfl

theorem monskyN_false : monskyN ps false = ∏ i, ps i := by simp [monskyN]

theorem monskyN_true : monskyN ps true = 2 * ∏ i, ps i := by simp [monskyN]

end TauTrack.CongruentDescent
