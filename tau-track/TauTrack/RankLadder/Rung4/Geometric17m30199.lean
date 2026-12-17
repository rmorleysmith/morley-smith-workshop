/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung4.Slices
import TauTrack.RankLadder.Geometric.Level17
import TauTrack.RankLadder.Rung1
import TauTrack.GrossPrime.Q17GrossSmall
import TauTrack.S75.TwistFricke

/-!
# Rung `4` at level `17`, geometrically: `D = −30199`, the Gross point at the equilibrium

`D = −30199 = −13 · 23 · 101` is a fundamental discriminant (`h(D) = 80`), and `17` is inert in
`ℚ(√D)` (`(D/17) = −1`). The twist `17a1 ⊗ χ₋₃₀₁₉₉` has rank `4` (`Rung4.Curve17m30199`).

At level `17` the quaternion algebra ramified at `17` and `∞` has two maximal orders, with
`wᵢ = #O_i^×/2 = (3, 1)`, Gross's ternary lattices `S₁₇,ᵢ`, and the eigenvector `ψ = (1, −1)` of
`f₁₇` (`TernarySplit.Q17`). The embedding numbers `eᵢ(D) = #{y : yᵀ S₁₇,ᵢ y = 30199}` are kernel
counts over lines (`Rung4.Slices`; boxes `103 × 42 × 42` and `73 × 59 × 42`, solved in the first
coordinate):

* `emb17_m30199`: **`e(−30199) = (120, 120)`**.
* `amp_m30199`: **the amplitude `t_D = Σᵢ ψᵢ eᵢ(D) = 0`**.
* `grossPoint_m30199`: **the Gross point `c_D = (eᵢ/2wᵢ)ᵢ = (20, 60) = 80 · (1/4, 3/4)`**, `80`
  times the equilibrium `(1/wᵢ)/Σⱼ(1/wⱼ)`. Its total mass `80` is `(1 − (D/17)) h(D)/#O_D^×`
  (Eichler's count; `h(−30199) = 80` from PARI, not proved here).
* `eichlerVanishing_m30199`: `e(D) = 0 ⟺ χ_D(17) = 1` at `D = −30199` (both sides false).
* `two_le_ord_17_m30199`: **`ord_{s=1} L(f₁₇ ⊗ χ₋₃₀₁₉₉, s) ≥ 2`**, from `t_D = 0`, Gross's
  formula (`GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp`), the root number `+1` of `f₁₇` and
  `L(f₁₇, 1) ≠ 0`, with **Gross's Proposition 6.4 for `c_D` at `D = −30199`** as the named
  hypothesis `hP` (the input `GrossLevel.input` of `Geometric.L17.level`).

`hP` is B. Gross, *Heights and the special values of L-series*, CMS Conf. Proc. 7 (1987),
Proposition 6.4: the height form of the Gross point `c_D` is the trace `tr_{17|D|→17}(Θ_K · V₁₇ Θ_K)`
in `M₂(Γ₀(17))`. It is an identity of modular forms of level `17`, true for every fundamental
`D < 0` with `17` inert, and it does not mention `L(f ⊗ χ_D, s)` or the rank. The corpus proves it
discriminant by discriminant below Sturm's bound for prime `|D|` (`GrossPrime.PrimeD`); for the
composite `|D| = 13 · 23 · 101` the interior sum of the trace needs genus theory with three
primes, which the corpus does not have (task T022 proves it for every `D`).

The counts were found and the equilibrium checked with
`scripts/numerics/rank_ladder/gen_rung4_17m30199.py`.
-/

open TauCeti TauCeti.Multiquadratic ModularForm
open TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit.Q17
open TauTrack.GrossPrime (GrossProp64 grossPoint)
open TauTrack.GrossPrime.Q17 (emb17)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.BSDLadder.Level17 (cusp17)
open TauTrack.RankLadder.Geometric

namespace TauTrack.RankLadder.Rung4.Neg30199

open TauTrack.RankLadder.Rung4.Slices

instance instNeZero_m30199 : NeZero (-30199 : ℤ).natAbs := ⟨by decide⟩

/-- `30199 = 13 · 23 · 101` is squarefree. -/
theorem squarefree_30199 : Squarefree 30199 := by
  rw [show (30199 : ℕ) = 13 * (23 * 101) by norm_num, Nat.squarefree_mul_iff,
    Nat.squarefree_mul_iff]
  refine ⟨by norm_num, (Nat.prime_iff.1 (by norm_num)).squarefree, by norm_num,
    (Nat.prime_iff.1 (by norm_num)).squarefree, (Nat.prime_iff.1 (by norm_num)).squarefree⟩

/-- **`−30199` is a fundamental discriminant.** -/
theorem fund_m30199 : Int.IsFundamentalDiscr (-30199) := by
  have h := TauTrack.S75.TwistFricke.isFundamentalDiscr_neg (t := 30199) (by norm_num)
    squarefree_30199
  simpa using h

/-- **`17` is inert in `ℚ(√−30199)`**: `χ_D(17) = (−30199/17) = −1`. -/
theorem chi17_m30199 :
    fundamentalDiscriminantChar (-30199) fund_m30199 ((17 : ℕ) : ZMod (-30199 : ℤ).natAbs) = -1 := by
  rw [Geometric.fundamentalDiscriminantChar_natCast_eq_jacobiSym (p := 17) fund_m30199
    ⟨8, by norm_num⟩]
  norm_num

/-! ### The embedding numbers -/

/-! The two counts, each in four chunks of lines (one kernel check per chunk). -/

theorem chunk0_a : ternCountChunk (S17 0) 103 42 42 30199 0 21 = 30 := by decide +kernel
theorem chunk0_b : ternCountChunk (S17 0) 103 42 42 30199 21 42 = 28 := by decide +kernel
theorem chunk0_c : ternCountChunk (S17 0) 103 42 42 30199 42 63 = 30 := by decide +kernel
theorem chunk0_d : ternCountChunk (S17 0) 103 42 42 30199 63 85 = 32 := by decide +kernel

theorem chunk1_a : ternCountChunk (S17 1) 73 59 42 30199 0 30 = 24 := by decide +kernel
theorem chunk1_b : ternCountChunk (S17 1) 73 59 42 30199 30 60 = 36 := by decide +kernel
theorem chunk1_c : ternCountChunk (S17 1) 73 59 42 30199 60 90 = 38 := by decide +kernel
theorem chunk1_d : ternCountChunk (S17 1) 73 59 42 30199 90 119 = 22 := by decide +kernel

/-- `e₀(−30199) = 120`: the lines `|b| ≤ 42`, `|c| ≤ 42` of the box `103 × 42 × 42`. -/
theorem emb17_m30199_0 : (ternSet (S17 0) 30199).ncard = 120 := by
  rw [ncard_ternSet_eq_of_sliceCheck (S := S17 0) (n := 30199) 103 42 42 (by decide +kernel)
    (by decide), ternCountSlices_eq_chunks _ _ _ _ _ (c1 := 21) (c2 := 42) (c3 := 63)
    (by norm_num) (by norm_num) (by norm_num), chunk0_a, chunk0_b, chunk0_c, chunk0_d]

/-- `e₁(−30199) = 120`: the lines `|b| ≤ 59`, `|c| ≤ 42` of the box `73 × 59 × 42`. -/
theorem emb17_m30199_1 : (ternSet (S17 1) 30199).ncard = 120 := by
  rw [ncard_ternSet_eq_of_sliceCheck (S := S17 1) (n := 30199) 73 59 42 (by decide +kernel)
    (by decide), ternCountSlices_eq_chunks _ _ _ _ _ (c1 := 30) (c2 := 60) (c3 := 90)
    (by norm_num) (by norm_num) (by norm_num), chunk1_a, chunk1_b, chunk1_c, chunk1_d]

/-- **`e(−30199) = (120, 120)`.** -/
theorem emb17_m30199 : emb17 (-30199) = ![120, 120] := by
  funext i
  fin_cases i
  · rw [emb17, neg_neg]
    exact emb17_m30199_0
  · rw [emb17, neg_neg]
    exact emb17_m30199_1

theorem emb17_m30199_ne_zero : emb17 (-30199) ≠ 0 := by
  rw [emb17_m30199]
  intro h
  have := congrFun h 0
  simp at this

/-- **The amplitude vanishes: `t_D = Σᵢ ψᵢ eᵢ(−30199) = 120 − 120 = 0`.** -/
theorem amp_m30199 : L17.level.amp (-30199) = 0 := by
  show ∑ i : Fin 2, ((psi17_0 i : ℤ) : ℚ) * ((emb17 (-30199) i : ℕ) : ℚ) = 0
  rw [emb17_m30199, Fin.sum_univ_two]
  norm_num [psi17_0]

/-- **`e(−30199) ∈ ψ^⊥`.** -/
theorem emb17_m30199_mem_psiPerp : natVec (emb17 (-30199)) ∈ psiPerp psi17_0 :=
  (L17.level.amp_eq_zero_iff (-30199)).1 amp_m30199

/-- **The Gross point at the equilibrium**: `c_D = (eᵢ/2wᵢ)ᵢ = (20, 60) = 80 · (1/4, 3/4)`, and
`(1/4, 3/4) = (1/wᵢ)/Σⱼ(1/wⱼ)` for `w = (3, 1)`. -/
theorem grossPoint_m30199 :
    grossPoint w17 (emb17 (-30199)) = ![20, 60] ∧
      grossPoint w17 (emb17 (-30199)) =
        fun i ↦ 80 * ((1 / (w17 i : ℚ)) / ∑ j, 1 / (w17 j : ℚ)) := by
  rw [emb17_m30199]
  constructor
  · funext i
    fin_cases i <;> norm_num [grossPoint, w17]
  · funext i
    fin_cases i <;> norm_num [grossPoint, w17, Fin.sum_univ_succ]

/-- **Eichler's vanishing at `D = −30199`**: `e(D) ≠ 0` and `χ_D(17) ≠ 1`. -/
theorem eichlerVanishing_m30199 : L17.level.EichlerVanishing fund_m30199 := by
  change emb17 (-30199) = 0 ↔
    fundamentalDiscriminantChar (-30199) fund_m30199 ((17 : ℕ) : ZMod (-30199 : ℤ).natAbs) = 1
  rw [chi17_m30199]
  exact ⟨fun h ↦ absurd h emb17_m30199_ne_zero, fun h ↦ absurd h (by decide)⟩

/-- **`ord_{s=1} L(f₁₇ ⊗ χ₋₃₀₁₉₉, s) ≥ 2`** from `t_D = 0`, given Gross's Proposition 6.4 for the
Gross point `c_D` at `D = −30199` (B. Gross 1987; see the module docstring). -/
theorem two_le_ord_17_m30199
    (hP : GrossProp64 17 latAll17 fund_m30199 (grossPoint w17 (emb17 (-30199)))) :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 17 fund_m30199 cusp17)) 1 :=
  GrossLevel.two_le_analyticOrderAt_of_mem_psiPerp (Λ := L17.level)
    TauTrack.RankLadder.Rung1.hasRootNumber_cusp17 (by norm_num) (show Nat.Coprime 17 30199 by norm_num)
    eichlerVanishing_m30199 hP emb17_m30199_ne_zero emb17_m30199_mem_psiPerp
    TauTrack.GrossPrime.Q17.central_values_ne_zero_17_neg_three.1

end TauTrack.RankLadder.Rung4.Neg30199
