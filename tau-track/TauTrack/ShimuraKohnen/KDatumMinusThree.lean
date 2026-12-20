module

public import TauTrack.ShimuraKohnen.TwistMinusThree
public import TauTrack.ShimuraKohnen.TwistKernelD

/-!
# Round 15, phase B: `χ₋₃` as a Kohnen–Zagier datum

The remaining properties of the genus character `χ₋₃` on forms (`MinusThree.wM3`) that the lift
needs: odd (`wM3_neg`, `χ₋₃(−1) = −1`), invariant under `T` and `S` on forms (`wM3_formT`,
`wM3_formS`, `decide` tables over `a mod 3`, `b mod 6`, `c mod 3`), and summing to `0` over
`c mod 3` at `a = 0` (`wM3_zero_sum`). With the finite identity (`MinusThree.sIdentity`) this is
the datum `kdM3 : KDatum`, and the twisted kernel at `D = −3` has the laws of `TwistKernelD`.

No named inputs. No novelty is claimed.

**Links reached.** That `χ_D(Q)` depends only on the `SL₂(ℤ)`-class of `Q` is the classical
property of genus characters (Gross–Kohnen–Zagier, *Math. Ann.* 278 (1987), §I.2 `[memory]`);
here it is a finite check at `D = −3`.
-/

@[expose] public section

open Complex

namespace TauTrack.ShimuraKohnen.MinusThree

open TauTrack.ShimuraKohnen

theorem leg3_neg (n : ℤ) : leg3 (-n) = -leg3 n := by
  unfold leg3; split_ifs <;> omega

/-- `χ₋₃` on forms is odd: `W(−Q) = −W(Q)`. -/
theorem wM3_neg (μ a b c : ℤ) : wM3 μ (-a) (-b) (-c) = -wM3 μ a b c := by
  unfold wM3
  have ha : ((-a) % 3 = 0) ↔ (a % 3 = 0) := by omega
  rw [show (-b) ^ 2 - 4 * (-a) * (-c) = b ^ 2 - 4 * a * c by ring, leg3_neg, leg3_neg]
  simp only [ha]
  split_ifs <;> simp

/-- **`W_μ` is invariant under `T` on forms** (`μ ∈ {0, 1}`): a table. -/
theorem wM3_formT (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (a b c : ℤ) :
    wM3 μ a (2 * a + b) (a + b + c) = wM3 μ a b c := by
  rw [wM3_emod μ a (2 * a + b) (a + b + c), wM3_emod μ a b c,
    show (2 * a + b) % 6 = (2 * (a % 3) + b % 6) % 6 by omega,
    show (a + b + c) % 3 = (a % 3 + b % 6 + c % 3) % 3 by omega]
  obtain ⟨A, hA, hA0, hA3⟩ : ∃ A, a % 3 = A ∧ 0 ≤ A ∧ A < 3 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨B, hB, hB0, hB6⟩ : ∃ B, b % 6 = B ∧ 0 ≤ B ∧ B < 6 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨C, hC, hC0, hC3⟩ : ∃ C, c % 3 = C ∧ 0 ≤ C ∧ C < 3 := ⟨_, rfl, by omega, by omega⟩
  rw [hA, hB, hC]
  rcases hμ with rfl | rfl <;> interval_cases A <;> interval_cases B <;> interval_cases C <;>
    decide

/-- **`W_μ` is invariant under `S` on forms** (`μ ∈ {0, 1}`): a table. -/
theorem wM3_formS (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (a b c : ℤ) :
    wM3 μ c (-b) a = wM3 μ a b c := by
  rw [wM3_emod μ c (-b) a, wM3_emod μ a b c, show (-b) % 6 = (6 - b % 6) % 6 by omega]
  obtain ⟨A, hA, hA0, hA3⟩ : ∃ A, a % 3 = A ∧ 0 ≤ A ∧ A < 3 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨B, hB, hB0, hB6⟩ : ∃ B, b % 6 = B ∧ 0 ≤ B ∧ B < 6 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨C, hC, hC0, hC3⟩ : ∃ C, c % 3 = C ∧ 0 ≤ C ∧ C < 3 := ⟨_, rfl, by omega, by omega⟩
  rw [hA, hB, hC]
  rcases hμ with rfl | rfl <;> interval_cases A <;> interval_cases B <;> interval_cases C <;>
    decide

/-- `Σ_{c mod 3} W_μ(0, b, c) = Σ_c χ₋₃(c) = 0`. -/
theorem wM3_zero_sum (μ b : ℤ) : ∑ c : Fin twistM3.t, wM3 μ 0 b ((c : ℕ) : ℤ) = 0 := by
  change ∑ c : Fin 3, wM3 μ 0 b ((c : ℕ) : ℤ) = 0
  simp only [Fin.sum_univ_three, wM3, mul_zero, zero_mul, sub_zero, Int.zero_emod,
    ↓reduceIte]
  split_ifs <;> simp [leg3]

/-- **The Kohnen–Zagier datum at `D = −3`.** -/
def kdM3 : KDatum where
  toTwistDatum := twistM3
  neg := wM3_neg
  formT := wM3_formT
  formS := wM3_formS
  zero_sum := wM3_zero_sum
  sId := sIdentity

end TauTrack.ShimuraKohnen.MinusThree
