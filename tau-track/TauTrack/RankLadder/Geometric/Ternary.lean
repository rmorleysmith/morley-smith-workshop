/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GrossPrime.SmallD
public import TauCeti.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
public import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Finite checks for the geometric parity: ternary boxes, the fundamental discriminants down to
`−150`, and `χ_D(p)` as a Jacobi symbol

* `boxCheck`, `ncard_ternSet_eq_of_boxCheck`: the hypotheses of `GrossPrime.tf_box` as one boolean,
  so that a count `#{y : yᵀ S y = n}` is one box count `ternCount` after one kernel check.
* `fundList`: the 47 fundamental discriminants `D` with `−150 ≤ D < 0`, and `mem_fundList`:
  **every fundamental discriminant in `[−150, −1]` is in the list** (four kernel checks of `40`
  integers each).
* `fundamentalDiscriminantChar_natCast_eq_jacobiSym`: `χ_D(p) = (D/p)` for odd `p`, so that the
  splitting of `p` in `ℚ(√D)` is decided by `norm_num`'s Jacobi-symbol evaluation.
-/

@[expose] public section

open TauCeti TauCeti.Multiquadratic
open TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier

namespace TauTrack.RankLadder.Geometric

/-! ### Ternary boxes -/

/-- The hypotheses of `GrossPrime.tf_box` for the box `|yᵢ| ≤ bᵢ`, as one boolean. -/
def boxCheck (S : Matrix (Fin 3) (Fin 3) ℤ) (n : ℤ) (b0 b1 b2 : ℕ) : Bool :=
  decide (S 1 0 = S 0 1) && decide (S 2 0 = S 0 2) && decide (S 2 1 = S 1 2) &&
    decide (0 < S 1 1) && decide (0 < S 2 2) &&
    decide (0 < S 1 1 * S 2 2 - S 1 2 ^ 2) && decide (0 < S 0 0 * S 2 2 - S 0 2 ^ 2) &&
    decide (0 < S 0 0 * S 1 1 - S 0 1 ^ 2) && decide (0 < TauTrack.GrossPrime.tdet S) &&
    decide ((S 1 1 * S 2 2 - S 1 2 ^ 2) * n < TauTrack.GrossPrime.tdet S * ((b0 : ℤ) + 1) ^ 2) &&
    decide ((S 0 0 * S 2 2 - S 0 2 ^ 2) * n < TauTrack.GrossPrime.tdet S * ((b1 : ℤ) + 1) ^ 2) &&
    decide ((S 0 0 * S 1 1 - S 0 1 ^ 2) * n < TauTrack.GrossPrime.tdet S * ((b2 : ℤ) + 1) ^ 2)

/-- **A count of ternary vectors is a box count** once `boxCheck` holds. -/
theorem ncard_ternSet_eq_of_boxCheck {S : Matrix (Fin 3) (Fin 3) ℤ} {n : ℤ} (b0 b1 b2 : ℕ)
    (h : boxCheck S n b0 b1 b2 = true) :
    (ternSet S n).ncard = ternCount S b0 b1 b2 n := by
  simp only [boxCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h10, h20⟩, h21⟩, h11⟩, h22⟩, hA0⟩, hA1⟩, hA2⟩, hdet⟩, hb0⟩, hb1⟩, hb2⟩ := h
  exact ncard_ternSet_eq S n b0 b1 b2 (TauTrack.GrossPrime.tf_box S n b0 b1 b2
    ⟨h10, h20, h21⟩ h11 h22 ⟨hA0, hA1, hA2⟩ hdet ⟨hb0, hb1, hb2⟩)

/-! ### The fundamental discriminants in `[−150, −1]` -/

/-- The 47 fundamental discriminants `D` with `−150 ≤ D < 0`. -/
def fundList : List ℤ :=
  [-3, -4, -7, -8, -11, -15, -19, -20, -23, -24, -31, -35, -39, -40, -43, -47, -51, -52, -55,
    -56, -59, -67, -68, -71, -79, -83, -84, -87, -88, -91, -95, -103, -104, -107, -111, -115,
    -116, -119, -120, -123, -127, -131, -132, -136, -139, -143, -148]

/-- One block of forty integers `40k + m` of `mem_fundList`, as one kernel check. -/
theorem mem_fundList_block (k : ℕ) (hk : k < 4) :
    ∀ m ∈ List.range 40, 40 * k + m ≤ 150 → Int.IsFundamentalDiscr (-((40 * k + m : ℕ) : ℤ)) →
      -((40 * k + m : ℕ) : ℤ) ∈ fundList := by
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **Every fundamental discriminant `D` with `−150 ≤ D < 0` is in `fundList`.** -/
theorem mem_fundList {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hlo : -150 ≤ D) (hneg : D < 0) :
    D ∈ fundList := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, D = -(n : ℤ) := ⟨D.natAbs, by omega⟩
  subst hn
  have hn : n < 160 := by omega
  have h := mem_fundList_block (n / 40) (by omega) (n % 40) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  rw [Nat.div_add_mod] at h
  exact h (by omega) hD

/-! ### `χ_D(p)` as a Jacobi symbol -/

/-- **`χ_D(p) = (D/p)` for odd `p`** (TauCeti's `fundamentalDiscriminantChar` is the Kronecker
character, and the Kronecker symbol at an odd modulus is the Jacobi symbol). -/
theorem fundamentalDiscriminantChar_natCast_eq_jacobiSym {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : Odd p) :
    fundamentalDiscriminantChar D hD (p : ZMod D.natAbs) = jacobiSym D p := by
  have h := fundamentalDiscriminantChar_intCast hD (p : ℤ)
  rw [Int.cast_natCast] at h
  rw [h, kroneckerSym_eq_jacobiSym D hp]

end TauTrack.RankLadder.Geometric
