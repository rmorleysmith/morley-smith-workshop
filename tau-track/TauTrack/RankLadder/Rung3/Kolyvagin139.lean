/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung3.Isogeny139
import TauTrack.Zeta12.RankTwistSum

/-!
# The Heegner trace of discriminant `−139` from Kolyvagin's theorem and `rank E(K) = 3`

Let `K = ℚ(√−139)` and `E = 37b1 ⊗ χ₋₁₃₉`. The prime `37` splits in `K`, and the Heegner trace
`y_K = Σ_{[𝔞]} π(x_𝔞)` of the system `Neg139.heegnerQ` lies in `37b1(K)`. Kolyvagin's theorem says
that if `y_K` has infinite order then `rank 37b1(K) = 1`. Here

  `rank 37b1(K) = rank 37b1(ℚ) + rank E(ℚ) = 0 + 3 = 3`

(`finrank_point_K139_eq_three`: the rank sum `Zeta12.finrank_point_eq_add_finrank_quadraticTwist`,
`rank 37b1(ℚ) = 0` from `HeegnerDenom.ShaTwo37b`, and `rank E(ℚ) = 3` from `Isogeny139`), so `y_K`
has finite order (`htors_of_kolyvagin`). This is the classical deduction: Gross–Zagier and
Kolyvagin together give `L′(E/K, 1) = 0` as soon as `rank E(K) > 1`.

* `K139`, `omega_sq`: `K = ℚ[ω]`, `ω² = −139`.
* `varTwist_smul`: the twist of `37b1` by `(0, 139)` (TauCeti's `quadraticTwistOf`) is `E` after
  `x = 4x' + 184`, `y = 8y' + 4`.
* `finrank_point_K139_eq_three`: **`rank 37b1(ℚ(√−139)) = 3`**.
* `KolyvaginRankOne139`: Kolyvagin's theorem for `37b1` over `K` (named hypothesis).
* `htors_of_kolyvagin`: **the Heegner trace has finite order**, given `KolyvaginRankOne139`.
* `ord_139_eq_three_of_kolyvagin`, `weakBSD_EQ_of_kolyvagin`: **`ord_{s=1} L(E, s) = rank E(ℚ) = 3`**,
  given `KolyvaginRankOne139` and `GrossZagier bridge37b`.
-/

open WeierstrassCurve Module QuadraticAlgebra

namespace TauTrack.RankLadder.Rung3.Kolyvagin139

open TauTrack.RankThree TauTrack.RankThree.Neg139 TauTrack.RankLadder.Rung3.Isogeny139
open TauTrack.BSDLadder.EichlerShimura37b (E37bQ curve37b1)

/-- `X² + 139` has no rational root, so `ℚ[√−139]` is a field. -/
theorem fact_neg139 : Fact (∀ r : ℚ, r ^ 2 ≠ -139 + 0 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg r]⟩

attribute [local instance] fact_neg139

/-- The imaginary quadratic field `K = ℚ(√−139)` as `QuadraticAlgebra ℚ (-139) 0` (`ω² = −139`). -/
abbrev K139 : Type := QuadraticAlgebra ℚ (-139) 0

theorem omega_sq : (ω : K139) ^ 2 = algebraMap ℚ K139 (-139) := by
  rw [sq, omega_mul_omega_eq_mk]
  ext <;> simp

theorem omega_not_mem_range : (ω : K139) ∉ Set.range (algebraMap ℚ K139) := by
  rintro ⟨r, hr⟩
  have h := congrArg QuadraticAlgebra.im hr
  simp at h

/-- The change of variables `x = 4x' + 184`, `y = 8y' + 4`. -/
def varTwist : VariableChange ℚ := ⟨Units.mk0 2 (by norm_num), 184, 0, 4⟩

/-- **The twist of `37b1` by `(0, 139)` is `E = 37b1 ⊗ χ₋₁₃₉`** up to `varTwist`: the twist is
`y² = x³ − 556x² − 7110128x + 8551010896`. -/
theorem varTwist_smul : varTwist • E37bQ.quadraticTwistOf 0 139 = EQ := by
  ext <;> simp [varTwist, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

/-- **`rank 37b1(ℚ(√−139)) = 3`**: `rank 37b1(K) = rank 37b1(ℚ) + rank E(ℚ) = 0 + 3`. -/
theorem finrank_point_K139_eq_three : finrank ℤ (E37bQ⁄K139).toAffine.Point = 3 := by
  have h := TauTrack.Zeta12.finrank_point_eq_add_finrank_quadraticTwist_of_numberField
    (K := ℚ) (L := K139) (E := E37bQ)
  rw [TauTrack.Zeta12.rts_baseChange_self] at h
  rw [h, TauTrack.HeegnerDenom.finrank_point_E37bQ, zero_add, ← finrank_point_EQ_eq_three]
  unfold Module.finrank
  rw [TauTrack.Zeta12.rank_point_quadraticTwist_eq_of_sq_eq E37bQ omega_not_mem_range omega_sq,
    neg_neg, ← TauTrack.Zeta12.rts_rank_point_smul _ varTwist, varTwist_smul]

/-- **Kolyvagin's theorem for `37b1` over `K = ℚ(√−139)`**: if the Heegner trace
`y_K = Σᵢ param(τ_{Qᵢ})` of the system `heegnerQ` has infinite order, then `rank 37b1(K) = 1`.

Source: V. A. Kolyvagin, *Euler systems*, The Grothendieck Festschrift II, Progr. Math. 87 (1990),
435–483; B. Gross, *Kolyvagin's work on modular elliptic curves*, L-functions and Arithmetic
(Durham, 1989), LMS Lecture Note Ser. 153 (1991), 235–256. The hypotheses hold: `37b1` is modular
(`EichlerShimura37b.modularity_37b1`), `D = −139 ≠ −3, −4`, and `37` splits in `K`. The forms of
`heegnerQ` represent each class of `Pic(O_K)` once, all with `b ≡ 3 (mod 74)`, so the trace is the
image in `37b1(ℂ)` of the point `y_K ∈ 37b1(K)` of Gross–Zagier and Kolyvagin, and it has infinite
order exactly when `y_K` does. -/
def KolyvaginRankOne139 : Prop :=
  (¬ ∃ m : ℕ, 0 < m ∧ m • heegnerTrace TauTrack.Bridge37b.bridge37b heegnerQ = 0) →
    finrank ℤ (E37bQ⁄K139).toAffine.Point = 1

/-- **The Heegner trace of discriminant `−139` on `37b1` has finite order**, from Kolyvagin's
theorem and `rank 37b1(K) = 3`. -/
theorem htors_of_kolyvagin (hK : KolyvaginRankOne139) :
    ∃ m : ℕ, 0 < m ∧ m • heegnerTrace TauTrack.Bridge37b.bridge37b heegnerQ = 0 := by
  by_contra h
  have h1 := hK h
  rw [finrank_point_K139_eq_three] at h1
  exact absurd h1 (by norm_num)

/-- **`ord_{s=1} L(f_b ⊗ χ₋₁₃₉, s) = 3`**, given Kolyvagin's theorem and `GrossZagier bridge37b`. -/
theorem ord_139_eq_three_of_kolyvagin (hK : KolyvaginRankOne139)
    (hGZ : GrossZagier TauTrack.Bridge37b.bridge37b) :
    analyticOrderAt (ModularForm.L two_pos (TauTrack.GrossZagier.RankinSelbergOne.twistChiD 37
      fund_m139 TauTrack.S52.cusp37b)) 1 = 3 :=
  TauTrack.RankLadder.Rung3.ord_139 (htors_of_kolyvagin hK) hGZ

/-- **Weak BSD for `37b1 ⊗ χ₋₁₃₉`**, `ord_{s=1} L(E, s) = rank E(ℚ) = 3`, given Kolyvagin's theorem
and `GrossZagier bridge37b`. -/
theorem weakBSD_EQ_of_kolyvagin (hK : KolyvaginRankOne139)
    (hGZ : GrossZagier TauTrack.Bridge37b.bridge37b) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  weakBSD_EQ_of_heegner (htors_of_kolyvagin hK) hGZ

end TauTrack.RankLadder.Rung3.Kolyvagin139
