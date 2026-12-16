import TauTrack.Index11.AllPrimesNeg43
import TauTrack.Index11.ShaInertNeg19

/-!
# `Ш(11a1/ℚ)[p] = 0` for every prime inert in one of `ℚ(√−7)`, `ℚ(√−2)`, `ℚ(√−19)`, `ℚ(√−43)`

`nsmul_ne_twistPointNeg43` (`AllPrimesNeg43.lean`) gives hypothesis (h5) of Kolyvagin's theorem
for 11a1 over `ℚ(√−43)` (`kolyvagin_11a1_Kneg43_unconditional`) at every odd prime. With
`ShaInert.lean` (`ℚ(√−7)`, `ℚ(√−2)`) and `ShaInertNeg19.lean` (`ℚ(√−19)`):

* `heegnerPointNeg43_not_mem_nsmul`: the Heegner point of 11a1 over `ℚ(√−43)` is divisible by no
  `n ≥ 3`.
* `torsionBy_sha_curve11a2_eq_bot_of_inert_neg43`: **`Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 5`
  with `(−43/p) = −1`**.
* `torsionBy_sha_curve11a2_eq_bot_of_inert_four`: **`Ш(11a1/ℚ)[p] = 0` for every prime `p` with
  `(−7/p) = −1`, `(−8/p) = −1`, `(−19/p) = −1` or `(−43/p) = −1`**.
* `birchSwinnertonDyer_curve11a2_of_sha_split_four`: **the Birch–Swinnerton-Dyer conjecture for
  11a1 follows from `Ш(11a1/ℚ)[p] = 0` at the primes inert in none of the four fields**:
  `(−7/p) = (−8/p) = (−19/p) = 1` and `(−43/p) ≠ −1`.
* `birchSwinnertonDyer_curve11a2_of_sha_split_four'`: the same with the remaining set written as
  `p = 43` and the primes split in all four fields. The first such primes are
  `11, 443, 617, 809, 883, 947`.

The primes `7` and `19` are inert in `ℚ(√−2)` and `ℚ(√−7)`; the prime `43` splits in `ℚ(√−7)`,
`ℚ(√−2)` and `ℚ(√−19)` and ramifies in `ℚ(√−43)`.
-/

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.WorkedExamples

namespace TauTrack.Index11

open TauTrack.S48 TauTrack.S52 TauTrack.Kolyvagin TauTrack.BSDLadder
open TauTrack.BSDLadder.Level11BSDConsolidation TauTrack.Heegner.Level11HeegnerSystem
open TauTrack.BSDLadder.Velu11 TauTrack.Szpiro TauTrack.Szpiro.SelmerDual

attribute [local instance] fact_neg43

/-- **The Heegner point of 11a1 over `ℚ(√−43)` is divisible by no `n ≥ 3`.** -/
theorem heegnerPointNeg43_not_mem_nsmul {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {ω : K} (hω : ω ^ 2 = ω - 11) {n : ℕ}
    (hn : 3 ≤ n) (Q : (curveK K).toAffine.Point) : n • Q ≠ heegnerPointNeg43 hω :=
  heegnerPointNeg43_not_mem_nsmul_of hω (nsmul_ne_twistPointNeg43 hn) Q

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 5` inert in `ℚ(√−43)`.** -/
theorem torsionBy_sha_curve11a2_eq_bot_of_inert_neg43 {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hjac : jacobiSym (-43) p = -1) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hjac
  have hp11 : p ≠ 11 := by
    rintro rfl
    norm_num at hjac
  exact (kolyvagin_11a1_Kneg43_unconditional hp2 hp5 hp11 (by rw [discr_Kneg43]; exact hjac)
    (heegnerPointNeg43_not_mem_nsmul omega_sq_neg43
      (lt_of_le_of_ne hp.two_le (Ne.symm hp2)))).2

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p` inert in `ℚ(√−7)`, `ℚ(√−2)`, `ℚ(√−19)` or
`ℚ(√−43)`.** -/
theorem torsionBy_sha_curve11a2_eq_bot_of_inert_four {p : ℕ} (hp : p.Prime)
    (hjac : jacobiSym (-7) p = -1 ∨ jacobiSym (-8) p = -1 ∨ jacobiSym (-19) p = -1 ∨
      jacobiSym (-43) p = -1) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  by_cases hp5 : p = 5
  · subst hp5
    exact torsionBy_sha_five_E11Q
  · rcases hjac with h | h | h | h
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert_neg7 hp hp5 h
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert_neg8 hp hp5 h
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert_neg19 hp hp5 h
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert_neg43 hp hp5 h

/-- **The Birch–Swinnerton-Dyer conjecture for 11a1 from `Ш[p] = 0` at the primes inert in none
of `ℚ(√−7)`, `ℚ(√−2)`, `ℚ(√−19)`, `ℚ(√−43)`.** -/
theorem birchSwinnertonDyer_curve11a2_of_sha_split_four
    (hsha : ∀ p : ℕ, p.Prime → jacobiSym (-7) p = 1 → jacobiSym (-8) p = 1 →
      jacobiSym (-19) p = 1 → jacobiSym (-43) p ≠ -1 →
      AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥) :
    (curve11a2.baseChange ℚ).BirchSwinnertonDyer := by
  refine birchSwinnertonDyer_curve11a2_of_sha_split_three fun p hp h7 h8 h19 ↦ ?_
  by_cases h43 : jacobiSym (-43) p = -1
  · exact torsionBy_sha_curve11a2_eq_bot_of_inert_four hp (Or.inr (Or.inr (Or.inr h43)))
  · exact hsha p hp h7 h8 h19 h43

/-- **The Birch–Swinnerton-Dyer conjecture for 11a1 from `Ш[43] = 0` and `Ш[p] = 0` at the primes
split in the four fields `ℚ(√−7)`, `ℚ(√−2)`, `ℚ(√−19)`, `ℚ(√−43)`.** The first primes split in
the four fields are `11, 443, 617, 809, 883, 947`. -/
theorem birchSwinnertonDyer_curve11a2_of_sha_split_four'
    (h43 : AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha 43 = ⊥)
    (hsha : ∀ p : ℕ, p.Prime → jacobiSym (-7) p = 1 → jacobiSym (-8) p = 1 →
      jacobiSym (-19) p = 1 → jacobiSym (-43) p = 1 →
      AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥) :
    (curve11a2.baseChange ℚ).BirchSwinnertonDyer := by
  refine birchSwinnertonDyer_curve11a2_of_sha_split_four fun p hp h7 h8 h19 hne ↦ ?_
  by_cases hp43 : p = 43
  · subst hp43
    exact_mod_cast h43
  have : NeZero p := ⟨hp.ne_zero⟩
  have h0 : jacobiSym (-43) p ≠ 0 := by
    rw [Ne, jacobiSym.eq_zero_iff_not_coprime, not_not]
    exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp43)
  rcases jacobiSym.trichotomy (-43) p with h | h | h
  · exact absurd h h0
  · exact hsha p hp h7 h8 h19 h
  · exact absurd h hne

end TauTrack.Index11
