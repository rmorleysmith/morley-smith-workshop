import TauTrack.Heegner.Level11HeegnerFields
import TauTrack.Index11.AllPrimesNeg19
import TauTrack.Index11.ShaInert

/-!
# `Ш(11a1/ℚ)[p] = 0` for every prime inert in `ℚ(√−19)`

`nsmul_ne_twistPointNeg19` (`AllPrimesNeg19.lean`) gives hypothesis (h5) of Kolyvagin's theorem
for 11a1 over `ℚ(√−19)` (`kolyvagin_11a1_Kneg19_unconditional`) at every odd prime.

* `heegnerPointNeg19_not_mem_nsmul`: the Heegner point of 11a1 over `ℚ(√−19)` is divisible by no
  `n ≥ 3`.
* `torsionBy_sha_curve11a2_eq_bot_of_inert_neg19`: **`Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 5`
  with `(−19/p) = −1`**.
* `torsionBy_sha_curve11a2_eq_bot_of_inert_three`: `Ш(11a1/ℚ)[p] = 0` for every prime `p` inert
  in `ℚ(√−7)`, `ℚ(√−2)` or `ℚ(√−19)`.
* `birchSwinnertonDyer_curve11a2_of_sha_split_three`: the Birch–Swinnerton-Dyer conjecture for
  11a1 follows from `Ш(11a1/ℚ)[p] = 0` at the primes split in the three fields
  (`(−7/p) = (−8/p) = (−19/p) = 1`).
-/

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.WorkedExamples

namespace TauTrack.Index11

open TauTrack.S48 TauTrack.S52 TauTrack.Kolyvagin TauTrack.BSDLadder
open TauTrack.BSDLadder.Level11BSDConsolidation TauTrack.Heegner.Level11HeegnerSystem
open TauTrack.BSDLadder.Velu11 TauTrack.Szpiro TauTrack.Szpiro.SelmerDual

attribute [local instance] fact_neg19

/-- **The Heegner point of 11a1 over `ℚ(√−19)` is divisible by no `n ≥ 3`.** -/
theorem heegnerPointNeg19_not_mem_nsmul {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [DecidableEq K] [Algebra.IsQuadraticExtension ℚ K] {ω : K} (hω : ω ^ 2 = ω - 5) {n : ℕ}
    (hn : 3 ≤ n) (Q : (curveK K).toAffine.Point) : n • Q ≠ heegnerPointNeg19 hω :=
  heegnerPointNeg19_not_mem_nsmul_of hω (nsmul_ne_twistPointNeg19 hn) Q

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 5` inert in `ℚ(√−19)`.** -/
theorem torsionBy_sha_curve11a2_eq_bot_of_inert_neg19 {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (hjac : jacobiSym (-19) p = -1) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hjac
  have hp11 : p ≠ 11 := by
    rintro rfl
    norm_num at hjac
  exact (kolyvagin_11a1_Kneg19_unconditional hp2 hp5 hp11 (by rw [discr_Kneg19]; exact hjac)
    (heegnerPointNeg19_not_mem_nsmul omega_sq_neg19
      (lt_of_le_of_ne hp.two_le (Ne.symm hp2)))).2

/-- **`Ш(11a1/ℚ)[p] = 0` for every prime `p` inert in `ℚ(√−7)`, `ℚ(√−2)` or `ℚ(√−19)`.** -/
theorem torsionBy_sha_curve11a2_eq_bot_of_inert_three {p : ℕ} (hp : p.Prime)
    (hjac : jacobiSym (-7) p = -1 ∨ jacobiSym (-8) p = -1 ∨ jacobiSym (-19) p = -1) :
    AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥ := by
  by_cases hp5 : p = 5
  · subst hp5
    exact torsionBy_sha_five_E11Q
  · rcases hjac with h | h | h
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert_neg7 hp hp5 h
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert_neg8 hp hp5 h
    · exact torsionBy_sha_curve11a2_eq_bot_of_inert_neg19 hp hp5 h

/-- **The Birch–Swinnerton-Dyer conjecture for 11a1 from `Ш[p] = 0` at the primes split in
`ℚ(√−7)`, `ℚ(√−2)` and `ℚ(√−19)`.** The prime `19` is inert in `ℚ(√−7)`. -/
theorem birchSwinnertonDyer_curve11a2_of_sha_split_three
    (hsha : ∀ p : ℕ, p.Prime → jacobiSym (-7) p = 1 → jacobiSym (-8) p = 1 →
      jacobiSym (-19) p = 1 → AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥) :
    (curve11a2.baseChange ℚ).BirchSwinnertonDyer := by
  refine birchSwinnertonDyer_curve11a2_of_sha_split fun p hp h7 h8 ↦ ?_
  by_cases hp19 : p = 19
  · subst hp19
    norm_num at h7
  have : NeZero p := ⟨hp.ne_zero⟩
  have h19 : jacobiSym (-19) p ≠ 0 := by
    rw [Ne, jacobiSym.eq_zero_iff_not_coprime, not_not]
    exact (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp19)
  rcases jacobiSym.trichotomy (-19) p with h | h | h
  · exact absurd h h19
  · exact hsha p hp h7 h8 h
  · exact torsionBy_sha_curve11a2_eq_bot_of_inert_three hp (Or.inr (Or.inr h))

end TauTrack.Index11
