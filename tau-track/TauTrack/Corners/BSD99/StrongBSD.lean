import TauTrack.Corners.BSD99.ShaTwo
import TauTrack.Corners.BSD99.CentralValue
import TauTrack.Corners.BSD99.Invariants
import TauTrack.GenusOneBSD.CentralValuePeriod
import TauTrack.BSDBridge.Main
import TauTrack.Index11.ShaTrivial
import TauTrack.Unramified.H1Torsion

/-!
# The Birch–Swinnerton-Dyer formula for `E₉₉ = 11a3 ⊗ χ₋₃`

Every term of the rank-zero formula `L(E, 1)/Ω(E) = #Ш(E) · ∏ c_p / #E(ℚ)_tors²` is now computed
for `E₉₉ : y² − 3y = x³ + 3x² − 9` except `#Ш`:

* `rank E₉₉(ℚ) = 0` (`Twists.Descent99.finrank_point_E99`, the 2-descent);
* `L(E₉₉, 1) = Ω(E₉₉)` for every continuation (`continuation_one_eq_minimalRealPeriod`, from the
  corner amplitude `m₁₁(−3) = −2`);
* `∏ c_p = 1` and `E₉₉(ℚ)_tors = 0` (`tamagawaProduct_E99`, `card_torsion_E99`);
* `Ш(E₉₉)[2] = 0` (`sha_torsionBy_two_E99`).

Hence:

* `birchSwinnertonDyer_E99_iff`: TauCeti's `E₉₉.BirchSwinnertonDyer` holds if and only if
  `#Ш(E₉₉) = 1` whenever `Ш(E₉₉)` is finite;
* `strongBSD_E99_iff_sha_eq_bot`: **`FormalConjectures.StrongBSD` for `E₉₉` is equivalent to
  `Ш(E₉₉) = 0`**;
* `strongBSD_E99_iff_odd`: **`FormalConjectures.StrongBSD` for `E₉₉` is equivalent to
  `Ш(E₉₉)[p] = 0` for every odd prime `p`.**

The analytic order of Ш predicted by the formula is `#Ш_an = L(E, 1)/Ω(E) = 1`. The vanishing of
`Ш(E₉₉)[p]` for odd `p` is a theorem of Kolyvagin (*Euler systems*, 1990) applied to a Heegner
point of `E₉₉` over an imaginary quadratic field in which 3 and 11 split, such as `ℚ(√−2)`,
together with Gross–Zagier (1986) for its nontriviality; its formal proof here would need a
Heegner system of level 99 (`docs/CORNERS-BSD99.md`).
-/

open WeierstrassCurve TauCeti
open TauTrack.BSDBridge (FormalConjectures.StrongBSD)

namespace TauTrack.Corners.BSD99

open TauTrack.Corners.Twists.Twist99

/-- `L(E₉₉, 1) = Ω(E₉₉)/1`, in the form of the rank-zero assembly. -/
theorem continuation_one_eq_div_one ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E99.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((E99.minimalRealPeriod / ((1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [continuation_one_eq_minimalRealPeriod hF h₁, Nat.cast_one, div_one]

/-- **The exact rank-zero BSD formula for `E₉₉` reduces to `#Ш = 1`.** -/
theorem birchSwinnertonDyer_E99_iff :
    E99.BirchSwinnertonDyer ↔ (Finite E99.sha → Nat.card E99.sha = 1) :=
  TauTrack.GenusOneBSD.birchSwinnertonDyer_iff_of_rank_zero E99 one_pos
    TauTrack.Corners.Twists.Descent99.finrank_point_E99
    card_torsion_E99 tamagawaProduct_E99
    exists_isContinuationOn_univ_E99 continuation_one_eq_div_one

/-- **Strong BSD for `E₉₉` is equivalent to `Ш(E₉₉) = 0`.** -/
theorem strongBSD_E99_iff_sha_eq_bot :
    FormalConjectures.StrongBSD E99.toAffine ↔ E99.sha = ⊥ := by
  rw [TauTrack.BSDBridge.strongBSD_iff_birchSwinnertonDyer_and_finite_sha E99
    exists_isContinuationOn_univ_E99, birchSwinnertonDyer_E99_iff]
  constructor
  · rintro ⟨h, hfin⟩
    exact AddSubgroup.eq_bot_of_card_eq _ (h hfin)
  · intro h
    have hfin : Finite E99.sha := by
      rw [h]
      infer_instance
    exact ⟨fun _ ↦ by rw [h]; exact AddSubgroup.card_bot, hfin⟩

/-- **Strong BSD for `E₉₉` is equivalent to `Ш(E₉₉)[p] = 0` for every odd prime `p`**: the
2-part vanishes by the 2-descent (`sha_torsionBy_two_E99`). -/
theorem strongBSD_E99_iff_odd :
    FormalConjectures.StrongBSD E99.toAffine ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → AddSubgroup.torsionBy E99.sha p = ⊥ := by
  rw [strongBSD_E99_iff_sha_eq_bot]
  constructor
  · intro h p _ _
    have : Subsingleton E99.sha := by
      rw [h]
      infer_instance
    exact Subsingleton.elim _ _
  · intro h
    refine TauTrack.Index11.eq_bot_of_torsionBy_prime_eq_bot
      (TauTrack.Unramified.isAddTorsion_H1 (AbsoluteGaloisGroup ℚ) E99.PointCoeff) E99.sha
      fun p hp ↦ ?_
    rcases eq_or_ne p 2 with rfl | hp2
    · exact sha_torsionBy_two_E99
    · exact h p hp hp2

end TauTrack.Corners.BSD99
