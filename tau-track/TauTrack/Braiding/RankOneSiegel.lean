module

public import TauTrack.Braiding.RankOne
public import TauTrack.Siegel.PlusSpaceLevelRank

/-!
# Shimura's Gauss sum is the central charge of `⟨2N⟩` (S76)

The plus-space files (`Siegel/PlusSpaceLevelRank.lean`, `Siegel/PlusSpaceLevelImage.lean`) use
the quadratic Gauss sum `gauss4N N 1 = ∑_{μ mod 2N} e(μ²/4N)` and evaluate it as `(1 + i)√N`
from Shimura's theta multiplier (`gauss4N_one`). Here the same sum is the Gauss sum of the
discriminant form of the rank-one lattice `⟨2N⟩` (`gauss4N_one_eq_gaussSum`), so its phase
`e(1/8)` is the central charge `1` of that form (`gauss4N_one_eq_signature`), and the value
`(1 + i)√N` also follows from Milgram's formula in TauCeti (`gauss4N_one_of_milgram`). It is the
Gauss sum of the braiding `rankOneBraiding` (`rankOneBraiding_gaussSum_eq_gauss4N`).

TauCeti evaluates the same sum by the theta route of Landsberg and Schaar
(`TauCeti.sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul`, at our pin since 2 Dec 2026), and
that evaluation is the base case of its proof of Milgram's formula.
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti TauTrack.Siegel.PlusSpace

variable (N : ℕ) [NeZero N]

/-- **Shimura's Gauss sum is the Gauss sum of `⟨2N⟩`.** -/
theorem gauss4N_one_eq_gaussSum : gauss4N N 1 = (rankOneModule N).gaussSum := by
  rw [rankOneModule_gaussSum_eq_sum, gauss4N]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [phase4N]
  push_cast
  ring_nf

/-- **The eighth root of unity in the plus-space multiplier is the central charge of `⟨2N⟩`:**
`∑_{μ mod 2N} e(μ²/4N) = √(2N) · e(1/8)`. -/
theorem gauss4N_one_eq_signature :
    gauss4N N 1 = √(2 * N : ℝ) * expCircle (ZMod.toRatAddCircle 8 1) :=
  (gauss4N_one_eq_gaussSum N).trans (rankOneModule_gaussSum_eq_signature N)

/-- `gauss4N_one` again, from Milgram's formula for `⟨2N⟩` instead of Shimura's multiplier. -/
theorem gauss4N_one_of_milgram : gauss4N N 1 = (1 + Complex.I) * √(N : ℝ) :=
  (gauss4N_one_eq_gaussSum N).trans (rankOneModule_gaussSum_eq N)

/-- **The plus-space Gauss sum is the Gauss sum of the braiding of `⟨2N⟩`.** -/
theorem rankOneBraiding_gaussSum_eq_gauss4N : (rankOneBraiding N).gaussSum = gauss4N N 1 :=
  (rankOneBraiding_gaussSum N).trans (gauss4N_one_eq_gaussSum N).symm

end TauTrack.Braiding
