import TauTrack.GaloisSelmer.Herbrand

/-!
# The Stickelberger scalar of `ω⁶⁷⁹` modulo 691 vanishes (S74 §3m)

§3g kills the `ω^j`-part of `Cl(ℚ(μ_ℓ))` when the Stickelberger scalar
`∑_a ⌊2a/ℓ⌋ ω^{−j}(a)` is nonzero mod `ℓ` (`eq_zero_of_stickelbergerScalar_ne_zero`, `b = 2`). For
`ℓ = 691` and `ω^{679} = ω⁻¹¹` it is zero, as `691 ∣ B₁₂` requires: Herbrand's route is closed
here, and `Δ` supplies the class instead (`RibetDelta.lean`). Checked by the kernel; about three
minutes, so it lives in its own file.
-/

namespace TauTrack.GaloisSelmer

/-- **The Stickelberger scalar of `ω⁶⁷⁹` at `b = 2` vanishes modulo 691.** -/
theorem stickelbergerScalar_sixNineOne_sixSevenNine :
    ∑ a : (ZMod 691)ˣ, ((2 * (a : ZMod 691).val / 691 : ℕ) : ZMod 691) *
      ((a ^ 679)⁻¹ : (ZMod 691)ˣ) = 0 := by
  decide +kernel

end TauTrack.GaloisSelmer
