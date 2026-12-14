import TauTrack.GrossZagier.SiegelMetaplecticBSD
import TauTrack.BSDLadder.Rank37bValue

/-!
# The curve 37b1 attached to its Siegel–Metaplectic package

`SiegelMetaplecticBSD.lean` carries the rank-zero package `siegelMetaplecticBSD_37b1` of the
newform `cusp37b` of level 37, which speaks of the form only. With the modularity of the curve
`E : y² + y = x³ + x² − 23x − 50` (37b1; `EichlerShimura37b.modularity_37b1`) and the positivity
of the central value (`Rank37bValue.L_cusp37b_one_re_pos`), the curve itself is attached to it,
in the way `datum11a1`, `datum32a2` and `datum37a1` attach 11a1, 32a2 and 37a1.

## Main results (no hypothesis)

* `datum37b1 : SiegelMetaplecticBSDDatum E37bQ`: level 37, form `cusp37b`, `r_aut = 0`,
  `Q_aut = L(f_b, 1) > 0`, tower witness `siegelMetaplecticBSD_37b1`.
* `continuation_E37bQ_one`: **every continuation of `L(E, s)` to an open set containing `1`
  takes at `s = 1` the value `L(f_b, 1)`, which is real and positive**; in particular
  `analyticOrderAt_E37bQ`: its order of vanishing at `s = 1` is `0`.
* `matchesTateBSD_37b1_iff`: `datum37b1.MatchesTateBSD ↔ (E.BirchSwinnertonDyer ∧ Finite Ш(E))`
  (the general bridge of `SiegelMetaplecticBSD.lean`).

The arithmetic side of 37b1 (`rank E(ℚ) = 0`, by descent) is not in this file.
-/

open Complex Filter Topology
open UpperHalfPlane hiding I
open TauCeti

noncomputable section

namespace TauTrack.GrossZagier.SiegelMetaplecticBSD

open TauTrack.S52 TauTrack.BSDLadder.EichlerShimura37b TauTrack.BSDLadder.Rank37b
open TauTrack.GrossZagier.GrossDefiniteFormula

/-- **Unconditional `SiegelMetaplecticBSDDatum` for 37b1** (`y² + y = x³ + x² − 23x − 50`). -/
def datum37b1 : SiegelMetaplecticBSDDatum E37bQ where
  N := 37
  neZero_N := inferInstance
  f := cusp37b
  modularity := modularity_37b1
  r_aut := 0
  Q_aut := (ModularForm.L two_pos cusp37b 1).re
  Q_aut_pos := L_cusp37b_one_re_pos
  analyticOrderAt_eq := by
    rw [Nat.cast_zero,
      ((CuspForm.differentiable_L two_pos cusp37b).analyticAt 1).analyticOrderAt_eq_zero]
    exact L_cusp37b_one_ne_zero
  leadingCoeff_eq := by
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact L_cusp37b_one_eq_re
  towerWitness := siegelMetaplecticBSD_37b1

theorem datum37b1_Q_aut : datum37b1.Q_aut = (ModularForm.L two_pos cusp37b 1).re := rfl

/-- **The central value of `L(E, s)` for 37b1**: every continuation `F` of `L(E, s)` to an open
set containing `1` has `F(1) = L(f_b, 1)`, a positive real number. -/
theorem continuation_E37bQ_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37bQ.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ModularForm.L two_pos cusp37b 1 ∧ F 1 = ((datum37b1.Q_aut : ℝ) : ℂ) ∧
      0 < datum37b1.Q_aut := by
  have h := eq_L_cusp37b_one hF h₁
  exact ⟨h, by rw [h, datum37b1_Q_aut]; exact L_cusp37b_one_eq_re, datum37b1.Q_aut_pos⟩

/-- **`L(E, s)` for 37b1 does not vanish at `s = 1`**: the order of vanishing of every
continuation is `0`. -/
theorem analyticOrderAt_E37bQ {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37bQ.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = 0 := by
  rw [analyticOrderAt_congr (datum37b1.eventuallyEq_L_at_one hF h₁)]
  exact_mod_cast datum37b1.analyticOrderAt_eq

/-- For 37b1, matching the datum to Tate's invariants is the Birch–Swinnerton-Dyer statement
together with the finiteness of `Ш`. -/
theorem matchesTateBSD_37b1_iff :
    datum37b1.MatchesTateBSD ↔ (E37bQ.BirchSwinnertonDyer ∧ Finite E37bQ.sha) :=
  datum37b1.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha

end TauTrack.GrossZagier.SiegelMetaplecticBSD
