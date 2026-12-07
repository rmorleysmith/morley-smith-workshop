import TauTrack.S73.LevelTwoTauCetiNewform
import TauTrack.S75.LevelTwoExplicit

/-!
# S73 round 11, continued: the analytic rank of `f₂` is zero

S75 proved `L(f₂, 5) > 0` (`TauTrack.S75.LevelTwoExplicit.L_f2_five_pos`, imported read-only):
`f₂(it) = (Re η(it))⁸ (Re η(2it))⁸ Θ_{D₄}(it) > 0` on the imaginary axis, so the Mellin
transform `L(f₂, x)` is positive for every real `x > 0`. Since `newformF2.toCuspForm = f2₁`
definitionally, TauCeti's `Newform.analyticRank_eq_zero_iff` turns this into analytic rank `0`,
sharpening `even_analyticRank_newformF2`.

This lives in its own file so that `TauTrack.S73.LevelTwoTauCetiNewform` does not import S75:
S75 may import the newform file without an import cycle.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti HeckeRing.GL2

namespace TauTrack.S73.LevelTwo

/-- **`L(f₂, 5) > 0`** for the TauCeti newform, read off S75's `L_f2_five_pos`. -/
theorem L_newformF2_five_pos :
    ∃ r : ℝ, 0 < r ∧ ModularForm.L (by norm_num) newformF2.toCuspForm 5 = r :=
  S75.LevelTwoExplicit.L_f2_five_pos

/-- **The analytic rank of `f₂` is `0`**: `L(f₂, s)` does not vanish at the centre `s = 5`. -/
theorem analyticRank_newformF2_eq_zero : newformF2.analyticRank (by norm_num) = 0 := by
  rw [Newform.analyticRank_eq_zero_iff]
  obtain ⟨r, hr, h⟩ := L_newformF2_five_pos
  rw [show ((10 : ℤ) : ℂ) / 2 = 5 by norm_num, h]
  exact_mod_cast hr.ne'

end TauTrack.S73.LevelTwo
