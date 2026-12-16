import TauTrack.MassFormula.UniformComplete
import TauTrack.MassFormula.Level11
import TauTrack.MassFormula.Level17
import TauTrack.MassFormula.Level19
import TauTrack.MassFormula.Level43
import TauTrack.MassFormula.Level53
import TauTrack.MassFormula.Level61
import TauTrack.MassFormula.Level67
import TauTrack.MassFormula.Level73
import TauTrack.MassFormula.Level89
import TauTrack.MassFormula.Level109
import TauTrack.MassFormula.Level113
import TauTrack.MassFormula.Level163
import TauTrack.MassFormula.Level197

/-!
# The thirteen levels from the uniform theorem

`Complete{p}.lean` proves `complete{p}_unconditional` for `p = 11, 17, 19, 43, 53, 61, 67, 73, 89,
109, 113, 163, 197` from per-level residue data and witnesses (`Wit{p}_*.lean`). Here the same
statements, `complete{p}_uniform`, follow from `ClassList.complete_unconditional`
(`UniformComplete.lean`) applied to the class lists `classList{p}` of `Level{p}.lean`, with no
per-level local data.

Classical (recalled): M. Eichler (1955); A. Pizer (1980); J. Voight, *Quaternion Algebras*, ch. 25
and 42. No novelty is claimed.
-/

namespace TauTrack.MassFormula

open TauTrack.TernarySplit

/-- **Eichler's mass formula and the class number at level 11**, from the uniform theorem. -/
theorem Level11.complete11_uniform :
    Nat.card (LeftClass (Q11.order11 0)) = 2 ∧
      ∑ᶠ c : LeftClass (Q11.order11 0), (1 : ℚ) / c.unitCount =
        ((11 : ℕ) - 1 : ℚ) / 24 :=
  Level11.classList11.complete_unconditional

/-- **Eichler's mass formula and the class number at level 17**, from the uniform theorem. -/
theorem Level17.complete17_uniform :
    Nat.card (LeftClass (Q17.order17 0)) = 2 ∧
      ∑ᶠ c : LeftClass (Q17.order17 0), (1 : ℚ) / c.unitCount =
        ((17 : ℕ) - 1 : ℚ) / 24 :=
  Level17.classList17.complete_unconditional

/-- **Eichler's mass formula and the class number at level 19**, from the uniform theorem. -/
theorem Level19.complete19_uniform :
    Nat.card (LeftClass (Q19.order19 0)) = 2 ∧
      ∑ᶠ c : LeftClass (Q19.order19 0), (1 : ℚ) / c.unitCount =
        ((19 : ℕ) - 1 : ℚ) / 24 :=
  Level19.classList19.complete_unconditional

/-- **Eichler's mass formula and the class number at level 43**, from the uniform theorem. -/
theorem Level43.complete43_uniform :
    Nat.card (LeftClass (Q43.order43 0)) = 4 ∧
      ∑ᶠ c : LeftClass (Q43.order43 0), (1 : ℚ) / c.unitCount =
        ((43 : ℕ) - 1 : ℚ) / 24 :=
  Level43.classList43.complete_unconditional

/-- **Eichler's mass formula and the class number at level 53**, from the uniform theorem. -/
theorem Level53.complete53_uniform :
    Nat.card (LeftClass (Q53.order53 0)) = 5 ∧
      ∑ᶠ c : LeftClass (Q53.order53 0), (1 : ℚ) / c.unitCount =
        ((53 : ℕ) - 1 : ℚ) / 24 :=
  Level53.classList53.complete_unconditional

/-- **Eichler's mass formula and the class number at level 61**, from the uniform theorem. -/
theorem Level61.complete61_uniform :
    Nat.card (LeftClass (Q61.order61 0)) = 5 ∧
      ∑ᶠ c : LeftClass (Q61.order61 0), (1 : ℚ) / c.unitCount =
        ((61 : ℕ) - 1 : ℚ) / 24 :=
  Level61.classList61.complete_unconditional

/-- **Eichler's mass formula and the class number at level 67**, from the uniform theorem. -/
theorem Level67.complete67_uniform :
    Nat.card (LeftClass (Q67.order67 0)) = 6 ∧
      ∑ᶠ c : LeftClass (Q67.order67 0), (1 : ℚ) / c.unitCount =
        ((67 : ℕ) - 1 : ℚ) / 24 :=
  Level67.classList67.complete_unconditional

/-- **Eichler's mass formula and the class number at level 73**, from the uniform theorem. -/
theorem Level73.complete73_uniform :
    Nat.card (LeftClass (Q73.order73 0)) = 6 ∧
      ∑ᶠ c : LeftClass (Q73.order73 0), (1 : ℚ) / c.unitCount =
        ((73 : ℕ) - 1 : ℚ) / 24 :=
  Level73.classList73.complete_unconditional

/-- **Eichler's mass formula and the class number at level 89**, from the uniform theorem. -/
theorem Level89.complete89_uniform :
    Nat.card (LeftClass (Q89.order89 0)) = 8 ∧
      ∑ᶠ c : LeftClass (Q89.order89 0), (1 : ℚ) / c.unitCount =
        ((89 : ℕ) - 1 : ℚ) / 24 :=
  Level89.classList89.complete_unconditional

/-- **Eichler's mass formula and the class number at level 109**, from the uniform theorem. -/
theorem Level109.complete109_uniform :
    Nat.card (LeftClass (Q109.order109 0)) = 9 ∧
      ∑ᶠ c : LeftClass (Q109.order109 0), (1 : ℚ) / c.unitCount =
        ((109 : ℕ) - 1 : ℚ) / 24 :=
  Level109.classList109.complete_unconditional

/-- **Eichler's mass formula and the class number at level 113**, from the uniform theorem. -/
theorem Level113.complete113_uniform :
    Nat.card (LeftClass (Q113.order113 0)) = 10 ∧
      ∑ᶠ c : LeftClass (Q113.order113 0), (1 : ℚ) / c.unitCount =
        ((113 : ℕ) - 1 : ℚ) / 24 :=
  Level113.classList113.complete_unconditional

/-- **Eichler's mass formula and the class number at level 163**, from the uniform theorem. -/
theorem Level163.complete163_uniform :
    Nat.card (LeftClass (Q163.order163 0)) = 14 ∧
      ∑ᶠ c : LeftClass (Q163.order163 0), (1 : ℚ) / c.unitCount =
        ((163 : ℕ) - 1 : ℚ) / 24 :=
  Level163.classList163.complete_unconditional

/-- **Eichler's mass formula and the class number at level 197**, from the uniform theorem. -/
theorem Level197.complete197_uniform :
    Nat.card (LeftClass (Q197.order197 0)) = 17 ∧
      ∑ᶠ c : LeftClass (Q197.order197 0), (1 : ℚ) / c.unitCount =
        ((197 : ℕ) - 1 : ℚ) / 24 :=
  Level197.classList197.complete_unconditional

end TauTrack.MassFormula
