/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteBrandt
import TauTrack.Corners.InertTwists.GrossIntegralFamilies
import TauTrack.Corners.InertTwists.BipartiteMatching

/-!
# Fixing the arithmetic meaning of the bipartite coordinates

The bare Layer is equivalent to a paired upper bound. Here the rational
prime, normalized orbit sum, local Selmer condition, class and localization
are specified before applying the numerical theorem. Construction of these
objects at the raised levels remains an arithmetic input.
-/

open NumberField WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
open TauTrack.Corners.ShaAmplitude.Level17 TauTrack.Corners.ShaAmplitude.Level73
open TauTrack.Corners.ShaAmplitude.Level89 TauTrack.Corners.ShaAmplitude.Level113
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

open GrossIntegral Bipartite

/-- Bind the original curve, conductor, ternary count and normalized
class sum together. -/
inductive Root (q : ℕ) [Fact q.Prime] (h4 : q % 4 = 3) :
    ℕ → WeierstrassCurve ℚ → ℤ → ℤ → Prop where
  | at17 (hi : ¬ IsSquare (17 : ZMod q)) :
    Root q h4 17 E17Q (amp17 (-(q : ℤ))) (normalized17 h4 hi)
  | at73 (hi : ¬ IsSquare (73 : ZMod q)) :
    Root q h4 73 E73Q (amp73 (-(q : ℤ))) (normalized73 h4 hi)
  | at89 (hi : ¬ IsSquare (89 : ZMod q)) :
    Root q h4 89 E89Q (amp89 (-(q : ℤ))) (normalized89 h4 hi)
  | at113 (hi : ¬ IsSquare (113 : ZMod q)) :
    Root q h4 113 E113Q (amp113 (-(q : ℤ))) (normalized113 h4 hi)

variable {N q p k : ℕ} {E : WeierstrassCurve ℚ} {A P : ℤ} {ε : ℕ → ℤ}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem Root.normalized [Fact q.Prime] {h4 : q % 4 = 3} (r : Root q h4 N E A P) :
    P = A/2 := by
  cases r with
  | at17 hi => exact normalized17_eq h4 hi
  | at73 hi => exact normalized73_eq h4 hi
  | at89 hi => exact normalized89_eq h4 hi
  | at113 hi => exact normalized113_eq h4 hi

theorem Root.base [Fact q.Prime] {h4 : q % 4 = 3} [E.IsElliptic] (r : Root q h4 N E A P) :
    OddBase E := by
  cases r with
  | at17 => exact oddBase17
  | at73 => exact oddBase73
  | at89 => exact oddBase89
  | at113 => exact oddBase113

/-- One actual class on a free cyclic line of the modified group. Its
coordinate is allowed to vanish. -/
structure OddClass (L : ∀ l : Site E N q p k ε, Lines K l)
    (t : Finset (Site E N q p k ε)) (z : ZMod (p^k)) where
  line : ZMod (p^k) →+ modified L t
  injective : Function.Injective line
  κ : modified L t
  coordinate : κ = line z

/-- Local order on every adjacent edge, reading the genuine cohomology
class at the changed place. The equality is insensitive to units. -/
def Reciprocates {L : ∀ l : Site E N q p k ε, Lines K l}
    {t : Finset (Site E N q p k ε)} {z : ZMod (p^k)} (u : OddClass L t z)
    (v : Finset (Site E N q p k ε) → ZMod (p^k)) : Prop :=
  ∀ l, ordExp p (((E⁄K).torsionRes (localization (L l).w) (p^k)) u.κ.val) =
    ordExp p (v (flipSite t l))

/-- A finite-precision arithmetic realization. Use one choice of sign
per prime and a single family of projectors, independent of the support.
The field and twisting discriminant are linked in the descent theorem. -/
structure Realization (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (E : WeierstrassCurve ℚ) (N q p k : ℕ) (ε : ℕ → ℤ) (P : ℤ) where
  L : ∀ l : Site E N q p k ε, Lines K l
  D : System (Site E N q p k ε) p k
  finite : ∀ s, Finite (modified L s)
  shape : ∀ s, D.col s = columns L s
  initial : D.value ∅ = (P : ZMod (p^k))
  forms : ∀ s : Finset (Site E N q p k ε), Even s.card → s.Nonempty → Raised K s
  gross : ∀ s he hn, D.value s = ((forms s he hn).scalar : ZMod (p^k))
  classes : ∀ t : Finset (Site E N q p k ε), Odd t.card → OddClass L t (D.value t)
  reciprocity : ∀ t ho, Reciprocates (classes t ho) D.value

namespace Realization

variable (R : Realization K E N q p k ε P)

def PrimitiveRaised : Prop := ∃ s he hn, IsUnit ((R.forms s he hn).scalar : ZMod (p^k))

/-- Away from an already primitive root the test must use a genuinely
raised form. -/
theorem primitive_iff (h : ¬ IsUnit (P : ZMod (p^k))) :
    R.D.Primitive ↔ R.PrimitiveRaised := by
  constructor
  · rintro ⟨s,he,hu⟩
    have hn : s.Nonempty := Finset.ne_empty_iff_nonempty.mp (by
      rintro rfl
      rw [R.initial] at hu
      contradiction)
    exact ⟨s,he,hn,by rwa [← R.gross]⟩
  rintro ⟨s,he,hn,hu⟩
  exact ⟨s,he,by rwa [R.gross s he hn]⟩

/-- At a raised even core a single arithmetic unit suffices. The
converse forces a unit at *every* such core, at the same precision. -/
theorem unit_at_core [Fact p.Prime] (hk : 0 < k)
    (s : Finset (Site E N q p k ε)) (he : Even s.card) (hn : s.Nonempty)
    (hc : ∀ j, columns R.L s j = 0) :
    R.D.Primitive ↔ IsUnit ((R.forms s he hn).scalar : ZMod (p^k)) := by
  rw [← R.gross s he hn]
  refine ⟨?_,fun hu => ⟨s,he,hu⟩⟩
  rintro ⟨t,_,ht⟩
  have hm : R.D.mass s = 0 := by simp [System.mass,R.shape,tailLen,hc]
  obtain ⟨δ,_,_,hv⟩ := R.D.rigidity hk
  have hz : R.D.depth t = 0 := (unit_iff _).mp ht
  rw [hv] at hz
  apply (unit_iff _).mpr
  change R.D.depth s = 0
  rw [hv,hm]
  omega

end Realization
end TauTrack.Corners.InertTwists.Definite
