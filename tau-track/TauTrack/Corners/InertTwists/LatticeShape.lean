/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.OddBSD

/-!
# The half-amplitude index as a group

Logical status (companion to `GrossZagier/SiegelMetaplecticBSD`).
The new predicate uses the integral CM projection onto the primitive
eigenline. Changing that projection can change the quotient. Its square
as an abelian group is a stronger prediction than the order formula
when the index is not squarefree. No implication in the reverse
direction or assertion about the tower witness is made.
-/

@[expose] public section

open TauCeti WeierstrassCurve TauTrack.BSDBridge

namespace TauTrack.Corners.InertTwists

/-- The primitive eigenline modulo the projected CM class. -/
abbrev CornerIndex (A : ℤ) := ℤ ⧸ AddSubgroup.zmultiples (A / 2)

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ}

/-- A candidate group structure, including every prime at once. -/
def FamilyData.LatticeShape (_ : FamilyData W A) : Prop :=
  Nonempty (W.sha ≃+ (CornerIndex A × CornerIndex A))

theorem cornerIndex_card (A : ℤ) : Nat.card (CornerIndex A) = (A / 2).natAbs := by
  exact (Nat.card_congr (Int.quotientZMultiplesEquivZMod (A / 2)).toEquiv).trans
    (Nat.card_zmod _)

theorem FamilyData.LatticeShape.order {h : FamilyData W A} (e : h.LatticeShape) :
    Nat.card W.sha = predicted A := by
  obtain ⟨f⟩ := e
  rw [Nat.card_congr f.toEquiv, Nat.card_prod, cornerIndex_card, predicted, sq]

theorem FamilyData.LatticeShape.strong {h : FamilyData W A} (e : h.LatticeShape) :
    FormalConjectures.StrongBSD W.toAffine :=
  h.strong_iff_card.mpr e.order

end TauTrack.Corners.InertTwists
