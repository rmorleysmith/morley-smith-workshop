/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteCount
import TauTrack.Corners.InertTwists.GeometricExplicit

/-!
# From the actual quadratic group to the rational twist

The assumptions left on the system are arithmetic realizability and
even jumps at the empty support. The twist transport and the exact
normalization of the initial period are consequences of the models.
-/

open NumberField WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open TauTrack.GrossZagier.SiegelMetaplecticBSD TauTrack.BSDBridge
open scoped NumberField Classical
noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

open Bipartite

variable {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
    {N q p : ℕ} [hq : Fact q.Prime] {P A : ℤ}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]

structure Model (K : Type) [Field K] [NumberField K] (q N : ℕ) [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) (A P : ℤ) where
  h4 : q % 4 = 3
  root : Root q h4 N E A P
  t : ℚ
  n : ℚ
  discr : t^2 - 4*n = -(q:ℚ)
  twist : W = E.quadraticTwistOf t n
  degree : Module.finrank ℚ K = 2
  a : K
  square : a^2 = -(q:K)

namespace Model
variable (M : Model K q N E W A P) {ε : ℕ → ℤ}
    (R : Realization K E N q p (precision A p) ε P)

include M in
theorem transport [Fact p.Prime] (h2 : p ≠ 2) (k : ℕ) :
    selmerSize W (p^k) = Nat.card ((E⁄K).selmerGroup (placeEmb (K := K)) (p^k)) := by
  let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsAlgClosed.lift
  obtain ⟨g,hg,hgg,hm⟩ := exists_moving σ hq.out.pos M.a M.square
  have ha : M.a^2 = algebraMap ℚ K (M.t^2 - 4*M.n) := by
    rw [M.discr,map_neg,map_natCast,M.square]
  exact M.root.base.selmerSize_eq h2 M.degree hg hgg
    (SelmerTwist.ofRoot σ M.twist M.a ha hm _)

include M in
theorem count [Fact p.Prime] (h : FamilyData W A) (h2 : p ≠ 2)
    (he : PairedJumps p (precision A p) (modified R.L ∅)) :
    selmerSize W (testOrder (predicted A) p) * p^(2*R.D.defect) =
      p^(predicted A).factorization p := by
  unfold testOrder
  rw [M.transport h2]
  exact R.exact_count M.root (by have := h.mod_four; omega)
    (by rw [precision,predicted_valuation]; omega) he

/-- A unit at a genuine raised support with precisely the prescribed size. -/
def Witness (R : Realization K E N q p (precision A p) ε P) : Prop :=
  ∃ s he hn, s.card = (predicted A).factorization p ∧
    IsUnit ((R.forms s he hn).scalar : ZMod (p^precision A p))

include M in
theorem lower [hp : Fact p.Prime] (h : FamilyData W A) (h2 : p ≠ 2)
    (he : PairedJumps p (precision A p) (modified R.L ∅)) (hd : p ∣ (A/2).natAbs) :
    p^(predicted A).factorization p ∣ selmerSize W (testOrder (predicted A) p) ↔
      Witness R := by
  have hb : A/2 ≠ 0 := by have := h.mod_four; omega
  have hv : (A/2).natAbs.factorization p < precision A p := by
    rw [precision,predicted_valuation]; omega
  have hi := R.visible_root M.root hb hv
  have hk := hi.trans_lt hv
  have hn := (hp.out.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hb)).mp hd
  have hw : Witness R ↔ R.D.Primitive := by
    rw [R.D.bounded_unit hk,hi,← predicted_valuation]
    constructor
    · rintro ⟨s,hs,hne,hc,hu⟩
      exact ⟨s,hc,by rwa [R.gross s hs hne]⟩
    rintro ⟨s,hc,hu⟩
    have hs : Even s.card := by rw [hc,predicted_valuation]; exact even_two_mul _
    have hne : s.Nonempty := Finset.card_pos.mp (by rw [hc,predicted_valuation]; omega)
    exact ⟨s,hs,hne,hc,by rwa [← R.gross]⟩
  have hm := (R.D.visible hk).1
  unfold testOrder
  rw [M.transport h2, R.quadratic_count he, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt,
    hw,R.D.primitive_iff hk,predicted_valuation]
  omega

variable {signs : ℕ → ℕ → ℤ}
    (T : ∀ p : ℕ, p.Prime → p ≠ 2 → Realization K E N q p (precision A p) (signs p) P)

def RaisedUnits : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, ∀ h2 : p ≠ 2, p ∣ (A/2).natAbs → Witness (T p hp h2)

include M in
theorem definite (h : FamilyData W A)
    (he : ∀ p hp h2, PairedJumps p (precision A p) (modified (T p hp h2).L ∅)) :
    Finite W.sha ∧ Nat.card W.sha ∣ predicted A ∧
      (FormalConjectures.StrongBSD W.toAffine ↔ RaisedUnits T) := by
  have bound (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
      selmerSize W (testOrder (predicted A) p) ∣ p ^ (predicted A).factorization p := by
    let : Fact p.Prime := ⟨hp⟩
    exact ⟨_,(M.count _ h h2 (he p hp h2)).symm⟩
  obtain ⟨hf,hu⟩ := h.upper bound
  refine ⟨hf,hu,(h.strong_iff_lower bound).trans ?_⟩
  unfold RaisedUnits
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun h2 => ?_
  let : Fact p.Prime := ⟨hp⟩
  exact forall_congr' fun hd => M.lower _ h h2 (he p hp h2) hd

include M in
theorem matches_iff (h : FamilyData W A)
    (he : ∀ p hp h2, PairedJumps p (precision A p) (modified (T p hp h2).L ∅))
    (d : SiegelMetaplecticBSDDatum W) : d.MatchesTateBSD ↔ RaisedUnits T :=
  (matches_iff_strong d).trans (M.definite T h he).2.2

end Model
end TauTrack.Corners.InertTwists.Definite
