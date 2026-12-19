/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteBridge

/-!
# One digit beyond the root valuation suffices

For a root of valuation m at precision k > m, rigidity bounds the mass by m.
Every strict step of an even filtration spends at least two units of length.
Consequently the group stabilizes by the mass, and descent to the twist
identifies the full primary component. Only one realization is used.
-/

open NumberField WeierstrassCurve TauCeti TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open TauTrack.GrossZagier.SiegelMetaplecticBSD TauTrack.BSDBridge
open scoped NumberField Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

open Bipartite

variable {p k m j : ℕ}

/-- A single stationary step forces all later torsion subgroups to coincide. -/
theorem stationary {G : Type*} [AddCommGroup G]
    (h : ∀ x : G, p^(j+1) • x = 0 → p^j • x = 0)
    (x : G) (hx : p^k • x = 0) : p^j • x = 0 := by
  induction k generalizing x with
  | zero => simp only [pow_zero, one_smul] at hx; rw [hx, smul_zero]
  | succ k ih =>
    apply h
    rw [pow_succ, mul_smul]
    exact ih (p • x) (by rw [← mul_smul, ← pow_succ]; exact hx)

/-- Even jumps alone give the exponent bound, without choosing cyclic factors. -/
theorem PairedJumps.kill [hp : Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G]
    (he : PairedJumps p k G) (hc : Nat.card G = p^(2*m)) (hm : m < k)
    (hk : ∀ x : G, p^k • x = 0) (x : G) : p^m • x = 0 := by
  have cards (i : ℕ) : Nat.card (AddSubgroup.torsionBy G (p^i)) = p^sizeAt p G i :=
    natCard_eq_pow_lenExp (p := p) (N := i) _ fun y ↦
      Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp y.property)
  by_contra hx
  have large (i : ℕ) (hi : i ≤ m+1) : 2*i ≤ sizeAt p G i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hle : AddSubgroup.torsionBy G (p^i) ≤ AddSubgroup.torsionBy G (p^(i+1)) := by
        intro y hy
        change (p : ℤ)^i • y = 0 at hy
        change (p : ℤ)^(i+1) • y = 0
        rw [pow_succ', mul_smul, hy, smul_zero]
      have hlt : sizeAt p G i < sizeAt p G (i+1) := by
        by_contra! hr
        have eq := AddSubgroup.eq_of_le_of_card_ge hle (by
          rw [cards, cards]
          exact Nat.pow_le_pow_right hp.out.pos hr)
        have gap (y : G) (hy : p^(i+1) • y = 0) : p^i • y = 0 := by
          rw [← Nat.cast_pow, ← Nat.cast_pow] at eq
          rw [← AddSubgroup.torsionBy.nsmul_iff, eq, AddSubgroup.torsionBy.nsmul_iff]
          exact hy
        exact hx (addOrderOf_dvd_iff_nsmul_eq_zero.mp
          ((addOrderOf_dvd_of_nsmul_eq_zero (stationary gap x (hk x))).trans
            (pow_dvd_pow _ (by omega))))
      obtain ⟨b,hb⟩ := he i (by omega)
      have := ih (by omega)
      omega
  have small : Nat.card (AddSubgroup.torsionBy G (p^(m+1))) ≤ Nat.card G :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [cards, hc, Nat.pow_le_pow_iff_right hp.out.one_lt] at small
  have := large (m+1) le_rfl
  omega

variable {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
    {N q : ℕ} [hq : Fact q.Prime] {P A : ℤ}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]

namespace Model

variable (M : Model K q N E W A P) {ε : ℕ → ℤ}
    (R : Realization K E N q p k ε P)

include M in
theorem layerEquiv [hp : Fact p.Prime] (h : FamilyData W A) (h2 : p ≠ 2) :
    Nonempty (modified R.L ∅ ≃+ AddSubgroup.torsionBy W.sha (p^k)) := by
  rw [modified_empty]
  let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsAlgClosed.lift
  obtain ⟨g,hg,hgg,hm⟩ := exists_moving σ hq.out.pos M.a M.square
  have ha : M.a^2 = algebraMap ℚ K (M.t^2 - 4*M.n) := by
    rw [M.discr,map_neg,map_natCast,M.square]
  exact ⟨(SelmerTwist.ofRoot σ M.twist M.a ha hm (p^k)).shaLayer M.degree hg hgg h2
    M.root.base.1 (M.root.base.2 p (hp.out.odd_of_ne_two h2)) h.points⟩


include M in
theorem primary [hp : Fact p.Prime] (h : FamilyData W A) (h2 : p ≠ 2)
    (hv : (A/2).natAbs.factorization p < k)
    (he : PairedJumps p k (modified R.L ∅)) (hj : R.D.mass ∅ ≤ j) :
    AddSubgroup.torsionBy W.sha (p^j : ℕ) = AddCommGroup.primaryComponent W.sha p := by
  have hi := R.visible_root M.root (by have := h.mod_four; omega) hv
  have hl := (R.D.visible (hi.trans_lt hv)).1
  have hm : R.D.mass ∅ < k := by omega
  obtain ⟨e⟩ := M.layerEquiv R h h2
  let : Finite (modified R.L ∅) := R.finite ∅
  have hc : Nat.card (modified R.L ∅) = p^(2 * R.D.mass ∅) := by
    rw [modified_empty]
    exact R.quadratic_count he
  have hk (x : modified R.L ∅) : p^k • x = 0 :=
    Subtype.ext (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) x.val)
  have kill (x : W.sha) (hx : p^k • x = 0) : p^(R.D.mass ∅) • x = 0 := by
    let y : AddSubgroup.torsionBy W.sha (p^k) :=
      ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩
    have hz : p^(R.D.mass ∅) • y = 0 := by
      apply e.symm.injective
      rw [map_nsmul, map_zero]
      exact he.kill hc hm hk _
    exact congrArg Subtype.val hz
  have gap (x : W.sha) (hx : p^(R.D.mass ∅ + 1) • x = 0) : p^(R.D.mass ∅) • x = 0 :=
    kill x (addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_of_nsmul_eq_zero hx).trans (pow_dvd_pow _ hm)))
  ext x
  rw [AddSubgroup.torsionBy.nsmul_iff, AddCommGroup.mem_primaryComponent]
  refine ⟨fun hx => ⟨j,hx⟩, ?_⟩
  rintro ⟨r,hr⟩
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_of_nsmul_eq_zero (stationary gap x hr)).trans (pow_dvd_pow _ hj))

include M in
theorem size [hp : Fact p.Prime] (h : FamilyData W A) (h2 : p ≠ 2)
    (hv : (A/2).natAbs.factorization p < k)
    (he : PairedJumps p k (modified R.L ∅)) (hj : R.D.mass ∅ ≤ j) :
    selmerSize W (p^j) = p^(2 * R.D.mass ∅) := by
  have hi := R.visible_root M.root (by have := h.mod_four; omega) hv
  have hl := (R.D.visible (hi.trans_lt hv)).1
  have hc := (M.transport h2 k).trans (R.quadratic_count he)
  rw [← hc, selmerSize_eq h.points (hp.out.odd_of_ne_two h2).pow,
    selmerSize_eq h.points (hp.out.odd_of_ne_two h2).pow, M.primary R h h2 hv he hj,
    M.primary R h h2 hv he (j := k) (by omega)]

include M in
/-- Compute the usual test order from any single visible precision. -/
theorem countAt [hp : Fact p.Prime] (h : FamilyData W A) (h2 : p ≠ 2)
    (hv : (A/2).natAbs.factorization p < k)
    (he : PairedJumps p k (modified R.L ∅)) :
    selmerSize W (testOrder (predicted A) p) * p^(2*R.D.defect) =
      p^(predicted A).factorization p := by
  have hi := R.visible_root M.root (by have := h.mod_four; omega) hv
  have hl := (R.D.visible (hi.trans_lt hv)).1
  unfold testOrder
  rw [predicted_valuation, M.size R h h2 hv he (by omega), ← pow_add]
  congr 1
  omega

/-- A unit on a nonempty even support of the predicted size at precision k. -/
def RaisedAt (m : ℕ) : Prop :=
  ∃ s he hn, s.card = 2*m ∧ IsUnit ((R.forms s he hn).scalar : ZMod (p^k))

include M in
theorem lowerAt [hp : Fact p.Prime] (h : FamilyData W A) (h2 : p ≠ 2)
    (hv : (A/2).natAbs.factorization p < k)
    (he : PairedJumps p k (modified R.L ∅)) (hd : p ∣ (A/2).natAbs) :
    p^(predicted A).factorization p ∣ selmerSize W (testOrder (predicted A) p) ↔
      RaisedAt R ((A/2).natAbs.factorization p) := by
  have hb : A/2 ≠ 0 := by have := h.mod_four; omega
  have hi := R.visible_root M.root hb hv
  have hk := hi.trans_lt hv
  have hn := (hp.out.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hb)).mp hd
  have hw : RaisedAt R ((A/2).natAbs.factorization p) ↔ R.D.Primitive := by
    rw [R.D.bounded_unit hk, hi]
    constructor
    · rintro ⟨s,hs,hne,hc,hu⟩
      exact ⟨s,hc,by rwa [R.gross s hs hne]⟩
    rintro ⟨s,hc,hu⟩
    have hs : Even s.card := by rw [hc]; exact even_two_mul _
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨s,hs,hne,hc,by rwa [← R.gross]⟩
  have hl := (R.D.visible hk).1
  unfold testOrder
  rw [predicted_valuation, M.size R h h2 hv he (by omega),
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt, hw, R.D.primitive_iff hk]
  omega

include M in
/-- At valuation one, even a nonzero residual class on the twist suffices. -/
theorem residualAt [hp : Fact p.Prime] (h : FamilyData W A) (h2 : p ≠ 2)
    (h1 : (A/2).natAbs.factorization p = 1) (hk : 1 < k)
    (he : PairedJumps p k (modified R.L ∅)) :
    RaisedAt R 1 ↔ selmerSize W p ≠ 1 := by
  have hv := h1.trans_lt hk
  have hi := R.visible_root M.root (by have := h.mod_four; omega) hv
  have hl := (R.D.visible (hi.trans_lt hv)).1
  have hd : p ∣ (A/2).natAbs :=
    (hp.out.dvd_iff_one_le_factorization (by
      apply Int.natAbs_ne_zero.mpr
      have := h.mod_four
      omega)).mpr h1.ge
  have hw := M.lowerAt R h h2 hv he hd
  have hs := M.size R h h2 hv he (j := 1) (by omega)
  rw [pow_one] at hs
  rw [testOrder, predicted_valuation, h1, M.size R h h2 hv he (by omega),
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at hw
  rw [← hw, hs, ne_eq, show p^(2 * R.D.mass ∅) = 1 ↔ 2 * R.D.mass ∅ = 0 from
    (Nat.pow_right_injective hp.out.two_le).eq_iff (b := 0)]
  omega

/-- The first precision at which the root is nonzero. -/
def visiblePrecision (A : ℤ) (p : ℕ) := (A/2).natAbs.factorization p + 1

variable {signs : ℕ → ℕ → ℤ}
    (T : ∀ p : ℕ, p.Prime → p ≠ 2 →
      Realization K E N q p (visiblePrecision A p) (signs p) P)

def VisibleUnits : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, ∀ h2 : p ≠ 2, p ∣ (A/2).natAbs →
    RaisedAt (T p hp h2) ((A/2).natAbs.factorization p)

include M in
theorem definite_visible (h : FamilyData W A)
    (he : ∀ p hp h2, PairedJumps p (visiblePrecision A p) (modified (T p hp h2).L ∅)) :
    Finite W.sha ∧ Nat.card W.sha ∣ predicted A ∧
      (FormalConjectures.StrongBSD W.toAffine ↔ VisibleUnits T) := by
  have bound (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
      selmerSize W (testOrder (predicted A) p) ∣ p ^ (predicted A).factorization p := by
    let : Fact p.Prime := ⟨hp⟩
    exact ⟨_,(M.countAt _ h h2 (Nat.lt_succ_self _) (he p hp h2)).symm⟩
  obtain ⟨hf,hu⟩ := h.upper bound
  refine ⟨hf,hu,(h.strong_iff_lower bound).trans ?_⟩
  unfold VisibleUnits
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun h2 => ?_
  let : Fact p.Prime := ⟨hp⟩
  exact forall_congr' fun hd => M.lowerAt _ h h2 (Nat.lt_succ_self _) (he p hp h2) hd

include M in
theorem matches_visible (h : FamilyData W A)
    (he : ∀ p hp h2, PairedJumps p (visiblePrecision A p) (modified (T p hp h2).L ∅))
    (d : SiegelMetaplecticBSDDatum W) : d.MatchesTateBSD ↔ VisibleUnits T :=
  (matches_iff_strong d).trans (M.definite_visible T h he).2.2

end Model
end TauTrack.Corners.InertTwists.Definite
