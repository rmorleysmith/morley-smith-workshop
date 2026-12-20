/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SharpPrimary

/-!
# Divide first, then test at depth one

A lower divisibility at the Gross level already divides every trace
point by the signed half-amplitude. This uses only the inclusion of the
torsion layer in Sha and the square bound for individual coordinates.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}


theorem LocalFamily.trace_le_of_lower (h : LocalFamily q W A)
    (hl : predicted A ∣ selmerSize W (A/2).natAbs) :
    traceLattice N q E W ≤ AddSubgroup.zmultiples (A/2) := by
  have ho : Odd (A/2).natAbs := by rw [Nat.odd_iff]; have := h.mod_four; omega
  rw [selmerSize_eq h.points ho] at hl
  intro b hb
  rw [Int.mem_zmultiples_iff]
  by_cases hz : b = 0
  · exact hz ▸ dvd_zero _
  have hd := hl.trans ((AddSubgroup.card_addSubgroup_dvd_card _).trans
    (h.sha_dvd_coordinate hb hz).2)
  rw [predicted, ← Int.natAbs_pow, ← Int.natAbs_pow, Int.natAbs_dvd_natAbs] at hd
  exact (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  (D : ReadySource hK hd N q E W)

theorem ReadySource.division_of_lower (h : LocalFamily q W A) (hc : D.Complete)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (hl : predicted A ∣ selmerSize W (A/2).natAbs) :
    ∃ P, (A/2) • P = D.basePoint := by
  have ho : Odd (A/2).natAbs := by rw [Nat.odd_iff]; have := h.mod_four; omega
  rw [h.odd_division hK ho]
  intro φ
  exact Int.mem_zmultiples_iff.mp (h.trace_le_of_lower hl
    (AddSubgroup.subset_closure (TraceCoordinate.mk D hc hu φ)))

private theorem excess_iff {a b : ℤ} (ha : a ≠ 0) :
    testOrder a.natAbs p ∣ (a*b).natAbs ↔ p ∣ b.natAbs := by
  by_cases hb : b = 0
  · simp [hb]
  have hn := Int.natAbs_ne_zero.mpr ha
  have hm := Int.natAbs_ne_zero.mpr hb
  rw [testOrder, Int.natAbs_mul, hp.out.pow_dvd_iff_le_factorization (mul_ne_zero hn hm),
    Nat.factorization_mul hn hm, Finsupp.add_apply, add_le_add_iff_left]
  have he : p^1 ∣ b.natAbs ↔ 1 ≤ b.natAbs.factorization p :=
    hp.out.pow_dvd_iff_le_factorization hm
  simpa only [pow_one] using he.symm

omit [Fact q.Prime] [IsGalois ℚ K] [IsTotallyComplex K] in
theorem LocalFamily.normalize_division (h : LocalFamily q W A) (hK : Module.finrank ℚ K = 2)
    (h2 : p ≠ 2) (P : (W⁄K).toAffine.Point) :
    (∃ Q, testOrder (A/2).natAbs p • Q = (A/2) • P) ↔ ∃ Q, p • Q = P := by
  have ho : Odd (testOrder (A/2).natAbs p) := (hp.out.odd_of_ne_two h2).pow
  have hc : Odd p := hp.out.odd_of_ne_two h2
  have ha : A/2 ≠ 0 := by have := h.mod_four; omega
  have he : (∃ Q, (testOrder (A/2).natAbs p : ℤ) • Q = (A/2) • P) ↔
      ∃ Q, (p : ℤ) • Q = P := by
    rw [h.odd_division hK (by simpa using ho), h.odd_division hK (by simpa using hc)]
    refine forall_congr' fun φ => ?_
    rw [map_zsmul, smul_eq_mul, Int.natCast_dvd, Int.natCast_dvd, excess_iff ha]
  simpa using he

end TauTrack.Corners.InertTwists
