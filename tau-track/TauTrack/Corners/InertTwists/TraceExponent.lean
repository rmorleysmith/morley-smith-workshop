/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceStructure

/-!
# The rational Sha exponent divides the trace lattice

A witness bounds the exponent of the whole primary component. Apply
this at one step beyond each valuation of any nonzero coordinate.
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

theorem TraceWitness.kill_primary (hw : TraceWitness N q E W (p^(m+1)))
    (h : LocalFamily q W A) (h2 : p ≠ 2) (x : W.sha) {r : ℕ} (hx : p^r • x = 0) :
    p^m • x = 0 := by
  let n := m+1+r
  let y : AddSubgroup.torsionBy W.sha (p^n) :=
    ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change p^(m+1+r) • x = 0
      rw [pow_add, mul_smul, hx, smul_zero])⟩
  let e := oddSelmerEquiv h.points (show Odd (p^n) from (hp.out.odd_of_ne_two h2).pow)
  obtain ⟨d,hd,_,hk,-⟩ := hw.structure_bound h h2 (show m+1 ≤ n by unfold n; omega)
  have hdy : p^d • y = 0 := by
    apply e.symm.injective
    rw [map_nsmul, hk, map_zero]
  have hdx : p^d • x = 0 := congrArg Subtype.val hdy
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_of_nsmul_eq_zero hdx).trans (pow_dvd_pow _ hd))

theorem LocalFamily.witness_of_coordinate (h : LocalFamily q W A)
    {z : ℤ} (hz : z ∈ traceLattice N q E W) (hz0 : z ≠ 0) (h2 : p ≠ 2) :
    TraceWitness N q E W (p^(z.natAbs.factorization p+1)) := by
  obtain ⟨d,hd⟩ := subgroup_generator (traceLattice N q E W)
  apply (h.witness_iff ((hp.out.odd_of_ne_two h2).pow) hd).mpr
  intro hdv
  rw [← hd, Int.mem_zmultiples_iff, ← Int.natAbs_dvd_natAbs] at hz
  exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.mpr hz0) hp.out (hdv.trans hz)

theorem LocalFamily.exponent_dvd_trace (h : LocalFamily q W A)
    {z : ℤ} (hz : z ∈ traceLattice N q E W) : AddMonoid.exponent W.sha ∣ z.natAbs := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hfin := (h.sha_dvd_coordinate hz hz0).1
  rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
  intro x
  have hx := (sha_torsion W x).addOrderOf_pos.ne'
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ← Nat.factorization_prime_le_iff_dvd hx
    (Int.natAbs_ne_zero.mpr hz0)]
  intro p hp
  by_cases h2 : p = 2
  · subst p
    have ho := Nat.coprime_two_right.mpr (h.odd_of_finite hfin)
    have hn := Nat.prime_two.coprime_iff_not_dvd.mp (ho.symm.of_dvd_right (addOrderOf_dvd_natCard x))
    rw [Nat.factorization_eq_zero_of_not_dvd hn]
    exact Nat.zero_le _
  let : Fact p.Prime := ⟨hp⟩
  have hw := h.witness_of_coordinate hz hz0 h2
  let r := (addOrderOf x).factorization p
  have hdiv : p^r ∣ addOrderOf x := (hp.pow_dvd_iff_le_factorization hx).mpr le_rfl
  let y := (addOrderOf x / p^r) • x
  have hy : addOrderOf y = p^r := addOrderOf_nsmul_addOrderOf_sub hx hdiv
  have hk := hw.kill_primary h h2 y (show p^r • y = 0 by rw [← hy, addOrderOf_nsmul_eq_zero])
  have hdv := addOrderOf_dvd_of_nsmul_eq_zero hk
  rw [hy] at hdv
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdv

theorem TraceResult.odd_exponent (H : TraceResult N q E W A) :
    Odd (AddMonoid.exponent W.sha) := by
  have hd : AddMonoid.exponent W.sha ∣ Nat.card W.sha :=
    AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x =>
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)
  exact Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr
    (H.odd_of_finite H.finite)).of_dvd_left hd)

theorem TraceResult.exponent_dvd_half (H : TraceResult N q E W A)
    {b : ℤ} (hb : 2*b ∈ traceLattice N q E W) : AddMonoid.exponent W.sha ∣ b.natAbs := by
  have hd := H.exponent_dvd_trace hb
  rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at hd
  exact (Nat.coprime_two_right.mpr H.odd_exponent).dvd_of_dvd_mul_left hd

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
    {hK : Module.finrank ℚ K = 2}
    {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W)

/-- The same integer divides the points in all auxiliary fields, including
any choice of half of the trace whenever such a half exists. -/
theorem ReadySource.division_by_exponent (H : TraceResult N q E W A) (hc : D.Complete)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    {P : (W⁄K).toAffine.Point} {k : ℕ} (hP : (2 : ℕ)^k • P = D.basePoint) :
    ∃ Q, AddMonoid.exponent W.sha • Q = P := by
  have ho := H.odd_exponent
  suffices ∃ Q, (AddMonoid.exponent W.sha : ℤ) • Q = P by simpa using this
  rw [H.odd_division hK (by simpa using ho)]
  intro φ
  rw [Int.natCast_dvd]
  apply H.exponent_dvd_half
  apply (H.two_suffices _).mp
  refine ⟨k, ?_⟩
  have he : φ D.basePoint ∈ traceLattice N q E W := by
    exact AddSubgroup.subset_closure (TraceCoordinate.mk D hc hu φ)
  rw [← hP, map_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  exact he

end TauTrack.Corners.InertTwists
