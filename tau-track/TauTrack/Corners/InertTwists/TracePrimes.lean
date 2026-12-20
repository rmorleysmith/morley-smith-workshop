/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.GrossComparison

/-!
# The remaining primes after one nonzero trace coordinate

An odd prime needs another point only if the initial coordinate has
strictly larger valuation than the half-amplitude. The witnessing
auxiliary fields can be different at different primes.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

inductive TraceWitness (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] (m : ℕ) : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (hdiv : ∀ Q, m • Q ≠ D.basePoint) : TraceWitness N q E W m

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}

theorem LocalFamily.witness_iff (h : LocalFamily q W A)
    {m : ℕ} (hm : Odd m) {d : ℤ} (hd : AddSubgroup.zmultiples d = traceLattice N q E W) :
    TraceWitness N q E W m ↔ ¬ m ∣ d.natAbs := by
  rw [← Int.natCast_dvd]
  constructor
  · rintro ⟨D, hc, hu, hn⟩ hm'
    have hv : ∃ P, (m : ℤ) • P = D.basePoint := by
      apply (h.odd_division (by assumption) (by simpa using hm : Odd (m : ℤ).natAbs) _).mpr
      intro φ
      have he : φ D.basePoint ∈ traceLattice N q E W :=
        AddSubgroup.subset_closure (TraceCoordinate.mk D hc hu φ)
      rw [← hd, Int.mem_zmultiples_iff] at he
      exact hm'.trans he
    obtain ⟨P,hP⟩ := hv
    rw [Nat.cast_smul_eq_nsmul] at hP
    exact hn P hP
  · intro hn
    by_contra hw
    apply hn
    suffices hle : traceLattice N q E W ≤ AddSubgroup.zmultiples (m : ℤ) by
      rw [← hd, AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff] at hle
      exact hle
    rw [traceLattice, AddSubgroup.closure_le]
    intro x hx
    change TraceCoordinate N q E W x at hx
    cases hx with
    | mk D hc hu φ =>
      have he : ∃ Q, m • Q = D.basePoint := by
        by_contra! ha
        exact hw (.mk D hc hu ha)
      obtain ⟨Q,hQ⟩ := he
      apply Int.mem_zmultiples_iff.mpr
      rw [← hQ, map_nsmul, nsmul_eq_mul]
      exact dvd_mul_right _ _

theorem LocalFamily.finite_trace_test (h : LocalFamily q W A) {b : ℤ}
    (hb : b ∈ traceLattice N q E W) (hn : b ≠ 0) :
    (∃ k : ℕ, (2 : ℤ)^k * (A/2) ∈ traceLattice N q E W) ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → testOrder (A/2).natAbs p ∣ b.natAbs →
        TraceWitness N q E W (testOrder (A/2).natAbs p) := by
  obtain ⟨d,hd⟩ := subgroup_generator (traceLattice N q E W)
  have hb' := hb
  rw [← hd, Int.mem_zmultiples_iff, ← Int.natAbs_dvd_natAbs] at hb'
  have h0 := Int.natAbs_ne_zero.mpr hn
  have hd0 : d.natAbs ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hb'
    exact h0 hb'
  have ha : (A/2).natAbs ≠ 0 := by have := h.mod_four; omega
  have hv (k p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
      ((2 : ℤ)^k * (A/2)).natAbs.factorization p = (A/2).natAbs.factorization p := by
    have he : ¬ p ∣ 2 := fun hc => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hc)
    rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl,
      Nat.factorization_mul (pow_ne_zero k two_ne_zero) ha, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_of_dvd_pow he), zero_add]
  have hpos (k : ℕ) : ((2 : ℤ)^k * (A/2)).natAbs ≠ 0 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) ha
  constructor
  · rintro ⟨k,hk⟩ p hp h2 _
    rw [← hd, Int.mem_zmultiples_iff, ← Int.natAbs_dvd_natAbs] at hk
    have hl := (Nat.factorization_prime_le_iff_dvd hd0 (hpos k)).mpr hk p hp
    rw [hv k p hp h2] at hl
    apply (h.witness_iff (show Odd (testOrder (A/2).natAbs p) from (hp.odd_of_ne_two h2).pow) hd).mpr
    rw [testOrder, hp.pow_dvd_iff_le_factorization hd0]
    omega
  · intro hw
    refine ⟨b.natAbs.factorization 2, ?_⟩
    rw [← hd, Int.mem_zmultiples_iff, ← Int.natAbs_dvd_natAbs,
      ← Nat.factorization_prime_le_iff_dvd hd0 (hpos _)]
    intro p hp
    by_cases h2 : p = 2
    · subst p
      rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl,
        Nat.factorization_mul (pow_ne_zero _ two_ne_zero) ha, Finsupp.add_apply,
        Nat.factorization_pow_self hp]
      exact le_trans ((Nat.factorization_prime_le_iff_dvd hd0 h0).mpr hb' 2 hp)
        (Nat.le_add_right _ _)
    rw [hv _ p hp h2]
    by_contra! hl
    have ht : testOrder (A/2).natAbs p ∣ d.natAbs :=
      (hp.pow_dvd_iff_le_factorization hd0).mpr hl
    exact (h.witness_iff (show Odd (testOrder (A/2).natAbs p) from (hp.odd_of_ne_two h2).pow)
      hd).mp (hw p hp h2 (ht.trans hb')) ht

/-- A positive normalized height gives the finite list. At a prime on
the list the witness may come from another auxiliary field. -/
theorem GrossCentral.test_from_height (h : GrossCentral q W A)
    {F : ℂ → ℂ} (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ)
    {x : ℝ} (hx : TraceHeight N q E W x) (hp : 0 < x) :
    ∃ b : ℤ, x = (b : ℝ)^2 ∧ b ≠ 0 ∧
      ((∃ k : ℕ, (4 : ℝ)^k * centralRatio W F ∈ heightLattice N q E W) ↔
        ∀ p : ℕ, p.Prime → p ≠ 2 → testOrder (A/2).natAbs p ∣ b.natAbs →
          TraceWitness N q E W (testOrder (A/2).natAbs p)) := by
  cases hx with
  | mk D hc hu =>
    obtain ⟨φ,he,-⟩ := D.height_index h.toLocalFamily hc hu
    have hn : φ D.basePoint ≠ 0 := by
      intro hz
      simp [he, hz] at hp
    have hb : φ D.basePoint ∈ traceLattice N q E W :=
      AddSubgroup.subset_closure (TraceCoordinate.mk D hc hu φ)
    refine ⟨_,he,hn,?_⟩
    rw [← h.toLocalFamily.finite_trace_test hb hn]
    exact exists_congr fun k => h.compare_lattices hF k

end TauTrack.Corners.InertTwists
