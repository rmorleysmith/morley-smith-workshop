/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceDivision
public import TauTrack.Corners.InertTwists.HeightLattice
public import TauTrack.Corners.InertTwists.GrossCentral

/-!
# Comparing the trace heights with the Gross central value

The two inclusions have different content. Strong BSD forces each trace
to be divisible by the signed half-amplitude. Conversely an integral
combination of heights giving the central ratio up to a power of four
delivers the upper bound, leaving only the finite lower Selmer tests.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open WeierstrassCurve.Affine TauTrack.KolyvaginDeep

open TauTrack.GrossZagier.SiegelMetaplecticBSD TauTrack.BSDBridge

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsGalois ℚ K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  {A : ℤ}
  (D : ReadySource hK hd N q E W)
  {F : ℂ → ℂ}

theorem LocalFamily.trace_le_of_strong (h : LocalFamily q W A)
    (hs : FormalConjectures.StrongBSD W.toAffine) :
    traceLattice N q E W ≤ AddSubgroup.zmultiples (A / 2) := by
  intro b hb
  rw [Int.mem_zmultiples_iff]
  by_cases hz : b = 0
  · exact hz ▸ dvd_zero _
  have hdv := (h.sha_dvd_coordinate hb hz).2
  rw [h.strong_iff_card.mp hs, predicted] at hdv
  rw [← Int.natAbs_pow, ← Int.natAbs_pow, Int.natAbs_dvd_natAbs] at hdv
  exact (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdv

theorem ReadySource.division_of_strong (h : LocalFamily q W A) (hc : D.Complete)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (hs : FormalConjectures.StrongBSD W.toAffine) :
    ∃ P, (A / 2) • P = D.basePoint := by
  have ho : Odd (A / 2).natAbs := by rw [Nat.odd_iff]; have := h.mod_four; omega
  rw [h.odd_division hK ho]
  intro φ
  exact Int.mem_zmultiples_iff.mp (h.trace_le_of_strong hs
    (AddSubgroup.subset_closure (TraceCoordinate.mk D hc hu φ)))

theorem ReadySource.gross_division (h : GrossCentral q W A) (hc : D.Complete)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ) :
    (∃ P, (A / 2) • P = D.basePoint) ↔
      ∃ z : ℤ, D.heightRatio = centralRatio W F * (z : ℝ)^2 := by
  rw [h.value hF]
  exact D.height_division h.toLocalFamily hc hu (by rw [Nat.odd_iff]; have := h.mod_four; omega)

theorem GrossCentral.height_le_of_strong (h : GrossCentral q W A)
    (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ)
    (hs : FormalConjectures.StrongBSD W.toAffine) :
    heightLattice N q E W ≤ AddSubgroup.zmultiples (centralRatio W F) := by
  rw [heightLattice, AddSubgroup.closure_le]
  intro x hx
  change TraceHeight N q E W x at hx
  cases hx with
  | mk D hc hu =>
    obtain ⟨z,hz⟩ := (D.gross_division h hc hu hF).mp (D.division_of_strong h.toLocalFamily hc hu hs)
    exact ⟨z^2, by simp [zsmul_eq_mul, hz, mul_comm]⟩

theorem GrossCentral.compare_lattices (h : GrossCentral q W A)
    (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ) (k : ℕ) :
    (4 : ℝ)^k * centralRatio W F ∈ heightLattice N q E W ↔
      (2 : ℤ)^k * (A / 2) ∈ traceLattice N q E W := by
  rw [← h.toLocalFamily.square_iff, h.value hF, Int.cast_mul, mul_pow, Int.cast_pow,
    ← pow_mul, mul_comm k 2, pow_mul]
  norm_num

theorem GrossCentral.near_iff (h : GrossCentral q W A)
    (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ) (k : ℕ) :
    (∃ x ∈ heightLattice N q E W, |x - 4^k * centralRatio W F| < 1) ↔
      (2 : ℤ)^k * (A / 2) ∈ traceLattice N q E W := by
  rw [← h.compare_lattices hF k]
  refine ⟨?_,fun he => ⟨_, he, by simp⟩⟩
  rintro ⟨x,hx,hb⟩
  obtain ⟨d,hd⟩ := subgroup_generator (traceLattice N q E W)
  rw [h.toLocalFamily.height_lattice hd] at hx ⊢
  obtain ⟨n,hn⟩ := hx
  change n • (d : ℝ)^2 = x at hn
  rw [← hn, zsmul_eq_mul, h.value hF] at hb
  have he : |n * d^2 - 4^k * (A / 2)^2| < (1 : ℤ) := by exact_mod_cast hb
  refine ⟨n, ?_⟩
  change n • (d : ℝ)^2 = _
  rw [zsmul_eq_mul, h.value hF]
  exact_mod_cast sub_eq_zero.mp (Int.abs_lt_one_iff.mp he)

theorem GrossCentral.matching_of_heights (h : GrossCentral q W A)
    (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ)
    {k : ℕ} (hrel : (4 : ℝ)^k * centralRatio W F ∈ heightLattice N q E W) :
    Finite W.sha ∧ Nat.card W.sha ∣ predicted A ∧
    ∀ d : SiegelMetaplecticBSDDatum W, d.MatchesTateBSD ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (A / 2).natAbs →
        p ^ (predicted A).factorization p ∣ selmerSize W (testOrder (predicted A) p) := by
  exact h.toLocalFamily.matching_of_relation ((h.compare_lattices hF k).mp hrel)

end TauTrack.Corners.InertTwists
