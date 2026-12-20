/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ResidueSource

/-!
# Fresh comparison sites and the trace lattice over finite residue fields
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

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

variable {B : Set (HeightOneSpectrum (𝓞 ℚ))}

/-- At any positive depth we may impose exact comparison at the test
site. Dropping the comparison gives the same arithmetic test. -/
theorem LocalFamily.residue_iff (h : LocalFamily q W A) (h2 : p ≠ 2) (hB : B.Finite) :
    TraceWitness N q E W (p^(m+1)) ↔ ∃ v ∉ B, ResidueSource N q E W p m v := by
  constructor
  · intro hw
    obtain ⟨v,hv,src,-⟩ := hw.with_duality h h2 hB
    exact ⟨v,hv,src⟩
  rintro ⟨v,-,src⟩
  exact src.trace

/-- One finite residue test per excess prime. The choice of source
and auxiliary prime is allowed to vary with p. -/
theorem TraceResult.residue_test (H : TraceResult N q E W A)
    {z : ℤ} (hz : z ∈ traceLattice N q E W) (hn : z ≠ 0) (hB : B.Finite) :
    2*(A/2) ∈ traceLattice N q E W ↔
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → testOrder (A/2).natAbs p ∣ z.natAbs →
        ∃ v ∉ B, ResidueSource N q E W p ((A/2).natAbs.factorization p) v := by
  rw [← H.two_suffices, H.finite_trace_test hz hn]
  constructor
  · intro hw p hp h2 hd
    exact (H.residue_iff h2 hB).mp (hw p hp.out h2 hd)
  intro hw p hp h2 hd
  let : Fact p.Prime := ⟨hp⟩
  exact (H.residue_iff h2 hB).mpr (hw p h2 hd)

/-- No predicted amplitude or primary size enters this supply theorem.
The admissibility depth can be arbitrarily large. The comparison and
relaxed class still have coefficients in W[p]. -/
theorem TraceResult.fresh_comparison (H : TraceResult N q E W A)
    (h2 : p ≠ 2) (n : ℕ) (hB : B.Finite) :
    ∃ m ≥ n, ∃ v ∉ B, ResidueSource N q E W p m v ∧ SiteDuality W p v ∧
      RationalRelaxed W p {v} := by
  obtain ⟨b,ho,hb⟩ := H.odd_coordinate
  have nz : 2*b ≠ 0 := mul_ne_zero (by decide) (by rw [Int.odd_iff] at ho; omega)
  obtain ⟨D,hc,hu,ht⟩ := H.witness_of_coordinate hb nz h2
  let d := (2*b).natAbs.factorization p
  have hw : TraceWitness N q E W (p^(d+n+1)) := by
    refine .mk D hc hu (fun Q e => ?_)
    apply ht (p^n • Q)
    rw [← mul_smul,← pow_add,show d+1+n = d+n+1 by omega]
    exact e
  obtain ⟨v,hv,src,dual⟩ := hw.with_duality H.toLocalFamily h2 hB
  exact ⟨d+n,by omega,v,hv,src,dual,src.residual H.toLocalFamily h2⟩

theorem TraceResult.infinitely_many_comparisons (H : TraceResult N q E W A)
    (h2 : p ≠ 2) (n : ℕ) :
    Set.Infinite {v | SiteDuality W p v ∧ ∃ m ≥ n, ResidueSource N q E W p m v} := by
  intro finite
  obtain ⟨m,hm,v,hv,src,dual,-⟩ := H.fresh_comparison h2 n finite
  exact hv ⟨dual,m,hm,src⟩

end TauTrack.Corners.InertTwists
