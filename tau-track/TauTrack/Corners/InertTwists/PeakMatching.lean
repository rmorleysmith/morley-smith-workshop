/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceTower
public import TauTrack.Corners.InertTwists.ChainMatching

/-!
# Recovering the derivative inputs from a trace and an odd lower bound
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

open TauTrack.GrossZagier.SiegelMetaplecticBSD TauTrack.BSDBridge

/-- For a given trace test the odd bound and the original chain
certificate are equivalent. The case m = 0 uses truncated subtraction. -/
theorem chain_iff_trace_lower (h : LocalFamily q W A) (h2 : p ≠ 2) :
    ChainInput N q E W p m ↔ TraceWitness N q E W (p^(m+1)) ∧
      p^(2*m-1) ∣ selmerSize W (p^m) := by
  refine ⟨fun c => ⟨c.trace,(pow_dvd_pow p (Nat.sub_le _ _)).trans (c.lower h)⟩,?_⟩
  rintro ⟨hw,lower⟩
  cases hw with
  | @mk K _ _ _ _ hK hd D hc hu ht =>
    let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
    exact .mk D hc hu σ h2 (h.image p h2)
      (D.tower_from_trace hc σ h2 (h.image p h2) h hu ht lower).2.2

theorem SingletonInput.chain (s : SingletonInput N q E W p m) (h : LocalFamily q W A)
    (h2 : p ≠ 2) : ChainInput N q E W p m :=
  (chain_iff_trace_lower h h2).mpr ⟨s.trace,(pow_dvd_pow p (Nat.sub_le _ _)).trans (s.lower h)⟩

/-- A separate trace relation is still required. -/
theorem LocalFamily.strong_iff_chains (h : LocalFamily q W A)
    (hr : 2*(A/2) ∈ traceLattice N q E W) :
    FormalConjectures.StrongBSD W.toAffine ↔
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ∣ (A/2).natAbs →
        ChainInput N q E W p ((A/2).natAbs.factorization p) := by
  rw [h.linear_lower hr]
  constructor
  · intro lower p hp h2 hd
    exact (chain_iff_trace_lower h h2).mpr
      ⟨h.gross_witness hr h2,(pow_dvd_pow p (Nat.sub_le _ _)).trans (lower p hp.out h2 hd)⟩
  intro chains p hp h2 hd
  let : Fact p.Prime := ⟨hp⟩
  exact (chains p h2 hd).lower h

theorem LocalFamily.matches_iff_odd_lower (h : LocalFamily q W A)
    (hr : 2*(A/2) ∈ traceLattice N q E W) (d : SiegelMetaplecticBSDDatum W) :
    d.MatchesTateBSD ↔ ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (A/2).natAbs →
      p^(2*(A/2).natAbs.factorization p-1) ∣ selmerSize W (p^(A/2).natAbs.factorization p) := by
  rw [matches_iff_strong,h.strong_iff_chains hr]
  constructor
  · intro chains p hp h2 hd
    let : Fact p.Prime := ⟨hp⟩
    exact ((chain_iff_trace_lower h h2).mp (chains p h2 hd)).2
  intro lower p hp h2 hd
  exact (chain_iff_trace_lower h h2).mpr ⟨h.gross_witness hr h2,lower p hp.out h2 hd⟩

end TauTrack.Corners.InertTwists
