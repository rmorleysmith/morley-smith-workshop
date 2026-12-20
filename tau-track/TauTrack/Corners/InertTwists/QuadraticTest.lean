/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.QuadraticPeaks
public import TauTrack.Corners.InertTwists.PeakMatching

/-!
# The quadratic test in place of the whole derivative chain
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

open private natCard_dvd_of_injective_hom from TauTrack.Corners.InertTwists.TraceStructure

/-- The quadratic lower bound forces the missing divisibility of the trace. -/
theorem ReadySource.depth_of_quadratic {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] {hK : Module.finrank ℚ K = 2}
    {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K) (h2 : p ≠ 2)
    (lower : p^(2*m-1) ∣ Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))) :
    ∃ Q, p^m • Q = D.basePoint := by
  cases m with
  | zero => exact ⟨D.basePoint,by simp⟩
  | succ k =>
    by_contra! ht
    let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
    have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
    have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
    obtain ⟨-,-,bound⟩ := kolyvagin_deep_over_K_of_vanishing hK hd σ W h2
      (fun w j => h.all_places hK hu _ (ho.pow_right j) w) (h.image p h2) D.finite_excluded
      (by decide : (-1 : ℤ) * -1 = 1) (D.doubled hc σ p (Set.Subset.refl _))
      (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    have le := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (lower.trans (bound _))
    omega

/-- An eligible trace witness, an odd lower bound over K and
a one-dimensional residual negative part. No derivative inputs. -/
inductive QuadraticTest (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (m : ℕ) : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    (lower : p^(2*m-1) ∣ Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1))))
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1)) : QuadraticTest N q E W p m

theorem chain_iff_quadratic (h : LocalFamily q W A) (h2 : p ≠ 2) :
    ChainInput N q E W p m ↔ QuadraticTest N q E W p m := by
  constructor
  · intro c
    have rat := (c.exact_primary h h2).2.1
    have lower := ((chain_iff_trace_lower h h2).mp c).2
    have hw := c.trace
    have size : selmerSize W (p^(m+1)) = p^(2*m) := by
      rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),
        hw.primary_layer h h2 (Nat.le_succ m),rat]
    cases hw with
    | @mk K _ _ _ _ hK hd D hc hu ht =>
      let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
      have hdv := D.forced_depth hc h2 h hu lower
      obtain ⟨f,hf⟩ := selmer_injects_quadratic_sha hK σ W h.points h2 (m+1)
      have inj := natCard_dvd_of_injective_hom f hf
      change selmerSize W (p^(m+1)) ∣ _ at inj
      rw [size] at inj
      have overK := (pow_dvd_pow p (Nat.sub_le (2*m) 1)).trans inj
      obtain ⟨-,-,-,small,count⟩ := D.quadratic_peaks hc σ h2 (h.image p h2) h hu ht hdv overK
      exact .mk D hc hu ht σ overK (small.mp (count.mpr rat))
  intro test
  cases test with
  | mk D hc hu ht σ overK small =>
    have hdv := D.depth_of_quadratic hc h hu h2 overK
    obtain ⟨-,-,-,line,count⟩ := D.quadratic_peaks hc σ h2 (h.image p h2) h hu ht hdv overK
    have hw : TraceWitness N q E W (p^(m+1)) := .mk D hc hu ht
    refine (chain_iff_trace_lower h h2).mpr ⟨hw,?_⟩
    rw [selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),
      hw.primary_layer h h2 le_rfl,count.mp (line.mpr small)]
    exact pow_dvd_pow _ (Nat.sub_le _ _)

/-- The auxiliary field can be chosen independently at each Gross prime. -/
theorem LocalFamily.matches_iff_quadratic (h : LocalFamily q W A)
    (hr : 2*(A/2) ∈ traceLattice N q E W) (d : SiegelMetaplecticBSDDatum W) :
    d.MatchesTateBSD ↔ ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ∣ (A/2).natAbs →
      QuadraticTest N q E W p ((A/2).natAbs.factorization p) := by
  rw [matches_iff_strong,h.strong_iff_chains hr]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h2 =>
    forall_congr' fun _ => chain_iff_quadratic h h2

end TauTrack.Corners.InertTwists
