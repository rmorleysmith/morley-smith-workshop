/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SiteDuality

/-!
# Testing comparison with one global class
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

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

variable {k : Type} [Field k] [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 k))

omit [W.IsElliptic] hp in
/-- Restriction through either completion gives the same vanishing
test. This formulation keeps all algebra structures over the base. -/
theorem site_zero_tower {K : Type} [Field K] [NumberField K] [Algebra k K]
    (σ : K →ₐ[k] SeparableClosure k) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    {n : ℕ} {x : H1 (AbsoluteGaloisGroup k) (W.TorsionCoeff (p^1))}
    (hn : 1 ≤ n) (hx : W.torsionRes (localization v) (p^1) x = 0) :
    (W⁄K).torsionRes (localization w) (p^n) (W.torsionRes (sepEquiv k K σ).toAlgHom (p^n)
      (h1PowIncl W hn x)) = 0 := by
  let ρ : SeparableClosure (v.adicCompletion k) →ₐ[v.adicCompletion k]
      SeparableClosure (w.adicCompletion K) := IsSepClosed.lift
  let τ : SeparableClosure k →ₐ[k] SeparableClosure (w.adicCompletion K) := IsSepClosed.lift
  rw [W.torsionRes_torsionRes_eq_zero_iff (sepEquiv k K σ).toAlgHom (localization w) τ,
    ← W.torsionRes_torsionRes_eq_zero_iff (localization v) ρ τ,
    torsionRes_h1PowIncl W (localization v) hn,hx,map_zero,map_zero]

variable {W p v}

theorem SitePlane.exists_reading (plane : SitePlane W p v) (dual : SiteDuality W p v) :
    ∃ x, IsSelmerAway W p {v} x ∧ siteLoc W p v x ≠ 0 := by
  by_contra! none
  apply plane.duality_iff.mp dual
  refine le_antisymm ?_ bot_le
  rintro _ ⟨x,hx,rfl⟩
  exact AddSubgroup.mem_bot.mpr (none x hx)

theorem SitePlane.duality_or_selmer (plane : SitePlane W p v)
    {x : H1 (AbsoluteGaloisGroup k) (W.TorsionCoeff p)}
    (ne : x ≠ 0) (away : IsSelmerAway W p {v} x) :
    SiteDuality W p v ∨ ∃ y ∈ selmerSpace W p, y ≠ 0 := by
  by_cases test : siteLoc W p v x = 0
  · right
    refine ⟨x,mem_selmerSpace_iff.mpr (fun w => ?_),ne⟩
    by_cases e : w ∈ Sum.inl '' ({v} : Set (HeightOneSpectrum (𝓞 k)))
    · obtain ⟨u,hu,rfl⟩ := e
      rw [Set.mem_singleton_iff.mp hu]
      exact (mem_siteKummer_iff W p v x).mp (by rw [test]; exact AddSubgroup.zero_mem _)
    exact away w e
  exact .inl (plane.duality_of_reading away test)

theorem SitePlane.residual_iff {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {u : HeightOneSpectrum (𝓞 ℚ)} (plane : SitePlane E p u) :
    RationalRelaxed E p {u} ↔ SiteDuality E p u ∨ ∃ y ∈ selmerSpace E p, y ≠ 0 := by
  constructor
  · rintro ⟨x,ne,hx⟩
    exact plane.duality_or_selmer ne hx
  rintro (dual | ⟨y,hy,ny⟩)
  · obtain ⟨x,hx,nz⟩ := plane.exists_reading dual
    exact ⟨x,fun e => nz (by rw [e,map_zero]),hx⟩
  exact ⟨y,ny,isSelmerAway_of_mem_selmerSpace _ hy⟩

end TauTrack.Corners.InertTwists
