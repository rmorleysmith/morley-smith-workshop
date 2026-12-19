/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.MomentDescent
import TauTrack.Corners.InertTwists.NormDescent

/-!
# Exact unramifiedness test for the secondary class at a conductor prime
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

open TauCeti.Isogeny ValuativeRel IsLocalRing

variable {K : Type*} [Field K] {W : WeierstrassCurve K} {n : ℕ}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem W n ι Γ A)

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
    [IsIntegral 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]

local notation "φ" => absoluteGaloisGroupMap ρ
local notation "b" => W.pointCoeffBaseChange ρ

local notation "π" => QuotientAddGroup.mk' (redKernel (W⁄L))

set_option maxHeartbeats 900000

/-- At good reduction away from n, inertia acts trivially on torsion.
Its reading of a descent class on a generator is minus the reduction
of the corresponding division correction. -/
theorem unramified_iff_red_Q [W.IsElliptic]
    {N : Subgroup (AbsoluteGaloisGroup K)} {P : W.PointCoeff}
    (D : DescentDatum N n P) (hm : IsUnit (n : K)) (hn : (n : 𝓀[L]) ≠ 0)
    {g : AbsoluteGaloisGroup L} (hg : g ∈ separableClosureInertiaSubgroup L)
    (hcyc : ∀ h ∈ separableClosureInertiaSubgroup L, ∃ j : ℤ, (φ (g ^ j))⁻¹ * φ h ∈ N) :
    W.torsionRes ρ n (D.kappa hm) ∈ (W⁄L).unramifiedTorsionCohomology n ↔
      π (b (D.Q (φ g))) = 0 := by
  obtain ⟨R,hR⟩ := exists_nsmul_eq_of_isUnit (W := W) hm P
  rw [D.kappa_eq_descentClass hm hR]
  constructor
  · intro hu
    have hI : ∀ i ∈ separableClosureInertiaSubgroup L, ∀ T : (W⁄L).TorsionCoeff n, i • T = T :=
      fun i hi T => smul_torsionCoeff_eq_self_of_mem_inertia (W⁄L) hn hi T
    rw [mem_unramifiedTorsionCohomology_iff, DescentDatum.descentClass,
      W.torsionRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply, explicitMap1_mk] at hu
    have h0 := congrArg Subtype.val
      (apply_eq_zero_of_explicitRes1_eq_zero (separableClosureInertiaSubgroup L) hI _ hu hg)
    rw [cocyclesMap1_apply,coe_torsionCoeffBaseChange,D.coe_descentCocycle,map_sub,map_sub,
      W.pointCoeffBaseChange_smul] at h0
    rw [← sub_eq_zero.mp h0,map_sub,red_inertia _ hg,sub_self]
  intro h0
  rw [unramifiedTorsionCohomology_eq_unramifiedH1,DescentDatum.descentClass,
    W.torsionRes_eq_explicitMap1,H1pi,QuotientAddGroup.mk'_apply,explicitMap1_mk]
  refine mk_mem_unramifiedH1_of_forall_mem_inertiaSubgroup fun σ hσ => ?_
  let h := absoluteGaloisGroupRestrictEquiv L σ
  have hi : h ∈ separableClosureInertiaSubgroup L :=
    absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.mpr hσ
  obtain ⟨j,hj⟩ := hcyc h hi
  have he := D.Q_mul_of_mem (φ (g^j)) hj
  rw [mul_inv_cancel_left] at he
  have hz : π (b (D.Q (φ h))) = 0 := by
    rw [he]
    simpa only [one_smul] using red_Q_zpow ρ D hg (d := 1) (by rwa [one_smul]) j
  apply Subtype.ext
  apply zero_of_redKernel _ hn
  · apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [cocyclesMap1_apply,coe_torsionCoeffBaseChange,D.coe_descentCocycle,map_sub,map_sub,
      W.pointCoeffBaseChange_smul]
    change π (h • b R - b R - b (D.Q (φ h))) = 0
    rw [map_sub,map_sub,red_inertia _ hi,hz,sub_self,sub_zero]
  · exact AddSubgroup.torsionBy.nsmul_iff.mp (Subtype.property _)

end TauTrack.Corners.InertTwists
