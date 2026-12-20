/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrescribedSites

/-!
# Opposite changes of Frobenius detect a single eigenclass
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

open IntermediateField

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p N : ℕ} [hp : Fact p.Prime]

local notation "eK" => absoluteGaloisGroupEquivFixingSubgroup ℚ K σ
local notation "GK" => AbsoluteGaloisGroup K
local notation "GQ" => AbsoluteGaloisGroup ℚ
set_option quotPrecheck false
local notation "T" => (W⁄K).TorsionCoeff (p ^ N)

/-- Starting at a given involution, we can perturb by u and its inverse.
Both squares detect the class. No extra independent cocycle is required. -/
theorem opposite_readings (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hN : 1 ≤ N)
    {τ : GQ} (ht : ∀ P : W.TorsionCoeff (p^N), τ • τ • P = P)
    (ns : ∀ d : ZMod p, d*d = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ d • P)
    (z : Z1 GK T) {δ : ZMod (p^N)} (hs : δ*δ = 1)
    (eig : galoisConj ℚ K σ W (p^N) τ (z : H1 GK T) = δ • (z : H1 GK T))
    (nz : (z : H1 GK T) ≠ 0) :
    ∃ u ∈ torsionKernel (W⁄K) (p^N), ∀ a : GK, a = u ∨ a = u⁻¹ →
      ∀ h : τ * (eK a : GQ) * (τ * (eK a : GQ)) ∈ σ.fieldRange.fixingSubgroup,
        (z : GK → T) ((eK).symm ⟨τ * (eK a : GQ) * (τ * (eK a : GQ)),h⟩) ≠ 0 := by
  have sq : τ * τ ∈ σ.fieldRange.fixingSubgroup :=
    (Subgroup.mul_mem_iff_of_index_two (index_fixingSubgroup_fieldRange σ hK)).2 Iff.rfl
  let c := (z : GK → T) ((eK).symm ⟨τ*τ,sq⟩)
  by_cases hc : c = 0
  · dsimp only [c] at hc
    have hr : 1 ≤ ordExp p (z : H1 GK T) := Nat.one_le_iff_ne_zero.mpr
      (mt (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := N) _)).mp nz)
    obtain ⟨u,hu,hn⟩ := exists_mem_torsionKernel_pow_mul_ne_zero σ W hK h2 hρ
      (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit hN ns z hs hr
    refine ⟨u,hu,?_⟩
    intro a ha h
    rcases ha with rfl | rfl
    · rw [apply_mul_self_eq_pow σ W sq ht z hs eig hu h,hc,add_zero]
      exact fun e => hn (by rw [e,smul_zero])
    rw [apply_mul_self_eq_pow σ W sq ht z hs eig (inv_mem hu) h,hc,add_zero]
    have hi := groupCohomology.map_inv_of_isCocycle₁ (mem_Z1_iff.1 z.2).2 u
    rw [smul_eq_self_of_mem_torsionKernel hu] at hi
    rw [hi,map_neg,smul_neg,← neg_add,neg_ne_zero]
    exact fun e => hn (by rw [e,smul_zero])
  refine ⟨1,one_mem _,?_⟩
  intro a ha h
  have one : a = 1 := by simpa using ha
  subst a
  simpa [c] using hc

end TauTrack.Corners.InertTwists
