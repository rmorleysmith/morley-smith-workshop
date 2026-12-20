/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RaySelmer

/-!
# Local cancellation in a finite transfer sum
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

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 6000
set_option quotPrecheck false

open MulAction groupCohomology

variable {H I M : Type} [Group H] [MulAction H I] [AddCommGroup M] [DistribMulAction H M]
    (A : H → I → M)
    (law : ∀ g h i, A (g*h) i = A g i + g • A h (g⁻¹ • i))

include law in
/-- The stabilizer fixes an origin in each affine fibre. Choose one
such origin per orbit and translate. The stabilizer condition removes
the dependence on a choice of transporter. -/
theorem orbit_origins (localize : ∀ i, ∃ b : M, ∀ g : H, g • i = i → g • b - b = A g i) :
    ∃ b : I → M, ∀ g i, g • b (g⁻¹ • i) - b i = A g i := by
  choose a ha using localize
  let o (i : I) := (Quotient.mk (orbitRel H I) i).out
  have step (i : I) : ∃ h : H, h • o i = i :=
    mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _).symm))
  choose t ht using step
  refine ⟨fun i => t i • a (o i) - A (t i) i,?_⟩
  intro g i
  let j := g⁻¹ • i
  have ho : o j = o i := congrArg Quotient.out (Quotient.sound
    (show orbitRel H I j i from orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g⁻¹,rfl⟩)))
  let k := (t i)⁻¹ * (g * t j)
  have hk : k • o i = o i := by
    change ((t i)⁻¹ * (g * t j)) • o i = _
    rw [mul_smul,mul_smul,← ho,ht,ho]
    rw [show g • j = i from smul_inv_smul g i,inv_smul_eq_iff,ht]
  have eq := law (t i) k i
  have cancel : t i * k = g * t j := by simp [k]
  have ti : (t i)⁻¹ • i = o i := inv_smul_eq_iff.mpr (ht i).symm
  rw [cancel,law g (t j),ti,← ha (o i) k hk,smul_sub,smul_smul,cancel,mul_smul] at eq
  change g • (t j • a (o j) - A (t j) j) - _ = _
  rw [ho,smul_sub]
  change A g i + g • A (t j) j = _ at eq
  rw [show A g i = _ from eq_sub_of_add_eq eq]
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
  abel

include law in
theorem orbit_sum_zero [Fintype I]
    (localize : ∀ i, ∃ b : M, ∀ g : H, g • i = i → g • b - b = A g i) :
    IsCoboundary₁ (fun g => ∑ i, A g i) := by
  obtain ⟨b,hb⟩ := orbit_origins A law localize
  refine ⟨∑ i, b i,fun g => ?_⟩
  simp only [← hb g,Finset.sum_sub_distrib,← Finset.smul_sum]
  rw [show ∑ i, b (g⁻¹ • i) = ∑ i, b i from Equiv.sum_comp (MulAction.toPerm g⁻¹) b]

include law in
/-- If all other orbits have a local origin, a fixed summand
survives modulo coboundaries with coefficient exactly one. -/
theorem orbit_sum_single [Fintype I] (v : I) (fixed : ∀ g : H, g • v = v)
    (other : ∀ i, i ≠ v → ∃ b : M, ∀ g : H, g • i = i → g • b - b = A g i) :
    IsCoboundary₁ (fun g => ∑ i, A g i) ↔ IsCoboundary₁ (fun g => A g v) := by
  let B (g : H) (i : I) := if i = v then 0 else A g i
  have hB : ∀ g h i, B (g*h) i = B g i + g • B h (g⁻¹ • i) := by
    intro g h i
    have eq : g⁻¹ • i = v ↔ i = v := by rw [inv_smul_eq_iff,fixed]
    by_cases hi : i = v <;> simp [B,eq,hi,law,fixed]
  obtain ⟨b,hb⟩ := orbit_sum_zero B hB (by
    intro i
    by_cases hi : i = v
    · exact ⟨0,by simp [B,hi]⟩
    simpa only [B,ite_eq_right hi] using other i hi)
  have sum (g : H) : ∑ i, A g i = A g v + (g • b - b) := by
    rw [hb g,← Finset.add_sum_erase _ (A g) (Finset.mem_univ v)]
    congr 1
    change _ = ∑ i, B g i
    rw [← Finset.add_sum_erase _ (B g) (Finset.mem_univ v),show B g v = 0 by simp [B],zero_add]
    exact Finset.sum_congr rfl (fun i hi => (ite_eq_right (Finset.mem_erase.mp hi).1).symm)
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c-b,fun g => ?_⟩
    change g • (c-b) - (c-b) = A g v
    rw [smul_sub,show A g v = (g • c - c) - (g • b - b) from
      (eq_sub_iff_add_eq.mpr ((sum g).symm.trans (hc g).symm))]
    simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
    abel
  rintro ⟨c,hc⟩
  refine ⟨c+b,fun g => ?_⟩
  change g • (c+b) - (c+b) = ∑ i, A g i
  rw [smul_add,sum,← show g • c - c = A g v from hc g]
  simp only [sub_eq_add_neg,neg_add_rev]
  abel

end TauTrack.Corners.InertTwists
