/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TransferOrbit

/-!
# The local criterion for the actual corestriction cocycle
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

open groupCohomology

variable {G H V M : Type} [Group G] [Group H] [AddCommGroup V] [DistribMulAction G V]
    [AddCommGroup M] [DistribMulAction H M] {U : Subgroup G}
    (φ : H →* G) (u : V →+ M) (f : U → V)

/-- Local triviality on the stabilizer of the embedding tU. -/
def HasOrigin (t : G) : Prop :=
  ∃ b : M, ∀ (g : H) (h : t⁻¹ * φ g * t ∈ U), g • b - b = u (t • f ⟨_,h⟩)

variable (t : G ⧸ U → G)
    (ht : ∀ i, (QuotientGroup.mk (t i) : G ⧸ U) = i)
    (hf : IsCocycle₁ f) (hu : ∀ g x, u (φ g • x) = g • u x)


/-- One summand, with the target coset as index, in Tau Ceti's
transversal formula for corestriction. -/
def transferTerm (g : H) (i : G ⧸ U) :=
  u (t i • f ⟨lWord U t i (φ g), lWord_mem U t ht i (φ g)⟩)

include hf hu in
theorem transfer_law (g h : H) (i : G ⧸ U) :
    transferTerm φ u f t ht (g*h) i = transferTerm φ u f t ht g i +
      g • transferTerm φ u f t ht h (φ g⁻¹ • i) := by
  unfold transferTerm
  simp only [map_mul,map_inv,
    smul_apply_lWord_mul_of_isCocycle₁ G V U t ht hf,map_add,mul_smul,hu]

include ht in
theorem fixed_coset_iff (g : H) (i : G ⧸ U) :
    φ g • i = i ↔ (t i)⁻¹ * φ g * t i ∈ U := by
  rw [mul_assoc,← QuotientGroup.eq,← smul_eq_mul,← MulAction.Quotient.smul_mk,ht,eq_comm]

theorem stabilizer_origin (i : G ⧸ U) :
    HasOrigin φ u f (t i) ↔
      ∃ b : M, ∀ g : H, φ g • i = i → g • b - b = transferTerm φ u f t ht g i := by
  apply exists_congr
  intro b
  have word (g : H) (h : φ g • i = i) :
      lWord U t i (φ g) = (t i)⁻¹ * φ g * t i := by
    rw [lWord_def,inv_smul_eq_iff.mpr h.symm]
  constructor
  · intro k g h
    exact (k g ((fixed_coset_iff φ t ht g i).mp h)).trans
      (congrArg (fun x => u (t i • f x)) (Subtype.ext (word g h).symm))
  intro k g h
  have fix := (fixed_coset_iff φ t ht g i).mpr h
  exact (k g fix).trans (congrArg (fun x => u (t i • f x)) (Subtype.ext (word g fix)))

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
variable [U.FiniteIndex]

include hf hu in
theorem transfer_zero (all : ∀ i, HasOrigin φ u f (t i)) :
    IsCoboundary₁ (fun g : H => u (cochainsCor1 G V U t ht f (φ g))) := by
  let : MulAction H (G ⧸ U) := MulAction.compHom _ φ
  have h := orbit_sum_zero (transferTerm φ u f t ht) (transfer_law φ u f t ht hf hu)
    (fun i => (stabilizer_origin φ u f t ht i).mp (all i))
  simpa only [cochainsCor1_apply,map_sum,transferTerm] using h

include hf hu in
theorem transfer_single (i : G ⧸ U) (fix : ∀ g : H, φ g • i = i)
    (other : ∀ j, j ≠ i → HasOrigin φ u f (t j)) :
    IsCoboundary₁ (fun g : H => u (cochainsCor1 G V U t ht f (φ g))) ↔
      HasOrigin φ u f (t i) := by
  let : MulAction H (G ⧸ U) := MulAction.compHom _ φ
  have h := orbit_sum_single (transferTerm φ u f t ht) (transfer_law φ u f t ht hf hu)
    i fix (fun j hj => (stabilizer_origin φ u f t ht j).mp (other j hj))
  rw [stabilizer_origin φ u f t ht i]
  simp only [fix,forall_const]
  simpa only [cochainsCor1_apply,map_sum,transferTerm,IsCoboundary₁] using h

end TauTrack.Corners.InertTwists
