/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.CyclicIndex

/-! # The cyclic lattice calculation in Mathlib group cohomology -/

open Module CategoryTheory Rep.FiniteCyclicGroup
namespace TauTrack.Corners.InertTwists.Capitulation

variable {G : Type} [CommGroup G] [Fintype G] {M : Type} [AddCommGroup M] (ρ : Representation ℤ G M) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)

include hg in
theorem cyclicHOne [Module.Free ℤ M] [Module.Finite ℤ M]
    {p : ℕ} [Fact p.Prime] (hc : Fintype.card G = p)
    (hf : ∀ x, ρ g x = x → x = 0) :
    ∃ r : ℕ, finrank ℤ M = r * (p-1) ∧
      Nonempty ((groupCohomology (Rep.of ρ) 1) ≃+ (Fin r → ZMod p)) := by
  let A := Rep.of ρ
  have h : ρ g ^ p = 1 := by rw [← hc, ← map_pow, pow_card_eq_one, map_one]
  obtain ⟨r,hr,⟨e⟩⟩ := quotient_structure (ρ g) h hf
  let N := A.norm.asHom.hom.toLinearMap
  let j : M →ₗ[ℤ] LinearMap.ker N :=
    LinearMap.id.codRestrict _ (fun x => hf _ (A.ρ.self_norm_apply g x))
  let f := groupCohomologyπOdd A g hg 1 (by decide)
  have fs : Function.Surjective f := (ModuleCat.epi_iff_surjective f).mp (by
    unfold f groupCohomologyπOdd
    infer_instance)
  let u := (ConcreteCategory.hom f).comp j
  have us : Function.Surjective u := by
    intro x
    obtain ⟨y,hy⟩ := fs x
    exact ⟨y.val,hy⟩
  have uk : LinearMap.ker u = Difference (ρ g) := by
    ext x
    rw [LinearMap.mem_ker]
    change f (j x) = 0 ↔ _
    rw [show f = groupCohomologyπOdd A g hg 1 (by decide) from rfl,
      groupCohomologyπOdd_eq_zero_iff]
    change x ∈ LinearMap.range (ρ g - 1) ↔ x ∈ LinearMap.range (1 - ρ g)
    constructor <;> rintro ⟨y,rfl⟩ <;> exact ⟨-y,by simp [sub_eq_add_neg,add_comm]⟩
  exact ⟨r,hr,⟨((u.quotKerEquivOfSurjective us).symm.trans
    (Submodule.quotEquivOfEq _ _ uk)).toAddEquiv.trans e⟩⟩

end TauTrack.Corners.InertTwists.Capitulation
