/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormPolynomial
public import TauTrack.Kolyvagin.HeegnerSystem

/-!
# The cyclic point module of a Heegner system modulo M
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists

open Polynomial Finset TauCeti TauTrack.Kolyvagin
open WeierstrassCurve

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N M : ℕ}

set_option maxHeartbeats 1200000

variable (H : HeegnerSystem E M ι Γ A) (s : Finset ι)
local notation "R" => MonoidAlgebra ℤ (Γ s)
local notation "ρ" => groupRingAct (Γ s) (A s)


/-- The annihilator of the specific input point modulo M. Quotienting
by this ideal keeps exactly the operators' action on that point. -/
def pointIdeal : Ideal R where
  carrier := {u | ρ u (H.y s) ∈ nsmulRange M}
  zero_mem' := by simp; exact ⟨0,smul_zero _⟩
  add_mem' := by
    intro x y hx hy
    change ρ (x+y) (H.y s) ∈ nsmulRange M
    rw [map_add,LinearMap.add_apply]
    exact add_mem hx hy
  smul_mem' := by
    intro x y hy
    obtain ⟨a,ha⟩ := hy
    refine ⟨ρ x a,?_⟩
    change M • a = ρ y (H.y s) at ha
    change M • ρ x a = ρ (x*y) (H.y s)
    rw [← map_nsmul,ha,map_mul,mul_apply_eq_comp]

def pointReduction : R →+* R ⧸ pointIdeal H s := Ideal.Quotient.mk _

local notation "π₀" => pointReduction H s

theorem pointReduction_char : (M : R ⧸ pointIdeal H s) = 0 := by
  rw [← map_natCast π₀]
  apply (Ideal.Quotient.eq_zero_iff_mem).mpr
  refine ⟨H.y s,?_⟩
  rw [map_natCast,natCast_apply_eq_smul,nsmulAddMonoidHom_apply]

theorem pointReduction_norm {i : ι} (hi : i ∈ s) :
    π₀ (liftedNorm ℤ (H.σ s i) (H.m i)) = 0 := by
  apply (Ideal.Quotient.eq_zero_iff_mem).mpr
  obtain ⟨a,ha⟩ := H.exists_liftedNorm_eq s hi
  obtain ⟨c,hc⟩ := H.p_dvd_a i
  refine ⟨c • a,?_⟩
  rw [ha,hc,mul_smul,natCast_zsmul]
  rfl

/-- Include the transversal in the reading back in the point group. -/
def readOperator : R →+ A s where
  toFun x := ∑ g ∈ H.R s, g • ρ x (H.y s)
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,Finset.sum_add_distrib]

theorem readOperator_congr {x y : R} (h : π₀ x = π₀ y) :
    readOperator H s x - readOperator H s y ∈ nsmulRange M := by
  have hxy : ρ (x-y) (H.y s) ∈ nsmulRange M :=
    Ideal.Quotient.eq_zero_iff_mem.mp (show π₀ (x-y) = 0 by rw [map_sub,h,sub_self])
  rw [← map_sub]
  exact AddSubgroup.sum_mem _ (fun g _ => smul_mem_nsmulRange g hxy)

theorem readOperator_translate (g : Γ s) (x : R) :
    readOperator H s (MonoidAlgebra.of ℤ _ g * x) = g • readOperator H s x := by
  change ∑ h ∈ H.R s, h • ρ _ (H.y s) = g • ∑ h ∈ H.R s, h • ρ x (H.y s)
  rw [map_mul,mul_apply_eq_comp,groupRingAct_of,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun h _ => smul_comm h g _)

end TauTrack.Corners.InertTwists
