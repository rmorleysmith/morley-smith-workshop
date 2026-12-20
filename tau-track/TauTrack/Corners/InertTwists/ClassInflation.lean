/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.CyclicIndex
public import TauTrack.Corners.InertTwists.GeometricSelmer
public import TauTrack.Kolyvagin.UnramifiedGood

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauTrack.Kolyvagin NumberField
open scoped NumberField Classical
open IsDedekindDomain ValuativeRel Finset Module

/-!
# Inflation from the Mordell–Weil lattice

The lattice can be taken to be d E(H), where d kills the torsion and
is 1 modulo p. No choice of a splitting of E(H) modulo torsion is
needed. The map below is the segment-sum cocycle on the cyclic quotient.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists.Capitulation

variable {K M : Type} [Field K] [AddCommGroup M] {p : ℕ} [hp : Fact p.Prime]
    {V : WeierstrassCurve K}

/-- The quotient character cuts out H. The map is into geometric points,
and the last condition tests saturation against *all* H-rational points. -/
structure Chart (V : WeierstrassCurve K) (p : ℕ) (M : Type) [AddCommGroup M] where
  χ : AbsoluteGaloisGroup K →* Multiplicative (ZMod p)
  cont : Continuous (fun g => (χ g).toAdd.val)
  gen : AbsoluteGaloisGroup K
  generator : (χ gen).toAdd = 1
  s : Module.End ℤ M
  period : s ^ p = 1
  fixed : ∀ x, s x = x → x = 0
  point : M →+ V.PointCoeff
  inj : Function.Injective point
  action : ∀ g x, g • point x = point ((s ^ (χ g).toAdd.val) x)
  clear : ∀ T : V.PointCoeff, (∀ g ∈ χ.ker, g • T = T) →
    ∃ (k : ℕ) (y : M), (1 + k*p) • T = point y

namespace Chart
variable (C : Chart V p M)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

def segment (m : ℕ) : Module.End ℤ M := ∑ i ∈ range m, C.s ^ i

omit hp in
theorem segment_add (a b : ℕ) :
    C.segment (a+b) = C.s ^ a * C.segment b + C.segment a := by
  simp only [segment, sum_range_add, pow_add, Finset.mul_sum, add_comm]

theorem wrap (a b : ZMod p) :
    C.segment (a+b).val = C.segment (a.val+b.val) := by
  by_cases h : a.val+b.val < p
  · rw [ZMod.val_add_of_lt h]
  have h' := le_of_not_gt h
  rw [ZMod.val_add_of_le h']
  have e := C.segment_add (a.val+b.val-p) p
  rw [Nat.sub_add_cancel h', show C.segment p = 0 from norm_zero C.s C.period C.fixed,
    mul_zero, zero_add] at e
  exact e.symm

def cocycle (x : M) : Z1 (AbsoluteGaloisGroup K) V.PointCoeff := by
  refine ⟨fun g => C.point (C.segment (C.χ g).toAdd.val x), mem_Z1_iff.mpr ⟨?_,?_⟩⟩
  · exact (continuous_of_discreteTopology (f := fun i => C.point (C.segment i x))).comp C.cont
  intro g h
  dsimp only
  rw [map_mul, toAdd_mul, C.wrap, C.segment_add, LinearMap.add_apply, map_add,
    mul_apply_eq_comp, C.action]

def inflate : M →+ H1 (AbsoluteGaloisGroup K) V.PointCoeff :=
  (H1pi (AbsoluteGaloisGroup K) V.PointCoeff).comp
    { toFun := C.cocycle
      map_zero' := by apply Subtype.ext; funext a; simp [cocycle]
      map_add' := by intro x y; apply Subtype.ext; funext a; simp [cocycle] }

theorem at_kernel (x : M) {a : AbsoluteGaloisGroup K} (ha : a ∈ C.χ.ker) :
    (C.cocycle x).val a = 0 := by
  change C.χ a = 1 at ha
  simp [cocycle, ha, segment]

/-- The inflation kernel on points consists exactly of cyclic differences. -/
theorem kernel : C.inflate.ker = (Difference C.s).toAddSubgroup := by
  ext x
  change (C.cocycle x : H1 (AbsoluteGaloisGroup K) V.PointCoeff) = 0 ↔ x ∈ Difference C.s
  rw [H1pi_eq_zero_iff, mem_B1_iff]
  constructor
  · rintro ⟨T,hT⟩
    have ht (a) (ha : a ∈ C.χ.ker) : a • T = T :=
      sub_eq_zero.mp ((hT a).trans (C.at_kernel x ha))
    obtain ⟨k,y,hy⟩ := C.clear T ht
    have h1 : (C.χ C.gen).toAdd.val = 1 := by rw [C.generator,ZMod.val_one]
    have he : C.gen • T - T = C.point x := by
      simpa [cocycle,segment,h1] using hT C.gen
    have eq : (1 + k*p) • x = C.s y - y := by
      apply C.inj
      rw [map_nsmul, ← he, smul_sub, ← smul_comm, hy, C.action, h1, pow_one, map_sub]
    have hzero : (Difference C.s).mkQ (C.s y - y) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨-y, by simp [sub_eq_add_neg,add_comm]⟩
    rw [← eq, map_nsmul, add_smul, one_smul, mul_smul, quotient_killed C.s C.period C.fixed,
      smul_zero, add_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    exact hzero
  · rintro ⟨y,rfl⟩
    refine ⟨-C.point y,fun g => ?_⟩
    have he (n : ℕ) : C.segment n * (1-C.s) = 1-C.s^n := by
      rw [← neg_sub C.s, mul_neg, segment, geom_sum_mul, neg_sub]
    change g • -C.point y - -C.point y = C.point (C.segment _ ((1-C.s) y))
    rw [← mul_apply_eq_comp, he, LinearMap.sub_apply, one_apply_eq_self, map_sub,
      smul_neg, C.action]
    abel

def embedding : (M ⧸ Difference C.s) →+ H1 (AbsoluteGaloisGroup K) V.PointCoeff :=
  QuotientAddGroup.lift _ C.inflate C.kernel.ge

theorem embedding_injective : Function.Injective C.embedding := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨y,rfl⟩ := (Difference C.s).mkQ_surjective x
  change C.inflate y = 0 → _
  rw [← AddMonoidHom.mem_ker, C.kernel, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact id

end Chart
end TauTrack.Corners.InertTwists.Capitulation
