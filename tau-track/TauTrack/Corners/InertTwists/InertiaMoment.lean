/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ReductionKernel
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative

/-!
# The first moment of an inertia orbit

A lift of the partial derivative divided by n gives a particularly useful
division point of the full derivative. After reduction the orbit sum has
weight m(m-1)/2, even after an arbitrary Galois translate.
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


open MonoidAlgebra ValuativeRel IsLocalRing

variable {K : Type*} [Field K] {W : WeierstrassCurve K} {n : ℕ}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem W n ι Γ A)

/-- Separate a single factor of the derivative at an arbitrary support. -/
theorem derivative_moment {s : Finset ι} {q : ι} (hq : q ∈ s)
    {g : AbsoluteGaloisGroup K} (hg : (H.level s).res g = H.σ s q) :
    (H.level s).incl (H.derivativePoint s) =
      ∑ i ∈ Finset.range (H.m q), i • (g ^ i •
        (H.level s).incl (H.partialDerivativePoint s q)) := by
  simp only [← (H.level s).incl_smul, map_pow, hg, ← map_nsmul, ← map_sum]
  apply congrArg (H.level s).incl
  rw [HeegnerSystem.derivativePoint, ← Finset.mul_prod_erase s _ hq,
    HeegnerSystem.partialDerivativePoint, map_mul, kolyvaginDerivative, map_sum]
  simp only [mul_apply_eq_comp, LinearMap.sum_apply, map_nsmul, LinearMap.smul_apply,
    groupRingAct_of, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
    rw [smul_comm r i, smul_comm r ((H.σ s q) ^ i)]

theorem firstMoment_dvd {m : ℕ} (hn : n.Coprime 2) (hm : n ∣ m) :
    n ∣ ∑ i ∈ Finset.range m, i := by
  apply hn.dvd_of_dvd_mul_right
  rw [Finset.sum_range_id_mul_two]
  exact dvd_mul_of_dvd_left hm _

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (E : WeierstrassCurve L)
    [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic]

theorem red_inertia {g : AbsoluteGaloisGroup L}
    (hg : g ∈ separableClosureInertiaSubgroup L) (x : E.PointCoeff) :
    QuotientAddGroup.mk' (redKernel E) (g • x) = QuotientAddGroup.mk' (redKernel E) x :=
  by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (inertia_sub_mem E hg x)

theorem red_moment {g : AbsoluteGaloisGroup L} (hg : g ∈ separableClosureInertiaSubgroup L)
    (m : ℕ) (x : E.PointCoeff) (h : AbsoluteGaloisGroup L) :
    QuotientAddGroup.mk' (redKernel E)
      (h • (∑ i ∈ Finset.range m, i • (g ^ i • x))) =
    (∑ i ∈ Finset.range m, i) • QuotientAddGroup.mk' (redKernel E) (h • x) := by
  rw [Finset.smul_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := (separableClosureInertiaSubgroup_normal L).conj_mem (g ^ i)
    ((separableClosureInertiaSubgroup L).pow_mem hg i) h
  have he := red_inertia E hi (h • x)
  rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul] at he
  rw [smul_comm h i, map_nsmul, he]


/-- Choose the division point *before* taking the derivative. -/
theorem moment_division [W.IsElliptic] (hn : IsUnit (n : K))
    {s : Finset ι} {q : ι} (hq : q ∈ s) {g : AbsoluteGaloisGroup K}
    (hg : (H.level s).res g = H.σ s q) :
    ∃ U : W.PointCoeff, n • U = (H.level s).incl (H.partialDerivativePoint s q) ∧
      n • (∑ i ∈ Finset.range (H.m q), i • (g ^ i • U)) =
        (H.level s).incl (H.derivativePoint s) := by
  obtain ⟨U, hU⟩ := exists_nsmul_eq_of_isUnit hn
    ((H.level s).incl (H.partialDerivativePoint s q))
  refine ⟨U, hU, ?_⟩
  rw [derivative_moment H hq hg, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm n i, smul_comm n (g ^ i), hU]

/-- The whole orbit sum reduces to a multiple of the undivided partial derivative. -/
theorem red_moment_eq {g : AbsoluteGaloisGroup L} (hg : g ∈ separableClosureInertiaSubgroup L)
    {m : ℕ} (hd : n ∣ ∑ i ∈ Finset.range m, i) (x : E.PointCoeff)
    (h : AbsoluteGaloisGroup L) (hh : QuotientAddGroup.mk' (redKernel E) (h • n • x) =
      QuotientAddGroup.mk' (redKernel E) (n • x)) :
    QuotientAddGroup.mk' (redKernel E) (h • (∑ i ∈ Finset.range m, i • (g ^ i • x))) =
      QuotientAddGroup.mk' (redKernel E) (∑ i ∈ Finset.range m, i • (g ^ i • x)) := by
  obtain ⟨t, ht⟩ := hd
  have he := red_moment E hg m x 1
  rw [one_smul, one_smul] at he
  rw [red_moment E hg, he, ht, mul_comm n, mul_smul, mul_smul, ← map_nsmul _ n,
    smul_comm n h, hh, map_nsmul]

end TauTrack.Corners.InertTwists
