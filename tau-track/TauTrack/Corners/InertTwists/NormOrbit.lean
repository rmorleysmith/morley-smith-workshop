/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormDepth

/-!
# The period of the next coefficient recovers the Kolyvagin order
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

open TauCeti.ContCohomology TauTrack.KolyvaginDeep

variable (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)

/-- A generator acts as a translation on the next coefficient.
Its nth iterate subtracts n copies of the signed point. -/
theorem normPoint_iterate (hp : p.Prime) (odd : 2 < p) {i : ι} (hi : i ∈ s) (n : ℕ) :
    normPoint H s (s.card+1) - ((H.σ s i)⁻¹ ^ n) • normPoint H s (s.card+1) -
      n • ((-1 : ℤ)^s.card • H.derivativePoint s) ∈ nsmulRange (p^N) := by
  induction n with
  | zero => rw [pow_zero,one_smul,zero_smul,sub_self,sub_zero]; exact zero_mem _
  | succ n ih =>
    let g := (H.σ s i)⁻¹ ^ n
    have step := smul_mem_nsmulRange g (normPoint_difference H s hp odd hi)
    have fixed := (nsmulRange (p^N)).zsmul_mem (H.smul_derivativePoint_sub_mem s g)
      ((-1 : ℤ)^s.card)
    rw [smul_sub,smul_sub,smul_comm g ((-1 : ℤ)^s.card)] at step
    rw [smul_sub] at fixed
    rw [pow_succ,mul_smul,add_smul,one_smul]
    convert add_mem (add_mem ih step) fixed using 1
    unfold g
    abel

variable [E.IsElliptic]

/-- The argument of derivative_zero_iff applied to a multiple of the
same descent datum. This does not lower the modulus. -/
theorem derivative_mul_zero (hA : ∀ s, ∀ a : A s, p^N • a = 0 → a = 0)
    (hu : IsUnit ((p^N : ℕ) : F)) (k : ℕ) :
    k • H.kappa hA hu s = 0 ↔ k • H.derivativePoint s ∈ nsmulRange (p^N) := by
  let D₀ := H.descentDatum hA s
  obtain ⟨U,hU⟩ := exists_nsmul_eq_of_isUnit (W := E) hu
    ((H.level s).incl (H.derivativePoint s))
  let R := (k : ℤ) • U
  let D := D₀.zsmul k
  have hR : p^N • R = (k : ℤ) • (H.level s).incl (H.derivativePoint s) := by
    unfold R
    rw [smul_comm,hU]
  rw [HeegnerSystem.kappa,DescentDatum.kappa_eq_descentClass _ hu hU,
    ← natCast_zsmul,← D₀.descentClass_zsmul hU]
  rw [← natCast_zsmul (H.derivativePoint s)]
  change D.descentClass hR = 0 ↔ ∃ a, p^N • a = (k : ℤ) • H.derivativePoint s
  constructor
  · intro hz
    rw [DescentDatum.descentClass, H1pi, QuotientAddGroup.mk'_apply, H1pi_eq_zero_iff, mem_B1_iff] at hz
    obtain ⟨T,hT⟩ := hz
    have hf (n) (hn : n ∈ (H.level s).N) : n • (R - T.val) = R - T.val := by
      have he : n • T.val - T.val = n • R - R :=
        (congrArg Subtype.val (hT n)).trans (D.coe_descentCocycle_of_mem hR hn)
      rw [smul_sub]
      rw [← sub_eq_zero, show n • R - n • T.val - (R - T.val) =
        (n • R - R) - (n • T.val - T.val) by abel, he, sub_self]
    obtain ⟨a,ha⟩ := (H.level s).exists_incl_eq _ hf
    refine ⟨a,(H.level s).incl_injective ?_⟩
    rw [map_nsmul, ha, smul_sub, AddSubgroup.torsionBy.nsmul_iff.mp T.2, sub_zero, hR,map_zsmul]
  rintro ⟨a,ha⟩
  have he := D.descentClass_eq_zsmul hR D hR 0
    (T := (H.level s).incl a) (fun _ hn => (H.level s).smul_incl_of_mem a hn)
    (by rw [zero_smul, zero_add, ← map_nsmul, ha,map_zsmul])
  rwa [zero_zsmul] at he

/-- Every direction has exact period equal to the order of κ. -/
theorem normPoint_period [hp : Fact p.Prime] (odd : 2 < p) {i : ι} (hi : i ∈ s)
    (hA : ∀ s, ∀ a : A s, p^N • a = 0 → a = 0) (hu : IsUnit ((p^N : ℕ) : F)) (n : ℕ) :
    normPoint H s (s.card+1) - ((H.σ s i)⁻¹ ^ n) • normPoint H s (s.card+1) ∈
      nsmulRange (p^N) ↔ p^(ordExp p (H.kappa hA hu s)) ∣ n := by
  rw [range_lower le_rfl (normPoint_iterate H s hp.out odd hi n),smul_comm n,
    range_signed,← addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := N) (H.kappa hA hu s)),addOrderOf_dvd_iff_nsmul_eq_zero,
      derivative_mul_zero]

end TauTrack.Corners.InertTwists
