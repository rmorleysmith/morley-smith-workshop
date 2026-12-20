/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FixedSelmer

/-!
# Primitivity on the derivative point

Extend the empty-level test in Kolyvagin/HeegnerSystem to every index.
Over the ring class field the descent cocycle is the Kummer cocycle.
Lowering the modulus keeps the same derivative point.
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

variable {F : Type*} [Field F] {E : WeierstrassCurve F} [E.IsElliptic]
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p m : ℕ}

theorem derivative_zero_iff (H : HeegnerSystem E p ι Γ A)
    (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0) (hu : IsUnit (p : F)) (s : Finset ι) :
    H.kappa hA hu s = 0 ↔ ∃ a, p • a = H.derivativePoint s := by
  let D := H.descentDatum hA s
  obtain ⟨R,hR⟩ := exists_nsmul_eq_of_isUnit (W := E) hu
    ((H.level s).incl (H.derivativePoint s))
  rw [HeegnerSystem.kappa, DescentDatum.kappa_eq_descentClass _ hu hR]
  change D.descentClass hR = 0 ↔ _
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
    rw [map_nsmul, ha, smul_sub, AddSubgroup.torsionBy.nsmul_iff.mp T.2, sub_zero, hR]
  rintro ⟨a,ha⟩
  have he := D.descentClass_eq_zsmul hR D hR 0
    (T := (H.level s).incl a) (fun _ hn => (H.level s).smul_incl_of_mem a hn)
    (by rw [zero_smul, zero_add, ← map_nsmul, ha])
  rwa [zero_zsmul] at he

theorem derivative_primitive_iff [DecidableEq F] (H : HeegnerSystem E (p^(m+1)) ι Γ A)
    (hA : ∀ s, ∀ a : A s, p^(m+1) • a = 0 → a = 0)
    (hu : IsUnit ((p^(m+1) : ℕ) : F)) (hp : IsUnit (p : F))
    (ht : ∀ P : E.toAffine.Point, p • P = 0 → P = 0) (s : Finset ι) :
    p^m • H.kappa hA hu s ≠ 0 ↔ ∀ a, p • a ≠ H.derivativePoint s := by
  have hd : 1 ≤ m+1 := Nat.succ_pos _
  have h1 (t) (a : A t) (ha : p^1 • a = 0) : a = 0 := by
    apply hA
    rw [pow_one] at ha
    rw [pow_succ, mul_smul, ha, smul_zero]
  have hu1 : IsUnit ((p^1 : ℕ) : F) := by simpa using hp
  have he := h1PowIncl_kappa_eq_pow_nsmul hd H hA h1 hu hu1 s
  rw [Nat.add_sub_cancel] at he
  rw [← he, ne_eq, map_eq_zero_iff _ (h1PowIncl_injective_of_torsion_eq_zero E hd ht),
    derivative_zero_iff, not_exists]
  simp only [pow_one]
  rfl

end TauTrack.Corners.InertTwists
