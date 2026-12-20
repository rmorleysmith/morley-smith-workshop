/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FixedSelmer

/-!
# Local algebra at the two singleton primes

If the first derivative is primitive and p kills its own localization,
reciprocity can force primitivity of the second in the opposite column.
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

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {V : Type*} [AddCommGroup V]
    [Module (ZMod (p^(m+1))) V]
    {B : V →ₗ[ZMod (p^(m+1))] V →ₗ[ZMod (p^(m+1))] ZMod (p^(m+1))}
    {τ : V →ₗ[ZMod (p^(m+1))] V} {U : Submodule (ZMod (p^(m+1))) V}

theorem left_primitive (L : LagrangianInvolutionDeep p (m+1) B τ U)
    {x y : V} (hx : p • x = 0) (hy : y ∈ U) (he : τ y = y)
    (hne : B x y ≠ 0) : ordExp p y = m+1 := by
  have : NeZero (p^(m+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨u,hu,_,ho,gen⟩ := L.cyclic_eigen 1 (by simp)
  obtain ⟨a,ha⟩ := gen y hy (by rwa [one_smul])
  have hval : y = a.val • u := by rw [← Nat.cast_smul_eq_nsmul (ZMod (p^(m+1))),
    ZMod.natCast_zmod_val, ha]
  by_contra hn
  have hl : ordExp p y ≤ m := by
    have := ordExp_le_zmod (p := p) (N := m+1) y
    omega
  have hk := (pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) y) m).mpr hl
  rw [hval, ← mul_smul] at hk
  have hd := addOrderOf_dvd_of_nsmul_eq_zero hk
  rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) u),
    ho] at hd
  conv_lhs at hd => rw [pow_succ]
  obtain ⟨k,hk⟩ := (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos m)).mp hd
  apply hne
  rw [hval, hk, mul_smul, map_nsmul, ← LinearMap.smul_apply, ← map_nsmul, hx,
    map_zero, LinearMap.zero_apply]

theorem right_singular (L : LagrangianInvolutionDeep p (m+1) B τ U)
    {x y : V} (hx : x ∈ U) (he : τ x = x) (hf : τ y = y)
    (ho : ordExp p x = m+1)
    (hs : singDiv p (m+1) U y ≤ m) (hk : p • B x y = 0) :
    B x y ≠ 0 ∧ p • y ∈ U := by
  have h (z : V) (hz : τ z = z) (hb : B x z = 0) : m+1 ≤ singDiv p (m+1) U z :=
    le_trans ho.ge (L.ordExp_le_singDiv_of_pairing_eq_zero (δ := 1) (by simp)
      hx (by rwa [one_smul]) (by rwa [one_smul]) hb)
  refine ⟨fun e => by have := h y hf e; omega, ?_⟩
  have hu := h (p • y) (by rw [map_nsmul, hf]) (by rw [map_nsmul, hk])
  change m+1 ≤ m+1 - ordExp p (U.mkQ (p • y)) at hu
  exact (Submodule.Quotient.mk_eq_zero U).mp
    ((ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1)
      (U.mkQ (p • y)))).mp (by omega))

end TauTrack.Corners.InertTwists
