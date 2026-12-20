/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import TauTrack.Corners.InertTwists.TateSymmetry

/-!
# The residual local plane has a split quadratic form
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

variable {k : Type} [Field k] [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 k))

open scoped LinearAlgebra.Projectivization

variable {W p v}

omit [W.IsElliptic] in
theorem SitePlane.directions (plane : SitePlane W p v) :
    Nat.card (ℙ (ZMod p) (SiteSpace W p v)) = p+1 := by
  have : Finite (SiteSpace W p v) :=
    Nat.finite_of_card_ne_zero (by rw [plane.space]; exact pow_ne_zero _ hp.out.ne_zero)
  have h := plane.space
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  rw [Projectivization.card_of_finrank_two _ _ (Nat.pow_right_injective hp.out.two_le h),
    Nat.card_zmod]

/-- Coordinates are chosen so that the first axis is the Kummer line.
The null cone consists of exactly the two coordinate axes. -/
theorem SitePlane.axes (plane : SitePlane W p v) (h2 : p ≠ 2) :
    ∃ f : (ZMod p × ZMod p) ≃ₗ[ZMod p] SiteSpace W p v,
      (∀ a b, f (a,b) ∈ siteKummer W p v ↔ b = 0) ∧
      (∀ a b, sitePairing W p v (f (a,b)) (f (a,b)) = 2*a*b) ∧
      (∀ a b, sitePairing W p v (f (a,b)) (f (a,b)) = 0 ↔ a = 0 ∨ b = 0) := by
  have : Finite (SiteSpace W p v) :=
    Nat.finite_of_card_ne_zero (by rw [plane.space]; exact pow_ne_zero _ hp.out.ne_zero)
  let := Fintype.ofFinite (SiteSpace W p v)
  let B := toZModBilin p (sitePairing W p v)
  have sym (x y) : B x y = B y x := site_symmetric W p v x y
  have two : (2 : ZMod p) ≠ 0 := TauTrack.LargeImage.two_ne_zero_zmod h2
  obtain ⟨u,hu,nu⟩ : ∃ u ∈ siteKummer W p v, u ≠ 0 := by
    by_contra! all
    have bot : siteKummer W p v = ⊥ :=
      le_antisymm (fun x hx => AddSubgroup.mem_bot.mpr (all x hx)) bot_le
    have h := plane.line
    rw [bot,AddSubgroup.card_bot] at h
    exact hp.out.one_lt.ne h
  have uu : B u u = 0 := kummer_isotropic W p v u hu u hu
  obtain ⟨z,hz⟩ : ∃ z, B u z ≠ 0 := by
    by_contra! all
    apply nu
    apply (WeierstrassCurve.localTateWeilPairing_bijective p
      (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit (W := W⁄(v.adicCompletion k))).injective
    rw [map_zero]
    exact AddMonoidHom.ext all
  let t := (B u z)⁻¹ • z
  have ut : B u t = 1 := by simp [t,hz]
  let y := t - (B t t / 2) • u
  have uy : B u y = 1 := by simp [y,ut,uu]
  have yu : B y u = 1 := (sym y u).trans uy
  have yy : B y y = 0 := by
    change B (t - (B t t / 2) • u) y = 0
    rw [map_sub B,map_smul B (B t t / 2) u,LinearMap.sub_apply,LinearMap.smul_apply,uy]
    simp only [y,map_sub,map_smul,smul_eq_mul,sym t u,ut]
    field_simp
    ring
  let f : ZMod p × ZMod p → SiteSpace W p v := fun x => x.1 • u + x.2 • y
  have fst (x) : B y (f x) = x.1 := by simp [f,yu,yy]
  have snd (x) : B u (f x) = x.2 := by simp [f,uu,uy]
  have inj : Function.Injective f := by
    intro a b e
    exact Prod.ext (by rw [← fst a,← fst b,e]) (by rw [← snd a,← snd b,e])
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨inj,by rw [Fintype.card_prod,ZMod.card,← Nat.card_eq_fintype_card,plane.space,pow_two]⟩
  have q (a b : ZMod p) : B (f (a,b)) (f (a,b)) = 2*a*b := by
    change B (a • u + b • y) (f (a,b)) = _
    rw [map_add B,map_smul B,map_smul B,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,fst,snd,smul_eq_mul,smul_eq_mul]
    ring
  let L : ZMod p × ZMod p →ₗ[ZMod p] SiteSpace W p v :=
    { toFun := f
      map_add' := by intros; simp only [f,Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intros; simp only [f,Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,
        RingHom.id_apply,smul_eq_mul] }
  refine ⟨LinearEquiv.ofBijective L bij,?_,q,fun a b => ?_⟩
  · intro a b
    change f (a,b) ∈ siteKummer W p v ↔ b = 0
    constructor
    · intro hx
      exact (snd (a,b)).symm.trans (kummer_isotropic W p v u hu _ hx)
    rintro rfl
    have mem := (siteKummer W p v).toZModSubmodule p |>.smul_mem a hu
    change a • u + (0 : ZMod p) • y ∈ siteKummer W p v
    rw [zero_smul (ZMod p) y,add_zero]
    exact mem
  change B (f (a,b)) (f (a,b)) = 0 ↔ _
  rw [q,mul_eq_zero,mul_eq_zero,or_iff_right two]

end TauTrack.Corners.InertTwists
