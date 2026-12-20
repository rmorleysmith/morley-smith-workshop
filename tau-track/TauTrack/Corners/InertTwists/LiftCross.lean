/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LiftSum

/-!
# Reciprocity exchanges two detecting primes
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k d : ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)

local notation "H" => UpperH K W p m
variable {F : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {t i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m}


include hK h2 hρ good in
theorem lift_cross (u : SilentLift σ t F i y) (v : SilentLift σ t F j z)
    (hi : i ∉ F) (hj : j ∉ insert i F) (pos : 0 < d)
    (oy : ordExp p y ≤ d+1) (oz : ordExp p z ≤ d+1)
    (ey : ordExp p (L j.1 y) = d+1) : ordExp p (L i.1 z) = d+1 := by
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have hb := local_order_le j.1 ey
  have he := Nat.succ_le_succ hb
  have by' : BoundedAt d (insert i F) y := fun k _ =>
    (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr ((local_le_global k y).trans oy)
  have bz : BoundedAt d (insert j F) z := fun k _ =>
    (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr ((local_le_global k z).trans oz)
  obtain ⟨a,ea,fa,aa,-⟩ := lower_signed hK h2 hρ hb oy (u.fixed g hg) u.away by'
  obtain ⟨c,ec,fc,ac,-⟩ := lower_signed hK h2 hρ hb oz (v.fixed g hg) v.away bz
  rw [lower_order hb ea j] at ey
  have ne : crossTerm (p^0 • a) c j ≠ 0 := by
    apply signed_cross_ne hK h2 hg hb (by decide : (1 : ℤ)*1=1) j fa fc
      (aa.unramified hj (good _ j.2) hb) ey
    rw [pow_zero,one_smul]
    intro h
    apply v.sing
    rw [lower_loc hb ec j]
    exact (h1PowIncl_local_mem_unramified_iff he j.1 _).mp h
  rw [pow_zero,one_smul] at ne
  have nz := lift_sum hb pos hi hj aa ac (lift_bound hb ea u.bound) (lift_bound hb ec v.bound) ne
  apply le_antisymm ((local_le_global i z).trans oz)
  apply full_local_of_ne (i := i)
  intro h
  rw [lower_loc hb ec i,← map_nsmul] at h
  have hc := h1PowIncl_local_injective he i.1 (h.trans (map_zero _).symm)
  have hii : i ∉ insert j F := by
    simp only [Finset.mem_insert,not_or] at hj ⊢
    exact ⟨fun e => hj.1 e.symm,hi⟩
  have eq := lift_term_zero hb i ea u.part (ac.unramified hii (good _ i.2) hb) hc
  exact nz eq

open private local_signed from TauTrack.Corners.InertTwists.SignedRise

include hK h2 in
/-- The cyclic line calculation needs the point condition only at i. -/
theorem fixed_span (fx : FixedReading σ x) (fy : FixedReading σ y)
    (ux : L i.1 x ∈ unramifiedAtPow W p (m+1) i.1)
    (uy : L i.1 y ∈ unramifiedAtPow W p (m+1) i.1)
    (ey : ordExp p (L i.1 y) = d) (kx : ordExp p x ≤ d) :
    ∃ a : ℤ, a • L i.1 y = L i.1 x := by
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have : NeZero (p^(m+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have lag := lagrangianInvolutionDeep_at_kolyvaginPlacePow (M := m+1) (N := m+1)
      h2 (Nat.succ_pos m) le_rfl i.1
  obtain ⟨u,_,_,ho,gen⟩ := lag.cyclic_eigen ((1 : ℤ) : ZMod (p^(m+1))) (by simp)
  have span (v : H) (fv : FixedReading σ v)
      (uv : L i.1 v ∈ unramifiedAtPow W p (m+1) i.1) :
      ∃ a : ℕ, L i.1 v = a • u := by
    obtain ⟨a,ha⟩ := gen _ uv (local_signed (b := m) (δ := 1) hK hg i (fv g hg))
    exact ⟨a.val,by rw [← Nat.cast_smul_eq_nsmul (ZMod (p^(m+1))), ZMod.natCast_zmod_val,ha]⟩
  apply AddSubgroup.mem_zmultiples_iff.mp
  exact cyclic_layer (m := m) (d := d) (p := p)
    ((addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) u)).trans
      (congrArg (p ^ ·) ho)) (ey.ge.trans (ordExp_le_zmod (p := p) (N := m+1) _))
    (span y fy uy) (by rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),ey]) (span x fx ux)
    (by rw [← map_nsmul,(pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr kx,map_zero])

end TauTrack.Corners.InertTwists
