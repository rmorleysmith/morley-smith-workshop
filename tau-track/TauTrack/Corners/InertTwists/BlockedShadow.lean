/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.DepthThreeKernel

/-!
# A blocked singleton puts the last residue on the trace line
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
theorem blocked_shadow (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {i : P} (mi : MaxThrough pts h2 hρ {i})
    (lt : d < k) (kill : ∀ x, StrictAt σ {i} (-1) x →
      p^(k-(d+1)) • x = 0)
    {w : Finset P} (ew : Even w.card) (bound : BoundedAt d w (κ w))
    (cap : ordExp p (κ w) ≤ k+1) :
    ∃ a : ℤ, p^k • κ w = a • κ ∅ := by
  have full := trace_full pts h2 hρ hB hv he ez mi
  have line (x : H) (hx : StrictAt σ (∅ : Finset P) (-1) x) :
      p^(k-(d+1)) • x ∈ AddSubgroup.zmultiples z := by
    have loc := strict_span (hK := hK) h2 i (good _ i.2) (by decide : (-1 : ℤ)*(-1)=1)
      hz full hx (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x)
    obtain ⟨c,hc⟩ := AddSubgroup.mem_zmultiples_iff.mp loc
    let G := strictGroup σ (∅ : Finset P) (-1)
    have sub := G.sub_mem (show x ∈ G from hx) (G.zsmul_mem hz c)
    have ht : StrictAt σ {i} (-1) (x-c • z) := by
      refine ⟨sub.1,sub.2.1,fun j hj => ?_⟩
      rw [Finset.mem_singleton.mp hj,map_sub,map_zsmul,hc,sub_self]
    have h := kill _ ht
    have cancel {V : Type} [AddCommGroup V] (a b : V) (n : ℕ)
        (h : n • (a-b) = 0) : n • a = n • b := by rwa [smul_sub,sub_eq_zero] at h
    rw [cancel x (c • z) _ h]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) _) _
  have hx : StrictAt σ (∅ : Finset P) (-1) (p^(d+1) • κ w) := by
    refine ⟨branch_selmer good (ring_away pts h2 hρ hv _) bound,fun g hg => ?_,by simp⟩
    rw [map_nsmul,signed_derivative pts h2 hρ hg (show AtSign w (-1) from .inl ⟨ew,rfl⟩),
      smul_comm]
  have mem := line _ hx
  rw [← mul_smul,← pow_add,Nat.sub_add_cancel lt] at mem
  obtain ⟨c,hc⟩ := AddSubgroup.mem_zmultiples_iff.mp mem
  have sp : ∃ a : ℕ, p^k • κ w = a • z := by
    refine ⟨(c : ZMod (p^(m+1))).val,?_⟩
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p^(m+1))) _ z,ZMod.natCast_zmod_val,
      Int.cast_smul_eq_zsmul,hc]
  have zk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) z
  have zo : addOrderOf z = p^(m+1) := by
    rw [addOrderOf_eq_pow_ordExp zk,le_antisymm (ordExp_le_zmod (N := m+1) _)
      ((trace_full pts h2 hρ hB hv he ez mi).ge.trans (local_le_global i z))]
  have bot : addOrderOf (κ ∅) = p^1 := by
    rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),he]
  have ky : p^1 • p^k • κ w = 0 := by
    rw [← mul_smul,← pow_add,Nat.add_comm 1 k]
    exact (pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _) _).mpr cap
  obtain ⟨a,ha⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (cyclic_layer (p := p) zo (Nat.succ_pos m) ⟨p^m,ez.symm⟩ bot sp ky)
  exact ⟨a,ha.symm⟩

end TauTrack.Corners.InertTwists
