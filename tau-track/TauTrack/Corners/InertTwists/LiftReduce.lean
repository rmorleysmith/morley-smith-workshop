/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LiftAdjust

/-!
# Preserve the singular direction after removing a pair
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
set_option synthInstance.maxHeartbeats 300000

local notation "L" => locAtPow W p (m+1)

local notation "H" => UpperH K W p m
variable {F : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {t i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m}

omit [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] hp in
private theorem local_correction {V : Type*} [AddCommGroup V] {n : ℕ} [Module (ZMod n) V]
    (U : Submodule (ZMod n) V) (x y z : V) (a b : ℤ)
    (part : ∃ e : V, p • e = 0 ∧ x - e ∈ U) (sing : x ∉ U) (uy : y ∈ U) (uz : z ∈ U) :
    (∃ e : V, p • e = 0 ∧ x - a • y - b • z - e ∈ U) ∧ x - a • y - b • z ∉ U := by
  obtain ⟨e,ke,ue⟩ := part
  refine ⟨⟨e,ke,?_⟩,lift_not_mem U (lift_not_mem U sing uy a) uz b⟩
  rw [sub_right_comm (_ - _) _ e, sub_right_comm x _ e]
  exact lift_mem U (lift_mem U ue uy a) uz b

include hK h2 good in
theorem LiftPair.next (h : LiftPair σ t F i j y z d)
    (hr : r ∉ insert j (insert i F)) (u : SilentLift σ t F r x)
    (ex : ordExp p x ≤ d+1) : ∃ v, SilentLift σ t (insert j (insert i F)) r v := by
  have ri : r ≠ i := fun e => hr (by simp [e])
  have rj : r ≠ j := fun e => hr (by simp [e])
  have rf : r ∉ F := fun a => hr (by simp [a])
  have hi : i ∉ F := fun a => h.first (by simp [a])
  have hj : j ∉ F := fun a => h.second (by simp [a])
  have sub := u.strict
  have ax : AwayAt (insert r F) (p • x) := u.away.mono (Finset.Subset.refl _) p
  have px : ordExp p (p • x) ≤ d := by
    rw [show p • x = p^1 • x by rw [pow_one],ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    omega
  obtain ⟨a,b,zero⟩ := h.clear (hK := hK) h2 (good := good) sub.2.1 ax
    (by simp [ri.symm,hi]) (by simp [rj.symm,hj]) px
  let A := insert r (insert j (insert i F))
  have ay : AwayAt A y := h.left.away.enlarge (by intro k hk; simp only [A,Finset.mem_insert] at hk ⊢; tauto)
  have az : AwayAt A z := h.right.away.enlarge (by intro k hk; simp only [A,Finset.mem_insert] at hk ⊢; tauto)
  have ax' : AwayAt A x := u.away.enlarge (by intro k hk; simp only [A,Finset.mem_insert] at hk ⊢; tauto)
  have uy := h.left.away.unramified (t := r) (by simp [ri,rf]) (good _ r.2) le_rfl
  have uz := h.right.away.unramified (t := r) (by simp [rj,rf]) (good _ r.2) le_rfl
  have stable := local_correction (p := p) (unramifiedAtPow W p (m+1) r.1)
    (L r.1 x) (L r.1 y) (L r.1 z) a b u.part u.sing uy uz
  refine ⟨x - a • y - b • z,(u.fixed.reduce h.left.fixed a).reduce h.right.fixed b,
    (ax'.reduce ay a).reduce az b,?_,?_,?_,?_⟩
  · rw [map_sub,map_sub,map_zsmul,map_zsmul,u.zero,h.left.zero,h.right.zero]; simp
  · let G := strictGroup σ F 1
    rw [lift_distrib,lift_distrib]
    have mem : p • x - a • (p • y) - b • (p • z) ∈ G :=
      G.sub_mem (G.sub_mem sub (G.zsmul_mem h.left.strict a)) (G.zsmul_mem h.right.strict b)
    refine ⟨mem.1,mem.2.1,fun k hk => ?_⟩
    by_cases hs : k ∈ F
    · exact mem.2.2 k hs
    apply zero k
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk ⊢
    tauto
  · rw [map_sub,map_sub,map_zsmul,map_zsmul]
    exact stable.1
  · rw [map_sub,map_sub,map_zsmul,map_zsmul]
    exact stable.2

end TauTrack.Corners.InertTwists
