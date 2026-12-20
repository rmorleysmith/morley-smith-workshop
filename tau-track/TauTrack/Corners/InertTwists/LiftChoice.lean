/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LiftAdjust

/-!
# Either one detector suffices or two give independent readings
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

/-- For every remaining detector, some lift with the indicated support. -/
def LiftFamily (σ : K →ₐ[ℚ] SeparableClosure ℚ) (t : P) (F : Finset P)
    (u : H) : Prop :=
  ∀ r ∉ insert t F, L r.1 u ≠ 0 → ∃ y, SilentLift σ t F r y

open private bounded_max from TauTrack.Corners.InertTwists.LevelMaximum

theorem lift_choice (hB : B.Finite) (he : ordExp p (κ ∅) = 1)
    (hx : FixedProbe σ t F x) (fam : LiftFamily σ t F (κ ∅)) :
    ∃ (i j : P) (y z : H) (d : ℕ), LiftPair σ t F i j y z d ∧
      ordExp p x ≤ d ∧ ∀ r ∉ insert t F, L r.1 (κ ∅) ≠ 0 →
        ∃ v, SilentLift σ t F r v ∧ ordExp p v ≤ d+1 := by
  have nx : x ≠ 0 := fun eq => hx.ne (by rw [eq,map_zero])
  obtain ⟨b,eb⟩ := Nat.exists_eq_succ_of_ne_zero ((ordExp_eq_zero_iff
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x)).not.mpr nx)
  obtain ⟨r,hr,det,er⟩ := fixed_outside pts h2 hρ hB he hx.fixed (insert t F)
  obtain ⟨v,hv⟩ := fam r hr det
  have big := lift_above (hK := hK) h2 hρ (good := good)
    hx.fixed hx.away hx.kill hx.zero eb hr (er.trans eb) hv
  let A : Set H := {v | ∃ i ∉ insert t F, SilentLift σ t F i v}
  obtain ⟨y,⟨i,hi,hy⟩,top⟩ := bounded_max (ordExp p) A v ⟨r,hr,hv⟩ (m+1)
    (fun _ => ordExp_le_zmod (N := m+1) _)
  have le := big.trans_le (top v ⟨r,hr,hv⟩)
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p y ≠ 0)
  have pos : 0 < d := by omega
  have cap (v : H) (e : ordExp p v ≤ d+1) : ordExp p (p • v) ≤ d := by
    rw [show p • v = p^1 • v by rw [pow_one],ordExp_nsmul_pow
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    omega
  have next (l : P) (hl : l ∉ insert t F) (ne : L l.1 (κ ∅) ≠ 0) :
      ∃ v, SilentLift σ t F l v ∧ ordExp p v ≤ d+1 := by
    obtain ⟨u,hu⟩ := fam l hl ne
    exact ⟨u,hu,(top u ⟨l,hl,hu⟩).trans ed.le⟩
  by_cases full : ordExp p (L i.1 (p • y)) = d
  · exact ⟨i,i,y,y,d,⟨hy,hy,hi,hi,.inl rfl,⟨cap y ed.le,cap y ed.le⟩,pos,full,full⟩,
      by omega,next⟩
  have lt := lt_of_le_of_ne ((local_le_global i _).trans (cap y ed.le)) full
  obtain ⟨j,hj,dj,ej⟩ := fixed_outside pts h2 hρ hB he hy.fixed (insert i (insert t F))
  have hj' : j ∉ insert t F := fun a => hj (Finset.mem_insert_of_mem a)
  obtain ⟨z,hz,oz⟩ := next j hj' dj
  have cross := lift_cross (hK := hK) h2 hρ (good := good) hy hz
    (fun a => hi (Finset.mem_insert_of_mem a)) (by grind) pos ed.le oz (ej.trans ed)
  have step (l : P) (w : H) (ew : ordExp p (L l.1 w) = d+1) :
      ordExp p (L l.1 (p • w)) = d := by
    rw [map_nsmul,show p • L l.1 w = p^1 • L l.1 w by rw [pow_one],
      ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),ew]
    omega
  exact ⟨i,j,y,z,d,⟨hy,hz,hi,hj',.inr lt,⟨cap y ed.le,cap z oz⟩,pos,
    step j y (ej.trans ed),step i z cross⟩,by omega,next⟩

end TauTrack.Corners.InertTwists
