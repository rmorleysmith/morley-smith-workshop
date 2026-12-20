/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SilentLift

/-!
# A prescribed rational singularity survives at working depth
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

open private restrict_away from TauTrack.Corners.InertTwists.RationalRelax



include hK h2 good in
theorem probe_restriction (it : t.1.v ≠ i.1.v) (jt : t.1.v ≠ j.1.v)
    {a : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p)}
    (away : IsSelmerAway W p ↑({t.1.v,i.1.v,j.1.v} : Finset _) a)
    (sing : siteLoc W p t.1.v a ∉ siteKummer W p t.1.v) :
    ∃ x : H, FixedReading σ x ∧ AwayAt {t,i,j} x ∧ p • x = 0 ∧ L t.1 x ≠ 0 := by
  have aux : ∃ c : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff (p^1)),
      IsSelmerAway W (p^1) ↑({t.1.v,i.1.v,j.1.v} : Finset _) c ∧
      ¬ IsSelmerAway W (p^1) ↑({i.1.v,j.1.v} : Finset _) c := by
    rw [pow_one]
    refine ⟨a,away,fun h => sing ((mem_siteKummer_iff W p t.1.v a).mpr (h _ ?_))⟩
    rintro ⟨q,hq,eq⟩
    rw [Sum.inl.inj eq] at hq
    rcases Finset.mem_insert.mp hq with e|e
    · exact it e
    exact jt (Finset.mem_singleton.mp e)
  obtain ⟨c,ac,nc⟩ := aux
  have le : 1 ≤ m+1 := Nat.succ_pos m
  let u := h1PowIncl (p := p) W le c
  let v := W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^(m+1)) u
  have ax : IsSelmerAway W (p^(m+1))
      (({t,i,j} : Finset P).image (fun i => i.1.v) : Finset _) u := by
    simp only [Finset.image_insert,Finset.image_singleton]
    intro w hw
    have hz := ac w hw
    unfold u
    unfold toPointH1 at hz ⊢
    rwa [toPointH1_h1PowIncl W le c]
  have av : AwayAt {t,i,j} v := restrict_away σ ({t,i,j} : Finset P) (fun i : P => i.1.v) (fun i : P => i.1.w)
    (unique_lift hK) ax
  have kc : p^1 • c = 0 := nsmul_H1_eq_zero (fun y : W.TorsionCoeff (p^1) =>
    AddSubgroup.torsionBy.nsmul y) c
  replace kc : p • c = 0 := by simpa only [pow_one] using kc
  refine ⟨v,fun g _ => by rw [one_zsmul]; exact galoisConj_torsionRes_sepEquiv σ W _ g u,
    av,?_,?_⟩
  · unfold v u
    rw [← map_nsmul,← map_nsmul,kc,map_zero,map_zero]
  intro zero
  have localAway : AwayAt {i,j} v := by
    intro w hw
    by_cases hh : w = Sum.inl t.1.w
    · rw [hh]
      exact (condition_iff_unramified t.1 (good _ t.2) v).mpr (by rw [zero]; exact Submodule.zero_mem _)
    apply av
    rintro ⟨a,ha,eq⟩
    rw [Finset.image_insert] at ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hh eq.symm
    exact hw ⟨_,ha,eq⟩
  have rat : IsSelmerAway W (p^(m+1)) ↑({i.1.v,j.1.v} : Finset _) u := by
    refine reflect_away hK σ W (show Odd (p^(m+1)) from (hp.out.odd_of_ne_two h2).pow) ?_ localAway
    intro r hr
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hr
    rcases Finset.mem_insert.mp hl with rfl|hl
    · simp [HeightOneSpectrum.under_eq_iff_liesOver.mpr l.1.liesOver]
    · rw [Finset.mem_singleton.mp hl]
      simp [HeightOneSpectrum.under_eq_iff_liesOver.mpr j.1.liesOver]
  apply nc
  intro v hv
  have eq := rat v hv
  unfold u at eq
  unfold toPointH1 at eq ⊢
  rwa [toPointH1_h1PowIncl W le c] at eq

end TauTrack.Corners.InertTwists
