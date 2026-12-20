/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SignedSize

/-!
# Adding the positive and negative contributions to the quadratic count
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1

local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

/-- A strict class of order at least p^d buys two factors of
p^d at any maximizing parent of the other sign. -/
theorem strict_square (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} {δ : ℤ} (fs : AtSign s δ)
    (ms : MaxThrough pts h2 hρ s) (pos : 0 < ordExp p (κ s))
    {x : UpperH K W p m} (hx : StrictAt σ s (-δ) x) (ex : d ≤ ordExp p x) :
    p^(2*d) ∣ Nat.card (strictGroup σ s (-δ)) := by
  by_cases hd : d = 0
  · simp [hd]
  obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have nx := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) x)).not.mp (by omega)
  obtain ⟨a,⟨z,hz,ez⟩,kill⟩ := strict_top hx nx
  have le := ex.trans (ordExp_le_of_pow_nsmul (kill _ hx))
  obtain ⟨i,_,r,_,_,_,_,e,-⟩ := strict_split pts h2 hρ hB hv fs ej ms hz ez kill ∅
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← Nat.card_congr e.toEquiv,Nat.card_prod,Nat.card_prod,
    Nat.card_eq_fintype_card (α := ZMod _),ZMod.card,← pow_add]
  exact (pow_dvd_pow p (by omega : 2*d ≤ a+1+(a+1))).trans (dvd_mul_right _ _)

omit [IsTotallyComplex K] [W.IsElliptic] in
theorem trace_factor {i : P} {z : UpperH K W p m}
    (hz : StrictAt σ (∅ : Finset P) (-1) z) (ez : ordExp p (L i.1 z) = m+1) :
    p^(m+1) * Nat.card (strictGroup σ {i} (-1)) ∣ Nat.card G₁ := by
  let f := strictLoc σ (∅ : Finset P) (-1) i
  let e : strictGroup σ {i} (-1) ≃ f.ker :=
    { toFun x := ⟨⟨x.val,x.property.1,x.property.2.1,by simp⟩,
        x.property.2.2 i (Finset.mem_singleton_self _)⟩
      invFun x := ⟨x.val.val,x.val.property.1,x.val.property.2.1,fun j hj => by
        rw [Finset.mem_singleton.mp hj]; exact x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hr := addOrderOf_dvd_natCard (⟨L i.1 z,⟨⟨z,hz⟩,rfl⟩⟩ : f.range)
  rw [← AddSubgroup.addOrderOf_coe] at hr
  change addOrderOf (L i.1 z) ∣ _ at hr
  rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _),ez] at hr
  rw [← AddSubgroup.card_ker_mul_card_range f, Nat.card_congr e,mul_comm]
  exact Nat.mul_dvd_mul_left _ hr

include hK h2 in
theorem joint_dvd {i : P} {z : UpperH K W p m}
    (hz : StrictAt σ (∅ : Finset P) (-1) z) (ez : ordExp p (L i.1 z) = m+1)
    (pos : p^(2*d) ∣ Nat.card G₀) (neg : p^(2*b) ∣ Nat.card (strictGroup σ {i} (-1))) :
    p^(m+1+2*(d+b)) ∣ Nat.card S := by
  have count : Nat.card S = Nat.card G₀ * Nat.card G₁ := by
    rw [signed_size (hK := hK) (σ := σ) (B := B) h2,
      natCard_eq_pow_lenExp (p := p) (N := m+1) G₀ (fun x => strict_kill x),
      natCard_eq_pow_lenExp (p := p) (N := m+1) G₁ (fun x => strict_kill x),
      pow_add p (lenExp p G₀) (lenExp p G₁)]
  rw [count,show m+1+2*(d+b) = 2*d+(m+1+2*b) by omega,
    pow_add p (2*d) _,pow_add p (m+1) (2*b)]
  exact Nat.mul_dvd_mul pos ((Nat.mul_dvd_mul_left _ neg).trans (trace_factor hz ez))

end TauTrack.Corners.InertTwists
