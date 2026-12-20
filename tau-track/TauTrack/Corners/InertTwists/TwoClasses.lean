/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FixedSelmer

/-!
# Counting a kernel and an image in the rational Selmer group

Drop one level over K, descend the fixed class, then count at the original
level m. One localization suffices to separate the two cyclic subgroups.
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

abbrev UpperH (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve ℚ)
    (p m : ℕ) := H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p^(m+1)))

def upRestriction (σ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ)
    (p m : ℕ) [Fact p.Prime] :
    W.selmerGroup (placeEmb (K := ℚ)) (p^m) →+ UpperH K W p m :=
  (h1PowIncl (W⁄K) (p := p) (Nat.le_succ m)).comp
    ((W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^m)).comp
      (W.selmerGroup (placeEmb (K := ℚ)) (p^m)).subtype)

theorem lift_fixed_multiple (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    {x : UpperH K W p m} (hx : galoisConj ℚ K σ W (p^(m+1)) g x = x)
    (hs : p • x ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))) :
    ∃ a, upRestriction σ W p m a = p • x := by
  have ht := torsion_over_K_eq_zero hK h2 hρ
  have hk : p^m • (p • x) = 0 := by
    rw [← mul_smul, ← pow_succ]
    exact pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _
  have hu : IsUnit ((p^m : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero m hp.out.ne_zero)).isUnit
  obtain ⟨z,hz⟩ := h1PowIncl_surj_of_pow_nsmul_eq_zero (W⁄K) (Nat.le_succ m) hu ht hk
  have hf : galoisConj ℚ K σ W (p^m) g z = z := by
    apply h1PowIncl_injective_of_torsion_eq_zero (W⁄K) (Nat.le_succ m) ht
    rw [← galoisConj_h1PowIncl σ W (Nat.le_succ m) g, hz, map_nsmul, hx]
  have he : z ∈ selmerSpacePow W p m :=
    (h1PowIncl_mem_selmerSpacePow_iff (Nat.le_succ m) z).mpr
      (hz.symm ▸ (AddSubgroup.mem_toZModSubmodule _).mpr hs)
  obtain ⟨a,ha⟩ := fixed_selmer_lift hK σ W ((hp.out.odd_of_ne_two h2).pow) hg z
    ((AddSubgroup.mem_toZModSubmodule _).mp he) hf
  exact ⟨a,(congrArg (h1PowIncl (W⁄K) (p := p) (Nat.le_succ m)) ha).trans hz⟩

private theorem order_multiple {V : Type*} [AddCommGroup V] [Module (ZMod (p^(m+1))) V]
    {x : V} (hx : ordExp p x = m+1) : addOrderOf (p • x) = p^m := by
  have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x
  have he := ordExp_nsmul_pow hk 1
  rw [pow_one, hx, Nat.add_sub_cancel] at he
  rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (p • x)), he]

omit [IsGalois ℚ K] [W.IsElliptic] in
theorem lower_of_separated (ℓ : KolyvaginPlacePow K W p (m+1))
    {x y : UpperH K W p m} (hx : ordExp p x = m+1)
    (hz : p • locAtPow W p (m+1) ℓ x = 0)
    (hy : ordExp p (locAtPow W p (m+1) ℓ y) = m+1)
    {a b : W.selmerGroup (placeEmb (K := ℚ)) (p^m)}
    (ha : upRestriction σ W p m a = p • x) (hb : upRestriction σ W p m b = p • y) :
    p^(2*m) ∣ selmerSize W (p^m) := by
  let f := (locAtPow W p (m+1) ℓ).toAddMonoidHom.comp (upRestriction σ W p m)
  have hfa : f a = 0 := by
    change locAtPow W p (m+1) ℓ (upRestriction σ W p m a) = 0
    rw [ha, map_nsmul, hz]
  have hfb : f b = p • locAtPow W p (m+1) ℓ y := by
    change locAtPow W p (m+1) ℓ (upRestriction σ W p m b) = _
    rw [hb, map_nsmul]
  have hk := addOrderOf_dvd_natCard (⟨a,hfa⟩ : f.ker)
  have hr := addOrderOf_dvd_natCard (⟨f b,b,rfl⟩ : f.range)
  rw [← AddSubgroup.addOrderOf_coe] at hk hr
  change addOrderOf (f b) ∣ _ at hr
  rw [hfb, order_multiple hy] at hr
  have hd : addOrderOf (p • x) ∣ addOrderOf a :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [← ha, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
  rw [order_multiple hx] at hd
  change _ ∣ Nat.card (W.selmerGroup (placeEmb (K := ℚ)) (p^m))
  rw [← AddSubgroup.card_ker_mul_card_range f, two_mul, pow_add]
  exact Nat.mul_dvd_mul (hd.trans hk) hr

end TauTrack.Corners.InertTwists
