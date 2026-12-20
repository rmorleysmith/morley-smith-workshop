/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RingSingleton
public import TauTrack.Corners.InertTwists.SingletonLower
public import TauTrack.Corners.InertTwists.DerivativePoint

/-!
# One strict primitive singleton gives the square lower bound

Use the opposite signs of the bottom and singleton to choose the
second prime. Only the first singleton has a primitivity hypothesis.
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

theorem ring_primitive_iff (s : Finset (KolyvaginPlacePowAway K W p (m+1) B)) :
    p^m • ringClassKappa pts h2 hρ s ≠ 0 ↔
      ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint s := by
  unfold ringClassKappa
  exact derivative_primitive_iff _ _ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    (torsion_over_K_eq_zero hK h2 hρ) s

theorem bottom_sign {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup) (m : ℕ) :
    galoisConj ℚ K σ W (p^(m+1)) g (ringClassKappa (m := m) pts h2 hρ ∅) =
      -(ringClassKappa (m := m) pts h2 hρ ∅) := by
  let C := deepHeegnerConj hK hd h2 (Nat.succ_pos m) hρ pts hg
  unfold ringClassKappa
  dsimp only
  rw [C.galoisConj_kappa]
  simp

private theorem full_order {V : Type*} [AddCommGroup V] [Module (ZMod (p^(m+1))) V]
    {x : V} (hx : p^m • x ≠ 0) : ordExp p x = m+1 := by
  have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x
  have h := (pow_nsmul_eq_zero_iff_ordExp_le hk m).not.mp hx
  have := ordExp_le_of_pow_nsmul hk
  omega

set_option maxHeartbeats 800000 in
theorem strict_primitive_lower (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (hY : ∀ Q, p^(m+1) • Q ≠ Y)
    (ℓ : KolyvaginPlacePowAway K W p (m+1) B) (hℓ : StrictPrimitive pts h2 hρ ℓ) :
    p^(2*m) ∣ selmerSize W (p^m) := by
  obtain ⟨g,-,hg,hg2,hgn⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  let x := ringClassKappa pts h2 hρ {ℓ}
  let z := ringClassKappa (m := m) pts h2 hρ ∅
  have hx := singleton_fixed pts h2 hρ hg ℓ
  have hz := bottom_sign pts h2 hρ hg m
  have ho : ordExp p x = m+1 := full_order hℓ.1
  obtain ⟨r,hr,hrx,hrz⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ W p
    (Nat.succ_pos m) hK h2 hρ hg hg2 hgn x z (δ₁ := 1) (δ₂ := -1)
    (by simp) (by simp) (by rw [one_smul]; exact hx) (by rw [neg_one_smul]; exact hz)
    _ (hB.insert ℓ.1.v)
  have hn : ℓ.1.w ≠ r.w := fun he =>
    hr (by rw [← KolyvaginPlacePow.w_injective he]; exact Set.mem_insert _ _)
  let u : KolyvaginPlacePowAway K W p (m+1) B := ⟨r,fun h => hr (Set.mem_insert_of_mem _ h)⟩
  have hne : locAtPow W p (m+1) r z ≠ 0 := by
    intro e
    have hz0 := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1)
      z)).mp (hrz.symm.trans (by rw [e]; simp [ordExp]))
    exact bottom_ne pts h2 hρ hY hz0
  exact lower_of_singletons hK h2 hρ hg (ℓ := ℓ.1) (r := r) hn (good _ ℓ.2) (good _ u.2)
    hx (singleton_fixed pts h2 hρ hg u) (singleton_away pts h2 hρ hv ℓ)
    (singleton_away pts h2 hρ hv u) ho hℓ.2 (hrx.trans ho)
    (singleton_singular pts h2 hρ u hne)

end TauTrack.Corners.InertTwists
