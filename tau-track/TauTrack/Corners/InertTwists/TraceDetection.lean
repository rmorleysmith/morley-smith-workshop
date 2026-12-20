/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SelmerRestriction

/-!
# Simultaneous detection at one auxiliary prime

ChebotarevDeep applies with opposite signs. A point over K has
anti-invariant Kummer class and a rational Selmer class restricts
to an invariant class. The place may avoid any prescribed finite set.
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

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]

omit [Fact q.Prime] in
theorem LocalFamily.detect_pair (h : LocalFamily q W A) (hK : Module.finrank ℚ K = 2)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hn : 1 ≤ n)
    (hu : IsUnit ((p^n : ℕ) : K)) (P : (W⁄K).toAffine.Point)
    (s : W.selmerGroup (placeEmb (K := ℚ)) (p^n))
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hB : B.Finite) :
    let c := (W⁄K).kummerMap (p^n) hu P
    let t := W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^n) s.1
    ∃ ℓ : KolyvaginPlacePow K W p n, ℓ.v ∉ B ∧
      ordExp p (locAtPow W p n ℓ c) = ordExp p c ∧
      ordExp p (locAtPow W p n ℓ t) = ordExp p t := by
  intro c t
  obtain ⟨τ, -, hτ, hτ2, hτne⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 n
  refine exists_kolyvaginPlacePow_ordExp_eq_pair σ W p hn hK h2 (h.image p h2)
    hτ hτ2 hτne c t (δ₁ := -1) (δ₂ := 1) (by simp) (by simp) ?_ ?_ B hB
  · rw [neg_one_smul]
    exact kummer_anti hK σ W h.points h2 n hτ hu P
  · rw [one_smul]
    exact galoisConj_torsionRes_sepEquiv σ W (p^n) τ s.1

omit [IsTotallyComplex K] [IsGalois ℚ K] [Fact q.Prime] in
private theorem cancel_power (h : LocalFamily q W A) (hK : Module.finrank ℚ K = 2)
    (h2 : p ≠ 2) {T : (W⁄K).toAffine.Point} (ht : p^m • T = 0) : T = 0 := by
  induction m with
  | zero => simpa using ht
  | succ m ih =>
    rw [pow_succ', mul_smul] at ht
    exact ih (torsion_over_K_eq_zero hK h2 (h.image p h2) _ ht)

omit [IsTotallyComplex K] [IsGalois ℚ K] [Fact q.Prime] in
theorem LocalFamily.detect_depth (h : LocalFamily q W A) (hK : Module.finrank ℚ K = 2)
    (h2 : p ≠ 2) (hu : IsUnit ((p^n : ℕ) : K)) (P : (W⁄K).toAffine.Point)
    (ℓ : KolyvaginPlacePow K W p n)
    (he : ordExp p (locAtPow W p n ℓ ((W⁄K).kummerMap (p^n) hu P)) =
      ordExp p ((W⁄K).kummerMap (p^n) hu P)) (hm : m ≤ n) :
    (∃ Q, p^m • Q = P) ↔ ∃ Q, p^m • Q = (W⁄K).toAffine.pointMap (ℓ.w.adicCompletion K) P := by
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨_, (map_nsmul _ _ _).symm⟩
  rintro ⟨Q,hQ⟩
  let c := (W⁄K).kummerMap (p^n) hu P
  have hz : p^(n-m) • locAtPow W p n ℓ c = 0 := by
    change p^(n-m) • (W⁄K).torsionRes (localization ℓ.w) (p^n)
      ((W⁄K).kummerMap (p^n) hu P) = 0
    rw [torsionRes_kummerMap, ← map_nsmul, ← hQ, ← mul_smul, ← pow_add, Nat.sub_add_cancel hm]
    exact (WeierstrassCurve.kummerMap_eq_zero_iff _).mpr ⟨Q,rfl⟩
  rw [pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) _), show ordExp p (locAtPow W p n ℓ c) =
      ordExp p c from he, ← pow_nsmul_eq_zero_iff_ordExp_le
        (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) c)] at hz
  unfold c at hz
  rw [← map_nsmul, WeierstrassCurve.kummerMap_eq_zero_iff] at hz
  obtain ⟨R,hR⟩ := hz
  refine ⟨R, sub_eq_zero.mp (cancel_power (m := n-m) h hK h2 ?_)⟩
  rw [smul_sub, ← mul_smul, ← pow_add, Nat.sub_add_cancel hm, hR, sub_self]

omit [Fact q.Prime] in
/-- At this one place, testing all powers up to n works for the given
point. All annihilating powers of the given Selmer class are preserved too. -/
theorem LocalFamily.one_place (h : LocalFamily q W A) (hK : Module.finrank ℚ K = 2)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hn : 1 ≤ n)
    (P : (W⁄K).toAffine.Point) (s : W.selmerGroup (placeEmb (K := ℚ)) (p^n))
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hB : B.Finite) :
    ∃ ℓ : KolyvaginPlacePow K W p n, ℓ.v ∉ B ∧
      (∀ m ≤ n, (∃ Q, p^m • Q = P) ↔
        ∃ Q, p^m • Q = (W⁄K).toAffine.pointMap (ℓ.w.adicCompletion K) P) ∧
      (∀ r : ℕ, p^r • s = 0 ↔
        p^r • locAtPow W p n ℓ (W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^n) s.1) = 0) := by
  have hu : IsUnit ((p ^ n : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit
  obtain ⟨ℓ,hℓ,he,hs⟩ := h.detect_pair hK σ h2 hn hu P s hB
  refine ⟨ℓ,hℓ,fun _ hm => h.detect_depth hK h2 hu P ℓ he hm,?_⟩
  intro r
  rw [pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n)
      (locAtPow W p n ℓ (W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^n) s.1))), hs,
    ← pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) _),
    ← map_nsmul]
  change p^r • s = 0 ↔ W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^n) (p^r • s).1 = 0
  constructor
  · intro hz
    rw [hz, AddSubgroup.coe_zero, map_zero]
  intro hz
  exact Subtype.ext (torsionRes_sepEquiv_injective_pow hK σ W h2 n (hz.trans (map_zero _).symm))

end TauTrack.Corners.InertTwists
