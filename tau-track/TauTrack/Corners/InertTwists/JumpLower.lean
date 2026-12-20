/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EdgeOrder

/-!
# One increase gives a square factor in the current kernel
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

variable {b k : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

/-- A largest sibling exists because the *orders* range over a finite interval. -/
theorem largest_sibling {s : Finset P} {i : P} (hi : i ∉ s) :
    ∃ ℓ : P, ℓ ∉ s ∧ ∀ r : P, r ∉ s →
      ordExp p (κ (insert r s)) ≤ ordExp p (κ (insert ℓ s)) := by
  let f := fun r : P => ordExp p (κ (insert r s))
  let t := {r : P | r ∉ s}
  have hf : (f '' t).Finite := (Set.finite_Iic (m+1)).subset (by
    rintro _ ⟨r, -, rfl⟩
    exact ordExp_le_zmod (N := m+1) (κ (insert r s)))
  obtain ⟨ℓ, hl, hm⟩ := Set.Finite.exists_maximalFor' f t hf ⟨i,hi⟩
  exact ⟨ℓ, hl, fun r hr => le_of_not_gt fun h => h.not_ge (hm hr h.le)⟩

/-- Any single observed increase at an even maximum gives a square factor
inside the current rational localization kernel. No assumption about
attainment of the maximum across unrelated supports or the next even size. -/
theorem jump_lower (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (hm : MaxThrough pts h2 hρ s)
    (he : ordExp p (κ s) = k+1) {i : P} (hi : i ∉ s) :
    p^(2*(ordExp p (κ (insert i s)) - (k+1))) ∣ kernelSize σ s := by
  obtain ⟨ℓ, hl, hmax⟩ := largest_sibling pts h2 hρ hi
  have hle := hmax i hi
  by_cases h : ordExp p (κ (insert ℓ s)) ≤ k+1
  · rw [Nat.sub_eq_zero_of_le (hle.trans h), mul_zero, pow_zero]
    exact one_dvd _
  let b := ordExp p (κ (insert ℓ s)) - 1
  have hb : ordExp p (κ (insert ℓ s)) = b+1 := by unfold b; omega
  obtain ⟨r,hr,hz,ho⟩ := new_prime pts h2 hρ hB hs hl
  have hr' : r ∉ s := fun h => hr (Finset.mem_insert_of_mem h)
  have hx := max_support pts h2 hρ hm ℓ hl
  have hy := max_support pts h2 hρ hm r hr'
  rw [he] at hx hy
  have hd := (derivative_pair pts h2 hρ hv hs hl hr (by omega : k < b)
    (hz.trans he) (ho.trans hb) hb.le ((hmax r hr').trans hb.le) hx hy).1
  exact (pow_dvd_pow p (by omega : 2*(ordExp p (κ (insert i s)) - (k+1)) ≤
    2*(b-k))).trans ((dvd_mul_right _ _).trans hd)

theorem singleton_lower_of_order (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (ht : ∀ Q, p^(m+1) • Q ≠ Y) (hdv : ∃ Q, p^m • Q = Y) (i : P) :
    p^(2*(ordExp p (κ {i}) - 1)) ∣ selmerSize W (p^m) := by
  have hm : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  have h := jump_lower pts h2 hρ hB hv (by simp) hm (bottom_order pts h2 hρ ht hdv)
    (Finset.notMem_empty i)
  rwa [kernel_empty] at h

end TauTrack.Corners.InertTwists
