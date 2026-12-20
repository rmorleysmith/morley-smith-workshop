/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FirstSquare
public import TauTrack.Corners.InertTwists.QuadraticTest

/-!
# Lower bounds over the quadratic field from derivative data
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
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


local notation "M₀" => peak (m := m) T h2 hρ
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

/-- Rank one contributes exactly the divided trace coordinate. -/
theorem ReadySource.quadratic_data (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    (∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w) ∧
    ordExp p (κ ∅) = 1 ∧
    (∃ z, StrictAt σ (∅ : Finset P) (-1) z ∧ p^m • z = κ ∅) ∧
    Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))) = p^(m+1) * X₀ ∧
    X₀ ∣ p^(2*m) := by
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w :=
    fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w
  obtain ⟨Q,hQ⟩ := hdv
  have he := bottom_order (m := m) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    ⟨(2 : ℤ) • Q,by rw [smul_comm,hQ]⟩
  obtain ⟨-,hs,upper⟩ := kolyvagin_deep_over_K_of_vanishing hK hd σ W h2
    (fun w j => h.all_places hK hu _ (ho.pow_right j) w) hρ D.finite_excluded
    (by decide : (-1 : ℤ) * -1 = 1) T (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
  let R := (2 : ℤ) • Q
  have hR := trace_negative (m := m) (σ := σ) (hK := hK) h.points h2 R
  refine ⟨hv,he,⟨traceClass W p m R,⟨hR.1,?_,by simp⟩,
    trace_bottom T h2 hρ (by unfold R; rw [smul_comm,hQ])⟩,hs _,upper _⟩
  intro g hg
  rw [neg_one_zsmul,hR.2.2 g hg]

/-- All trace depths. In particular a visible primitive pair suffices,
even with neither singleton certified maximal. -/
theorem ReadySource.quadratic_of_visible (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {w : Finset P} (hw : ordExp p (κ w) = m+1)
    (early : w.card ≤ 2 ∨ (Even w.card ∧
      ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ M₀ 1))
    (vis : VisibleSupport T h2 hρ w) : X₀ = p^(2*m) := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,hs,upper⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have lower := TauTrack.Corners.InertTwists.quadratic_of_visible T h2 hρ
    D.finite_excluded hv he hz ez hw early vis
  rw [hs,pow_add p (m+1) (2*m)] at lower
  exact Nat.dvd_antisymm upper ((Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)).mp lower)

/-- At every depth a visible minimal rise supplies a square, independently
of the rational primary count and the dimension of the negative part. -/
theorem ReadySource.quadratic_first_square (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {u : Finset P} (rise : 1 < ordExp p (κ u))
    (vis : ∀ w ⊆ u, Even w.card → 2 ≤ w.card → 1 < ordExp p (κ w) →
      (∀ t ⊂ w, ordExp p (κ t) ≤ 1) → VisibleSupport T h2 hρ w) : p^2 ∣ X₀ := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,hs,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have lower := TauTrack.Corners.InertTwists.quadratic_first_square T h2 hρ
    D.finite_excluded hv he hz ez rise vis
  rw [hs,pow_add p (m+1) (2*1),mul_one] at lower
  exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)).mp lower

end TauTrack.Corners.InertTwists
