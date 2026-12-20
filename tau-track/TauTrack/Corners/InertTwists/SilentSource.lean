/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrimaryAlternative
public import TauTrack.Corners.InertTwists.ExceptionalSupport

/-!
# A local test inside the supplied primitive derivative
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
local notation "P" => KolyvaginPlacePowAway K W p (1+1) D.excluded
local notation "κ" => ringClassKappa (m := 1) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

/-- At valuation one the two rational outcomes are disjoint. The
exceptional case imposes a local condition on every K-point. -/
theorem ReadySource.exact_or_silent (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(1+1) • Q ≠ D.basePoint) {Q : (W⁄K).toAffine.Point} (hQ : p^1 • Q = D.basePoint)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p 1 1))
    {u : Finset P}
    (last : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) T).derivativePoint u) :
    (selmerSize W (p^1) = p^2 ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = p^2 ∧
      PairedLayer p (AddCommGroup.primaryComponent W.sha p)) ∨
    (Nat.card (AddCommGroup.primaryComponent W.sha p) = 1 ∧
      ∃ w ⊆ u, Even w.card ∧ 2 ≤ w.card ∧ ordExp p (κ w) = 2 ∧
      (∀ i ∈ w, ∀ R : (W⁄K).toAffine.Point, locAtPow W p (1+1) i.1 (traceClass W p 1 R) = 0) ∧
      (∀ t ⊆ w, Odd t.card → ∃ a, p^(1+1) • a =
        (deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) T).derivativePoint t) ∧
      ∃ c : ℤ, ¬ (p : ℤ) ∣ c ∧ κ w = c • traceClass W p 1 ((2 : ℤ) • Q)) := by
  rcases D.primary_alternative hc σ h2 hρ h hu ht ⟨Q,hQ⟩ (by decide) with ha | ⟨flat,hx⟩
  · exact .inl ha
  have hone : Nat.card (AddCommGroup.primaryComponent W.sha p) = 1 := by
    simp only [Nat.sub_self,pow_zero,one_smul] at hx
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (hx x).trans (hx y).symm⟩,⟨0⟩⟩
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(1+1)) w :=
    fun w => h.all_places hK hu _ (ho.pow_right (1+1)) w
  have he := bottom_order (m := 1) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    ⟨(2 : ℤ) • Q,by rw [smul_comm,hQ]⟩
  have hh := (full_at (m := 1) T h2 hρ).mpr last
  exact .inr ⟨hone,exceptional_support T h2 hρ D.finite_excluded hv he flat small h.points
    (Q := (2 : ℤ) • Q) (by rw [smul_comm,hQ]) hh⟩

/-- A different point may certify each prime. At most one prime
of the witness can be left untested. -/
theorem ReadySource.exact_of_visible (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(1+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^1 • Q = D.basePoint)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p 1 1))
    {u : Finset P}
    (last : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) T).derivativePoint u)
    (visible : ∀ i ∈ u, ∀ j ∈ u, i ≠ j →
      ∃ R : (W⁄K).toAffine.Point, locAtPow W p (1+1) i.1 (traceClass W p 1 R) ≠ 0 ∨
        locAtPow W p (1+1) j.1 (traceClass W p 1 R) ≠ 0) :
    (selmerSize W (p^1) = p^2 ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = p^2 ∧
      PairedLayer p (AddCommGroup.primaryComponent W.sha p)) := by
  obtain ⟨Q,hQ⟩ := hdv
  rcases D.exact_or_silent hc σ h2 (h.image p h2) h hu ht hQ small last with ha | ⟨-,w,hw,-,hc2,-,hz,-⟩
  · exact ha
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hc2
  obtain ⟨R,hR⟩ := visible i (hw hi) j (hw hj) hij
  exact (hR.elim (fun hn => hn (hz i hi R)) (fun hn => hn (hz j hj R))).elim

end TauTrack.Corners.InertTwists
