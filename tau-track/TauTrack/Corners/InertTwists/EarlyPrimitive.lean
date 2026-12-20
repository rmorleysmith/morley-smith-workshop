/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SilentRecord

/-!
# Bounding the size of a primitive support by the trace depth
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


local notation "M" => peak (m := m) pts h2 hρ

private theorem early_full {a : ℕ → ℕ} (h0 : 1 ≤ a 0)
    (mono : Monotone a) (anti : Antitone fun i => a (i+1) - a i)
    (full : ∃ i, m+1 ≤ a i) : m+1 ≤ a m := by
  have step (j : ℕ) (hj : a j < m+1) : a j < a (j+1) := by
    by_contra! h
    have eq (n : ℕ) : a (j+n) ≤ a j := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have hl := anti (Nat.le_add_right j n)
        rw [← Nat.add_assoc]
        dsimp only at hl
        omega
    obtain ⟨i,hi⟩ := full
    exact hj.not_ge (hi.trans ((mono (Nat.le_add_left i j)).trans (eq i)))
  by_contra! h
  have grow (j : ℕ) (hj : j ≤ m) : j+1 ≤ a j := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      have hl := Nat.le_of_succ_le hj
      exact Nat.succ_le_of_lt ((ih hl).trans_lt (step j ((mono hl).trans_lt h)))
  exact h.not_ge (grow m le_rfl)

/-- By the m-th pair the walk has reached full order. -/
theorem walk_full_by_depth (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u avoid : Finset P} (hu : ordExp p (κ u) = m+1)
    (f : ℕ → Finset P) (walk : ∀ n, (f n).card = 2*n ∧
      EvenMaximum pts h2 hρ avoid (f n) ∧ MaxPair pts h2 hρ (f n) (f (n+1))) :
    ordExp p (κ (f m)) = m+1 := by
  have a (i : ℕ) : M (2*i) = ordExp p (κ (f i)) := by
    rw [← (walk i).1, peak_eq pts h2 hρ (walk i).2.1.2.2.1]
  have h : m+1 ≤ M (2*m) := by
    apply early_full (a := fun i => M (2*i))
    · rw [a]
      exact (walk 0).2.1.2.2.2
    · exact fun _ _ hij => peak_mono pts h2 hρ hB (Nat.mul_le_mul_left _ hij)
    · simpa only [Nat.mul_succ] using walk_antitone pts h2 hρ hB hv f walk
    · exact ⟨u.card,hu.ge.trans (le_peak pts h2 hρ (by omega : u.card ≤ 2*u.card))⟩
  rw [a] at h
  exact le_antisymm (ordExp_le_zmod (N := m+1) _) h

/-- For positive depth an indivisible point can be found at size 2m−1,
independently of the size of the primitive witness used to start. -/
theorem early_primitive (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u avoid : Finset P} (hu : ordExp p (κ u) = m+1)
    (rule : ExchangeCriterion pts h2 hρ avoid u.card)
    (he : 0 < ordExp p (κ ∅)) (hm : 0 < m) :
    ∃ t : Finset P, t.card = 2*m-1 ∧ Disjoint t avoid ∧
      ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint t := by
  obtain ⟨f,-,walk⟩ := max_walk pts h2 hρ hB hv hu rule he
  have e := walk_full_by_depth pts h2 hρ hB hv hu f walk
  obtain ⟨hc,-,ℓ,r,⟨hl,hmax⟩,hr,hv',-⟩ := walk (m-1)
  rw [Nat.sub_add_cancel hm] at hv'
  have hd : Disjoint (f m) avoid := (walk m).2.1.1
  rw [hv'] at hd
  refine ⟨_,?_,Disjoint.mono_left (Finset.subset_insert r _) hd,(full_at pts h2 hρ).mp ?_⟩
  · rw [Finset.card_insert_of_notMem hl,hc]; omega
  exact le_antisymm (ordExp_le_zmod (N := m+1) _)
    (e.ge.trans (hmax _ (by rw [(walk m).1,hc]; omega)))

end TauTrack.Corners.InertTwists
