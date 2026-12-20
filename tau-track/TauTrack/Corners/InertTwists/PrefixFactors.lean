/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PairFactors

/-!
# All successful prefixes remove the same invariant factors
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
local notation "c₀" => invFactorExp p G₀

variable {N : ℕ}

theorem prefix_factors (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (f : ℕ → Finset P)
    (walk : ∀ n < N, Even (f n).card ∧ MaxThrough pts h2 hρ (f n) ∧
      0 < ordExp p (κ (f n)) ∧ MaxPair pts h2 hρ (f n) (f (n+1))) (start : f 0 = ∅) (n : ℕ) (hn : n ≤ N) :
    (f n).card = 2*n ∧
      ∀ j, c₀ (2*n+j) = invFactorExp p (strictGroup σ (f n) 1) j := by
  induction n with
  | zero => rw [start,Nat.mul_zero]; exact ⟨rfl, fun j => by rw [Nat.zero_add]⟩
  | succ n ih =>
    obtain ⟨hc,hfac⟩ := ih (by omega)
    obtain ⟨hs,ms,pos,pair⟩ := walk n hn
    have hshift := (max_pair_factors pts h2 hρ hB hv hs ms pos pair).2
    constructor
    · obtain ⟨i,r,⟨hi,-⟩,hr,ht,-⟩ := pair
      rw [ht,Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem hi,hc]
      omega
    intro j
    rw [show 2*(n+1)+j = 2*n+(j+2) by omega,hfac,hshift]

/-- A single path of length N settles the numerical equality at
every earlier even size. Its primes need not be reused. -/
theorem prefix_jumps (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (f : ℕ → Finset P)
    (walk : ∀ n < N, Even (f n).card ∧ MaxThrough pts h2 hρ (f n) ∧
      0 < ordExp p (κ (f n)) ∧ MaxPair pts h2 hρ (f n) (f (n+1))) (start : f 0 = ∅) (n : ℕ) (hn : n < N) :
    M₀ (2*n+2) = M₀ (2*n) + c₀ (2*n) := by
  obtain ⟨hc,hfac⟩ := prefix_factors pts h2 hρ hB hv f walk start n hn.le
  obtain ⟨hs,ms,pos,pair⟩ := walk n hn
  have eq := (max_pair_factors pts h2 hρ hB hv hs ms pos pair).1
  rw [hc,← hfac,Nat.add_zero] at eq
  exact eq

theorem prefix_universal (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (f : ℕ → Finset P)
    (walk : ∀ n < N, Even (f n).card ∧ MaxThrough pts h2 hρ (f n) ∧
      0 < ordExp p (κ (f n)) ∧ MaxPair pts h2 hρ (f n) (f (n+1))) (start : f 0 = ∅)
    {s : Finset P} (hs : Even s.card) (ms : MaxThrough pts h2 hρ s)
    (lt : s.card < 2*N) (avoid : Finset P) :
    ∃ r ∉ avoid, Reaches pts h2 hρ s r := by
  obtain ⟨n,hc⟩ := hs
  rw [← two_mul] at hc
  have h := prefix_jumps pts h2 hρ hB hv f walk start n (by omega)
  have pos := (walk 0 (by omega)).2.2.1
  rw [start] at pos
  exact reaches_of_factor pts h2 hρ hB hv (hc.symm ▸ even_two_mul n) ms
    (pos.trans_le (ms ∅ (by simp))) (by rw [hc]; exact h.le) avoid

end TauTrack.Corners.InertTwists
