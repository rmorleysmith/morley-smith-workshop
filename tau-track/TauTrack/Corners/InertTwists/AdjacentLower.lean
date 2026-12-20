/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.AdjacentReadings

/-!
# Each gain occurs twice in the signed count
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

/-- A single child at the adjacent peak suffices. No avoidance
condition, second prime or comparison through two sizes. -/
def AdjacentThrough (n : ℕ) : Prop :=
  ∀ s : Finset P, s.card < n → MaxThrough pts h2 hρ s →
    ∃ j ∉ s, MaxThrough pts h2 hρ (insert j s)

omit hp in
private theorem combine_sites {a b c u v U V : ℕ}
    (h : p^(b+2*c) ∣ v*u) (hu : p^a*u ∣ U) (hv : p^b*v ∣ V) :
    p^(a+2*(b+c)) ∣ U*V := by
  refine dvd_trans ?_ (Nat.mul_dvd_mul hu hv)
  rw [show a+2*(b+c) = a+b+(b+2*c) by omega,pow_add,pow_add p a b,
    show p^a*u*(p^b*v) = p^a*p^b*(v*u) by ring]
  exact Nat.mul_dvd_mul_left _ h

/-- The incoming gain d is counted once more. Every new gain in
the remaining n steps is counted twice. -/
theorem adjacent_tail (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (n : ℕ) {s : Finset P} {δ : ℤ} (fs : AtSign s δ) (ms : MaxThrough pts h2 hρ s)
    (pos : 0 < ordExp p (κ s))
    (steps : AdjacentThrough (m := m) pts h2 hρ (s.card+n))
    {x : UpperH K W p m} (hx : StrictAt σ s δ x)
    (read : ∀ r : P, ordExp p (L r.1 (κ s)) = ordExp p (κ s) → ordExp p (L r.1 x) = d) :
    p^(d+2*(M₀ (s.card+n) - ordExp p (κ s))) ∣
      Nat.card (strictGroup σ s δ) * Nat.card (strictGroup σ s (-δ)) := by
  induction n generalizing s δ x d with
  | zero =>
    rw [Nat.add_zero,peak_eq pts h2 hρ ms,Nat.sub_self,mul_zero,Nat.add_zero]
    obtain ⟨r,-,er⟩ := detect_fresh pts h2 hρ hB s ∅
    exact dvd_mul_of_dvd_left ((dvd_mul_right _ _).trans
      (strict_site_factor hx (read r er))) _
  | succ n ih =>
    obtain ⟨j,hj,mj⟩ := steps s (by omega) ms
    obtain ⟨k,es⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    obtain ⟨r,hr,mr,det,fac⟩ := adjacent_readings pts h2 hρ hB hv fs ms es hj mj ∅
    have hrs : r ∉ s := fun h => hr (Finset.mem_union_left _ h)
    have eq : (insert r s).card+n = s.card+n.succ := by
      rw [Finset.card_insert_of_notMem hrs]; omega
    have le := mr s (Finset.card_le_card (Finset.subset_insert _ _))
    have hy := child_strict pts h2 hρ hv fs es ms hrs
    have hy' : StrictAt σ (insert r s) (-δ) (p^(k+1) • κ (insert r s)) := by
      refine ⟨hy.1,hy.2.1,fun i hi => ?_⟩
      rw [map_nsmul]
      exact bounded_through pts h2 hρ ms es (Finset.card_insert_le _ _) i hi
    have more := ih (d := ordExp p (κ (insert r s)) - (k+1))
      (fs.insert hrs) mr (pos.trans_le le) (eq.symm ▸ steps) hy' (by
        intro i hi
        rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
          (p := p) (N := m+1) _),hi])
    rw [neg_neg,eq] at more
    have next := (le_peak pts h2 hρ
      (show (insert r s).card ≤ s.card+n.succ by omega))
    have incoming := strict_site_factor hx (read r (det.trans es.symm))
    have count := combine_sites more incoming fac
    rwa [show M₀ (s.card+n.succ) - ordExp p (κ s) =
      ordExp p (κ (insert r s)) - (k+1) +
      (M₀ (s.card+n.succ) - ordExp p (κ (insert r s))) by omega]

/-- Start with the divided trace. Its last residue is the bottom class. -/
theorem adjacent_lower (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {n : ℕ} (steps : AdjacentThrough (m := m) pts h2 hρ n) :
    p^(m+1+2*(M₀ n-1)) ∣ Nat.card S := by
  have ms : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  have read (r : P) (det : ordExp p (L r.1 (κ ∅)) = ordExp p (κ ∅)) :
      ordExp p (L r.1 z) = m+1 := by
    rw [he,← ez,map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _)] at det
    omega
  have lower := adjacent_tail pts h2 hρ hB hv n (.inl ⟨by simp,rfl⟩) ms (by omega)
    (by simpa using steps) hz read
  rw [Finset.card_empty,zero_add,he,neg_neg,mul_comm (Nat.card G₁)] at lower
  rw [signed_size (hK := hK) (σ := σ) (B := B) h2, pow_add p (lenExp p G₀) (lenExp p G₁),
    ← natCard_eq_pow_lenExp (p := p) (N := m+1) G₀ (fun x => strict_kill x),
    ← natCard_eq_pow_lenExp (p := p) (N := m+1) G₁ (fun x => strict_kill x)]
  exact lower

end TauTrack.Corners.InertTwists
