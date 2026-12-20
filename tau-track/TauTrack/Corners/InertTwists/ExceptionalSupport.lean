/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SilentTower

/-!
# An exceptional even derivative inside the given witness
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
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "P" => KolyvaginPlacePowAway K W p (1+1) B
local notation "κ" => ringClassKappa (m := 1) pts h2 hρ

variable {b k : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (1+1)
local notation "D" => deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) pts

/-- At valuation one, a primitive witness with flat singletons and
small negative part contains a primitive even support. Every K-point
is locally invisible at its primes and the derivative is a unit
multiple of the divided trace modulo p². -/
theorem exceptional_support (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(1+1)) w)
    (he : ordExp p (κ ∅) = 1) (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p 1 1))
    (hc : Nat.card W.toAffine.Point = 2) {Q : (W⁄K).toAffine.Point} (hQ : p^1 • Q = Y)
    {u : Finset P} (hu : ordExp p (κ u) = 2) :
    ∃ w ⊆ u, Even w.card ∧ 2 ≤ w.card ∧ ordExp p (κ w) = 2 ∧
      (∀ i ∈ w, ∀ R : (W⁄K).toAffine.Point, locAtPow W p (1+1) i.1 (traceClass W p 1 R) = 0) ∧
      (∀ t ⊆ w, Odd t.card → ∃ a, p^(1+1) • a = (D).derivativePoint t) ∧
      ∃ c : ℤ, ¬ (p : ℤ) ∣ c ∧ κ w = c • traceClass W p 1 Q := by
  let F := u.powerset.filter (fun t => 1 < ordExp p (κ t))
  have hF : u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
    by rw [hu]; decide⟩
  obtain ⟨w,hw,hmin⟩ := F.exists_min_image Finset.card ⟨u,hF⟩
  obtain ⟨hsub,hgt⟩ := Finset.mem_filter.mp hw
  have sw := Finset.mem_powerset.mp hsub
  have ow : ordExp p (κ w) = 1+1 := le_antisymm (ordExp_le_zmod (N := 1+1) _) hgt
  have low (t : Finset P) (ht : t ⊂ w) : ordExp p (κ t) ≤ 1 := by
    by_contra! hn
    exact (Finset.card_lt_card ht).not_ge (hmin t (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans ht.1 sw),hn⟩))
  have h (R : (W⁄K).toAffine.Point) :=
    trace_support pts h2 hρ hB hv he flat small hc R ow (by decide) low
  have hz (i : P) (hi : i ∈ w) (R : (W⁄K).toAffine.Point) : L i.1 (traceClass W p 1 R) = 0 := by
    simpa only [Nat.sub_self,pow_zero,one_smul] using (h R).2.2.2 i hi
  have st := silent_tower pts h2 hρ hB hv he flat small hc hQ (w := w) (fun i hi => hz i hi Q)
  refine ⟨w,sw,(h Q).1,(h Q).2.1,ow,hz,?_,?_⟩
  · intro t ht ot
    have hx := (st t ht).2.1 ot
    unfold ringClassKappa at hx
    dsimp only at hx
    rwa [derivative_zero_iff] at hx
  obtain ⟨c,hc'⟩ := (st w (Finset.Subset.refl _)).2.2.1
  refine ⟨c,?_,hc'⟩
  rintro ⟨d,rfl⟩
  have hn := (ring_primitive_iff pts h2 hρ w).mpr ((full_at pts h2 hρ).mp ow)
  apply hn
  rw [hc',mul_comm,mul_smul,natCast_zsmul,smul_comm (p^1) d,← mul_smul,← pow_succ,
    pow_nsmul_eq_zero_of_zmodModule (p := p) (N := 1+1),smul_zero]

end TauTrack.Corners.InertTwists
