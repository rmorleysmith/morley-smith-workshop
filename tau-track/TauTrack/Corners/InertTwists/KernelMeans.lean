/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EarlyPrimitive

/-!
# The arithmetic–harmonic invariant and log-convexity of kernel sizes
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


omit [IsGalois ℚ K] [IsTotallyComplex K] in
/-- A rational form of the arithmetic–harmonic iteration invariant.
The second identity uses the square of the root mean square. -/
theorem kernel_means {s : Finset P} {ℓ r : P} {d : ℕ} (h : KernelMidpoint σ s ℓ r d) :
    let x : ℚ := kernelSize σ s
    let y : ℚ := kernelSize σ (insert r (insert ℓ s))
    let z : ℚ := kernelSize σ (insert ℓ s)
    let a := (x+y)/2
    let hmean := 2*x*y/(x+y)
    a*hmean = z^2 ∧ (x^2+y^2)/2 + z^2 = 2*a^2 := by
  intro x y z a hmean
  have he : z^2 = x*y := by
    unfold z x y
    exact_mod_cast h.2.2.2
  rw [he]
  constructor
  · have hf := W.finite_selmerGroup_place (p^m) (placeEmb (K := ℚ))
    have hx : 0 < x := by
      unfold x kernelSize
      exact_mod_cast Nat.card_pos
    have hy : 0 ≤ y := by unfold y; positivity
    have hn : x+y ≠ 0 := (add_pos_of_pos_of_nonneg hx hy).ne'
    unfold a hmean
    field_simp
  · unfold a
    ring

local notation "M" => peak (m := m) pts h2 hρ

/-- The even kernel sizes are log-convex. The exact defect is a
square determined by the drop in two consecutive gains. -/
theorem kernel_log_convex (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {u avoid : Finset P} (hu : ordExp p (κ u) = m+1)
    (f : ℕ → Finset P) (walk : ∀ n, (f n).card = 2*n ∧
      EvenMaximum pts h2 hρ avoid (f n) ∧ MaxPair pts h2 hρ (f n) (f (n+1)))
    (hf : f 0 = ∅) (he : ordExp p (κ ∅) = 1) (sharp : selmerSize W (p^m) = p^(2*m))
    (n : ℕ) :
    let d := fun i => M (2*i+2) - M (2*i)
    kernelSize σ (f n) * kernelSize σ (f (n+2)) =
      p^(2*(d n - d (n+1))) * (kernelSize σ (f (n+1)))^2 := by
  intro d
  have step (i : ℕ) : kernelSize σ (f i) = p^(2*d i) * kernelSize σ (f (i+1)) := by
    obtain ⟨ℓ,r,-,-,hv',a,b,-⟩ := (walk_midpoints pts h2 hρ hv hu f walk hf he sharp i).2
    have hp' (j : ℕ) : M (2*j) = ordExp p (κ (f j)) := by
      rw [← (walk j).1,peak_eq pts h2 hρ (walk j).2.1.2.2.1]
    have hd : d i = ordExp p (κ (f (i+1))) - ordExp p (κ (f i)) := by
      dsimp [d]
      rw [← Nat.mul_succ,hp',hp']
    rw [hd,two_mul,pow_add,mul_assoc,a,b,hv']
  have hl : d (n+1) ≤ d n := walk_antitone pts h2 hρ hB hv f walk (Nat.le_succ n)
  have eq : p^(2*d n) = p^(2*(d n - d (n+1))) * p^(2*d (n+1)) := by
    rw [← pow_add,← mul_add,Nat.sub_add_cancel hl]
  rw [step n,eq,step (n+1)]
  ring

end TauTrack.Corners.InertTwists
