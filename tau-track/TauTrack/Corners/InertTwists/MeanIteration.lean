/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RecordSource

/-!
# Arithmetic–harmonic iteration on a sharp pair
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

open Filter Topology

/-- The error coordinate squares at each arithmetic–harmonic update. -/
theorem mean_iteration (z a : ℝ) (hz : 0 < z) (ha : 1 ≤ a) :
    let u := (a-1)/(a+1)
    ∃ X Y : ℕ → ℝ, X 0 = a*z ∧ Y 0 = z/a ∧
      (∀ n, X (n+1) = (X n + Y n)/2 ∧ Y (n+1) = 2*X n*Y n/(X n+Y n) ∧
        (X n - z)/(X n + z) = u^(2^n)) ∧
      Tendsto X atTop (𝓝 z) ∧ Tendsto Y atTop (𝓝 z) := by
  intro u
  have ap : 0 < a := by linarith
  have au : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have bu : u < 1 := (div_lt_one (by linarith : 0 < a+1)).mpr (by linarith)
  let t := fun n : ℕ => u^(2^n)
  have ht (n : ℕ) : 0 ≤ t n := pow_nonneg au _
  have lt (n : ℕ) : t n < 1 := pow_lt_one₀ au bu (by positivity)
  have recu (n : ℕ) : t (n+1) = t n ^ 2 := by dsimp [t]; rw [pow_succ,pow_mul]
  have lim : Tendsto t atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one au bu).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  let X := fun n => z*(1+t n)/(1-t n)
  let Y := fun n => z*(1-t n)/(1+t n)
  have tu : t 0 = (a-1)/(a+1) := by simp [t,u]
  refine ⟨X,Y,?_,?_,?_,?_,?_⟩
  · dsimp [X]
    rw [tu]
    apply (div_eq_iff (show 1-(a-1)/(a+1) ≠ 0 from (sub_pos.mpr bu).ne')).mpr
    field_simp
    ring
  · dsimp [Y]
    rw [tu]
    apply (div_eq_iff (show 1+(a-1)/(a+1) ≠ 0 from (by linarith : 0 < 1+u).ne')).mpr
    field_simp
    ring
  · intro n
    have h1 := ht n
    have h2 := lt n
    have hp : 0 < 1 - t n := by linarith
    have hq : 0 < 1 + t n := by linarith
    have h3 : 0 < 1 - t n ^ 2 := by rw [← recu]; exact sub_pos.mpr (lt _)
    have h4 : 0 < X n + Y n := by unfold X Y; positivity
    have h5 : 0 < X n + z := by unfold X; positivity
    refine ⟨?_,?_,?_⟩
    · dsimp [X,Y]
      rw [recu]
      field_simp
      ring
    · apply (eq_div_iff h4.ne').mpr
      dsimp [X,Y]
      rw [recu]
      field_simp
      ring
    · apply (div_eq_iff h5.ne').mpr
      change X n - z = t n * (X n + z)
      unfold X
      field_simp
      ring
  · simpa [X,Pi.div_def] using ((lim.const_add 1).const_mul z).div (lim.const_sub 1) (by norm_num)
  · simpa [Y,Pi.div_def] using ((lim.const_sub 1).const_mul z).div (lim.const_add 1) (by norm_num)



variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m b k : ℕ}
    {B : Set (HeightOneSpectrum (𝓞 ℚ))}

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000



variable {σ : K →ₐ[ℚ] SeparableClosure ℚ}

/-- Arithmetic–harmonic iteration on the actual endpoints converges to
the one-prime kernel size. Its error coordinate only depends on p^d. -/
theorem kernel_iteration {s : Finset P} {ℓ r : P} {d : ℕ} (h : KernelMidpoint σ s ℓ r d) :
    let z : ℝ := kernelSize σ (insert ℓ s)
    let a : ℝ := (p : ℝ)^d
    ∃ X Y : ℕ → ℝ, X 0 = (kernelSize σ s : ℝ) ∧
      Y 0 = (kernelSize σ (insert r (insert ℓ s)) : ℝ) ∧
      (∀ n, X (n+1) = (X n + Y n)/2 ∧ Y (n+1) = 2*X n*Y n/(X n+Y n) ∧
        (X n - z)/(X n + z) = ((a-1)/(a+1))^(2^n)) ∧
      Tendsto X atTop (𝓝 z) ∧ Tendsto Y atTop (𝓝 z) := by
  intro z a
  have hf := W.finite_selmerGroup_place (p^m) (placeEmb (K := ℚ))
  have hz : 0 < z := by unfold z kernelSize; exact_mod_cast Nat.card_pos
  have ha : 1 ≤ a := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
  obtain ⟨X,Y,hx,hy,rest⟩ := mean_iteration z a hz ha
  refine ⟨X,Y,hx.trans ?_,hy.trans ?_,rest⟩
  · unfold a z
    exact_mod_cast h.1.symm
  · apply (div_eq_iff (by linarith : a ≠ 0)).mpr
    rw [mul_comm]
    unfold a z
    exact_mod_cast h.2.1

end TauTrack.Corners.InertTwists
