module

public import TauTrack.HeegnerBridge.Rationality
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import Mathlib.Algebra.Star.Basic

/-!
# Complex conjugation and the functions of the class `𝓕_N(ℚ)`

Let `J • τ = −τ̄` be the reflection of the upper half-plane in the imaginary axis (Mathlib's
`UpperHalfPlane.J`). For a function `F` of the class `IsGamma0Fn N ℚ`:

  `F(−τ̄) = conj F(τ)` for every `τ ∈ ℍ` (`IsGamma0Fn.apply_J_smul`).

The `q`-parameter of `−τ̄` is the conjugate of the `q`-parameter of `τ`, and the Laurent expansion
of `F` at `i∞` has rational coefficients, so the identity holds high in the upper half-plane
(`IsGamma0Fn.exists_apply_J_smul_of_le_im`). Both sides are holomorphic in `τ` after one more
conjugation, and the identity theorem on the connected half-plane gives it everywhere.

Special cases: `j(−τ̄) = conj j(τ)` (TauCeti `TauCeti.ModularForm.j_J_smul`, which this file
reuses as `j_J_smul'` for reference) and `j(N·(−τ̄)) = conj j(Nτ)` (`jN_J_smul`). The reflection
commutes with the Fricke involution (`fricke_J_smul`).
-/

@[expose] public section

open UpperHalfPlane Filter CongruenceSubgroup ComplexConjugate
open TauCeti TauCeti.ModularForm
open scoped MatrixGroups Manifold Topology

local notation "𝕢" => Function.Periodic.qParam

noncomputable section

namespace TauTrack.HeegnerBridge

/-! ## The reflection `τ ↦ −τ̄` -/

theorem im_J_smul (τ : ℍ) : (J • τ).im = τ.im := by
  change ((J • τ : ℍ) : ℂ).im = (τ : ℂ).im
  rw [coe_J_smul]
  simp

theorem J_smul_J_smul (τ : ℍ) : J • J • τ = τ := by
  apply UpperHalfPlane.ext
  rw [coe_J_smul, coe_J_smul]
  simp

/-- The `q`-parameter of `−τ̄` is the conjugate of the `q`-parameter of `τ`. -/
theorem qParam_J_smul (τ : ℍ) : 𝕢 1 ((J • τ : ℍ) : ℂ) = conj (𝕢 1 (τ : ℂ)) := by
  rw [Function.Periodic.qParam, Function.Periodic.qParam, coe_J_smul, ← Complex.exp_conj]
  simp [map_ofNat]

/-- `ofComplex (−z̄) = J • ofComplex z` on the upper half-plane. -/
theorem ofComplex_neg_conj {z : ℂ} (hz : 0 < z.im) :
    ofComplex (-conj z) = J • ofComplex z := by
  have hz' : 0 < (-conj z).im := by simpa using hz
  apply UpperHalfPlane.ext
  rw [ofComplex_apply_of_im_pos hz', coe_J_smul, ofComplex_apply_of_im_pos hz]

/-- The reflection commutes with the Fricke involution. -/
theorem fricke_J_smul (N : ℕ) [NeZero N] (τ : ℍ) : fricke N (J • τ) = J • fricke N τ := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_J_smul, coe_J_smul, coe_fricke]
  simp only [map_div₀, map_neg, map_one, map_mul, map_natCast]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ : conj (τ : ℂ) ≠ 0 := (map_ne_zero _).mpr τ.ne_zero
  field_simp

/-! ## Functions of the class over `ℚ` -/

namespace IsGamma0Fn

variable {N : ℕ} [NeZero N] {F : ℍ → ℂ}

theorem conj_coeff (hF : IsGamma0Fn N ℚ F) (n : ℤ) :
    conj ((TauCeti.UpperHalfPlane.laurentQExpansion 1 F).coeff n) =
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 F).coeff n := by
  obtain ⟨r, hr⟩ := (mem_coeffSeries.mp hF.coeff) n
  rw [← hr, eq_ratCast, map_ratCast]

/-- **`F(−τ̄) = conj F(τ)` high in the upper half-plane**, from the rationality of the Laurent
expansion at `i∞`. -/
theorem exists_apply_J_smul_of_le_im (hF : IsGamma0Fn N ℚ F) :
    ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → F (J • τ) = conj (F τ) := by
  have hs := TauCeti.UpperHalfPlane.hasSum_laurentQExpansion one_pos hF.periodic hF.mer
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hs
  refine ⟨A, fun τ hτ ↦ ?_⟩
  have h₁ : HasSum (fun n : ℤ ↦ (TauCeti.UpperHalfPlane.laurentQExpansion 1 F).coeff n *
      𝕢 1 ((J • τ : ℍ) : ℂ) ^ n) (F (J • τ)) := hA (J • τ) (by rwa [im_J_smul])
  have h₂ := Complex.hasSum_conj'.2 (hA τ hτ : HasSum (fun n : ℤ ↦
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 F).coeff n * 𝕢 1 (τ : ℂ) ^ n) (F τ))
  rw [qParam_J_smul] at h₁
  simp only [map_mul, map_zpow₀, hF.conj_coeff] at h₂
  exact h₁.unique h₂

/-- **Complex conjugation on the class over `ℚ`**: `F(−τ̄) = conj F(τ)` for every `τ ∈ ℍ`. -/
theorem apply_J_smul (hF : IsGamma0Fn N ℚ F) (τ : ℍ) : F (J • τ) = conj (F τ) := by
  obtain ⟨A, hA⟩ := hF.exists_apply_J_smul_of_le_im
  set U : Set ℂ := {z | 0 < z.im} with hU
  let g₁ : ℂ → ℂ := F ∘ ofComplex
  let g₂ : ℂ → ℂ := fun z ↦ conj (F (ofComplex (-conj z)))
  have hd₁ : DifferentiableOn ℂ g₁ U := mdifferentiable_iff.mp hF.mdiff
  have hd₂ : DifferentiableOn ℂ g₂ U := by
    intro z hz
    have hz0 : 0 < z.im := hz
    have hz' : 0 < (-conj z).im := by simpa using hz0
    have h1 : DifferentiableAt ℂ g₁ (-conj z) :=
      (hd₁ _ hz').differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz')
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ g₁ (-w)) (conj z) := h1.comp _ differentiableAt_id.neg
    have h3 := h2.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have ha₁ : AnalyticOnNhd ℂ g₁ U := hd₁.analyticOnNhd isOpen_upperHalfPlaneSet
  have ha₂ : AnalyticOnNhd ℂ g₂ U := hd₂.analyticOnNhd isOpen_upperHalfPlaneSet
  set B : ℝ := max A 0 + 1
  have hB0 : 0 < B := by positivity
  have hz₀ : (Complex.I * B) ∈ U := by simp [hU, hB0]
  have heq : g₁ =ᶠ[𝓝 (Complex.I * B)] g₂ := by
    have hV : IsOpen {z : ℂ | max A 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hmem : (Complex.I * B) ∈ {z : ℂ | max A 0 < z.im} := by
      simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add, B]
      linarith
    filter_upwards [hV.mem_nhds hmem] with z hz
    have hz : max A 0 < z.im := hz
    have hpos : 0 < z.im := lt_of_le_of_lt (le_max_right _ _) hz
    have hA' : A ≤ (ofComplex z).im := by
      rw [UpperHalfPlane.im, ofComplex_apply_of_im_pos hpos]
      exact (le_max_left _ _).trans hz.le
    have h := hA (ofComplex z) hA'
    change F (ofComplex z) = conj (F (ofComplex (-conj z)))
    rw [ofComplex_neg_conj hpos, h, Complex.conj_conj]
  have hU' : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hEq := ha₁.eqOn_of_preconnected_of_eventuallyEq ha₂ hU' hz₀ heq
  have h := hEq (show (τ : ℂ) ∈ U from τ.im_pos)
  change F (ofComplex (τ : ℂ)) = conj (F (ofComplex (-conj (τ : ℂ)))) at h
  rw [ofComplex_neg_conj τ.im_pos, ofComplex_apply] at h
  rw [h, Complex.conj_conj]

end IsGamma0Fn

/-- `j(−τ̄) = conj j(τ)`: TauCeti's `TauCeti.ModularForm.j_J_smul`, recorded here. -/
theorem j_J_smul' (τ : ℍ) : j (J • τ) = conj (j τ) := j_J_smul τ

/-- `j(N·(−τ̄)) = conj j(Nτ)`. -/
theorem jN_J_smul (N : ℕ) [NeZero N] (τ : ℍ) : jN N (J • τ) = conj (jN N τ) :=
  ((isGamma0Fn_jN N).baseChange ℚ).apply_J_smul τ

end TauTrack.HeegnerBridge
