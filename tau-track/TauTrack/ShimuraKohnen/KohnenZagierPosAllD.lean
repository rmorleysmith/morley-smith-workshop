module

public import TauTrack.ShimuraKohnen.PosPlusSpace
public import TauTrack.ShimuraKohnen.TwistPosAllD
public import TauTrack.ShimuraKohnen.AdjointPosAllD
public import TauTrack.ShimuraKohnen.PoincarePos
public import TauTrack.ShimuraKohnen.LiftPosAllD
public import TauTrack.Cohomology.DeltaLValues
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import all TauCeti.RingTheory.Valuation.Discrete.Normalize
import all TauTrack.Braiding.Metaplectic
import all TauTrack.Braiding.RankOneCondense
import all TauTrack.Braiding.RankOnePlus
import all TauTrack.S54.Gauss32
import all TauTrack.S69.PairingWeight
import all TauTrack.ShimuraKohnen.AdjointPosAllD
import all TauTrack.ShimuraKohnen.LiftPosAllD
import all TauTrack.ShimuraKohnen.PeterssonNorms
import all TauTrack.ShimuraKohnen.PoincarePos
import all TauTrack.ShimuraKohnen.PosPlusSpace
import all TauTrack.ShimuraKohnen.TwistCentral
import all TauTrack.ShimuraKohnen.TwistPosAllD

/-!
# Uniform Kohnen–Zagier for `D > 0` (`λ = 6, 8, 10`; `Δ`, `ΔE₄`, `ΔE₄²`) and `L(Δ, 2, 4, 6) > 0`

Completes Kohnen–Zagier (1981, Theorem 1) across **every** positive fundamental discriminant
`D > 0` (**including `D = 1`**) for all three one-dimensional even-`λ` level-one cusp spaces
`S₁₂ = ℂ·Δ`, `S₁₆ = ℂ·ΔE₄`, and `S₂₀ = ℂ·ΔE₄²`, completing all six one-dimensional level-one
cusp spaces (`S₁₂, S₁₆, S₁₈, S₂₀, S₂₂, S₂₆`).

* **Poincaré pairing with the adjoint.** `adjPosPair_mslash`, `integral_fdo_poincarePos_adjPos`.
* **Reality of `L(f ⊗ χ_D, 2j)`.** `L_twistOne_chiD_pos_im_eq_zero`, `conj_bAdjPos`.
* **Normalized Kohnen–Zagier Petersson norm.** `plusPetPosNorm H = 4^{−(λ + 1/2)} plusPetPos H`,
  matching `PlusSpace.plusPet` (`Γ₀(4)` Petersson norm).
* **Generic 1D positive-`D` Kohnen–Zagier (`kohnenZagierPosAllD_of_dim_one`)** and Waldspurger
  corollaries (`L_twistOne_chiD_pos_re_eq`, `_nonneg`, `_pos_iff`, `_ne_zero_iff`, `_div_one`).
* **Weight 12 (`Δ`, `hSix`, `λ = 6`)**: `kohnenZagierDeltaAllD`, `L_delta_chiD_six_nonneg`,
  `L_delta_chiD_six_pos_iff`, `L_delta_chiD_six_ne_zero_iff`, `L_delta_chiD_six_div_one`.
* **Weight 16 (`ΔE₄`, `hEight`, `λ = 8`)**: `kohnenZagierDeltaE4AllD`, `L_deltaE4_chiD_eight_*`,
  `L_deltaE4_eight_pos`.
* **Weight 20 (`ΔE₄²`, `hTenPos`, `λ = 10`)**: `kohnenZagierDeltaE4SqAllD`,
  `L_deltaE4Sq_chiD_ten_*`, `L_deltaE4Sq_ten_pos`.
* **Critical-value positivity of Ramanujan's `Δ`**: specializing `kohnenZagierDeltaAllD` to
  `D = 1` gives `L(Δ, 6) > 0`; combining with `TauTrack.Cohomology.DeltaLValues` (`L_delta_six`,
  `L_delta_four`) proves **`L_delta_six_pos`**, **`L_delta_four_pos`**, and **`L_delta_two_pos`**
  (and `≠ 0`), unconditionally closing the non-vanishing caveat on `RamanujanLValues`.

Sources: Kohnen–Zagier, *Invent. Math.* 64 (1981), Theorem 1. No named inputs. No novelty claimed.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory ModularForm
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen

open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauTrack.Braiding.Metaplectic TauTrack.Braiding.RankOneCondense TauTrack.Braiding.RankOnePlus
open TauTrack.Braiding.WeilOwn TauTrack.Braiding.HalfIntegralBridge
open TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.ShimuraKohnen.PoincarePos
open TauTrack.ShimuraKohnen.TwistPosAllD TauTrack.ShimuraKohnen.AdjointPosAllD

/-! ## The adjoint pair and the Poincaré pairing -/

theorem zmod2_cases' (μ : ZMod 2) : μ = 0 ∨ μ = 1 := by
  fin_cases μ
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem hmod_of_fund {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    D.natAbs % 4 = 0 ∨ D.natAbs % 4 = 1 := by
  have := hD.emod_four_eq_zero_or_one
  omega

/-- The adjoint of the positive lift as a vector-valued function. -/
noncomputable def adjVec (T : KDatumPos) (lam : ℕ) (f : ℍ → ℂ) :
    ℍ → (posModule 1 → ℂ) :=
  fun (τ : ℍ) (μ : ZMod 2) ↦ T.adjMuPos lam (μ.val : ℤ) f (τ : ℂ)

theorem adjPosPair_mslash {lam : ℕ} (T : KDatumPos) {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k)
    (g : Mp2Z) :
    mslash (2 * lam + 1) (posRep 1) g (adjVec T lam f) = adjVec T lam f := by
  have hv0 : ((0 : ZMod 2).val : ℤ) = 0 := rfl
  have hv1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  have hsq : ∀ w : ℂ, halfPow w = Complex.sqrt w := fun w ↦ by
    rw [halfPow, Complex.sqrt, one_div]
  refine mslash_eq_self_of_s_t ?_ ?_ g
  · funext τ
    rw [mslash_apply, mAut_s, toSL_s]
    have h0 : halfPow (τ : ℂ) ^ (2 * lam + 1) ≠ 0 := pow_ne_zero _ (halfPow_ne_zero τ.im_pos)
    have hS : (adjVec T lam f (ModularGroup.S • τ)) =
        halfPow (τ : ℂ) ^ (2 * lam + 1) •
          (posRep 1 s : Module.End ℂ (posModule 1 → ℂ))
            (adjVec T lam f τ) := by
      funext μ
      unfold adjVec
      rw [Pi.smul_apply, smul_eq_mul, posRep_one_s_apply,
        TauTrack.Braiding.Metaplectic.coe_S_smul,
        show -(τ : ℂ)⁻¹ = -1 / (τ : ℂ) by ring]
      rcases zmod2_cases' μ with rfl | rfl
      · rw [show ((0 : ZMod 2).val : ℤ) = 0 from rfl,
          T.adjMuPos_S_pow lam 0 (Or.inl rfl) hk f τ.im_pos, hsq]
        simp only [hv1, ite_true]
        push_cast
        ring
      · rw [show ((1 : ZMod 2).val : ℤ) = 1 from rfl,
          T.adjMuPos_S_pow lam 1 (Or.inr rfl) hk f τ.im_pos, hsq]
        simp only [hv0, show (1 : ZMod 2) ≠ 0 by decide, ite_false]
        push_cast
        ring
    rw [hS, map_smul]
    generalize posRep 1 s = u
    rw [units_inv_apply_apply u, smul_smul, inv_mul_cancel₀ h0, one_smul]
  · funext τ
    rw [mslash_t_apply]
    have hT : (adjVec T lam f (ModularGroup.T • τ)) =
        (posRep 1 t : Module.End ℂ (posModule 1 → ℂ))
          (adjVec T lam f τ) := by
      funext μ
      unfold adjVec
      rw [posRep_one_t_apply, coe_T_smul, T.adjMuPos_T]
      rcases zmod2_cases' μ with rfl | rfl
      · rw [show ((0 : ZMod 2).val : ℤ) = 0 from rfl]
        simp
      · rw [show ((1 : ZMod 2).val : ℤ) = 1 from rfl]
        simp
    rw [hT]
    generalize posRep 1 t = u
    exact units_inv_apply_apply u _

theorem natAbs_cast_eq_of_pos {D : ℤ} (hDpos : 0 < D) : ((D.natAbs : ℕ) : ℤ) = D :=
  Int.natAbs_of_nonneg hDpos.le

/-- **Poincaré pairing with the adjoint**: for `λ = 2j ≥ 4`,
`∫_{𝒟ᵒ} (P_{λ,|D|,0} conj A₀ + P_{λ,|D|,1} conj A₁) v^{λ + 1/2} dμ = 2 conj(b_D) κ_{λ,|D|}`
where `A = Φ*_D f`. -/
theorem integral_fdo_poincarePos_adjPos {j : ℕ} (hj : 2 ≤ j) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) :
    ∫ τ in ModularGroup.fdo,
        (poincarePos (2 * j) (by omega) ⟨j, two_mul j⟩ D.natAbs (by omega)
            (hmod_of_fund hD hDpos) 0 τ *
          conj ((kdDPos D hD hDpos).adjMuPos (2 * j) 0 f τ) +
         poincarePos (2 * j) (by omega) ⟨j, two_mul j⟩ D.natAbs (by omega)
            (hmod_of_fund hD hDpos) 1 τ *
          conj ((kdDPos D hD hDpos).adjMuPos (2 * j) 1 f τ)) *
          ((τ.im ^ (((2 * j : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) =
      2 * conj (bAdjPos j (by omega) D hD hDpos f) * (kappaPos (2 * j) D.natAbs : ℂ) := by
  have := neZero_natAbs_of_pos hDpos
  set T := kdDPos D hD hDpos with hT
  have hk : (0 : ℤ) ≤ ((2 * (2 * j) : ℕ) : ℤ) := by positivity
  obtain ⟨C0, hC0, c0, hc0, h0⟩ := T.exists_adjMuPos_decay (2 * j) (by omega) 0 hk f
  obtain ⟨C1, hC1, c1, hc1, h1⟩ := T.exists_adjMuPos_decay (2 * j) (by omega) 1 hk f
  have hv0 : ((0 : ZMod 2).val : ℤ) = 0 := rfl
  have hv1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  let Y : ZMod 2 → ℍ → ℂ := fun μ τ ↦ T.adjMuPos (2 * j) (μ.val : ℤ) f (τ : ℂ)
  have hM : ∀ g : Mp2Z, mslash (2 * (2 * j) + 1) (posRep 1) g (fun τ μ ↦ Y μ τ) =
      fun τ μ ↦ Y μ τ := fun g ↦ adjPosPair_mslash T hk f g
  have hC : ∀ μ : ZMod 2, Continuous (Y μ) := fun μ ↦ T.continuous_adjMuPos (2 * j) hk f _
  have hdecay : ∀ (μ : ZMod 2) (τ : ℍ), 1 / 2 ≤ τ.im →
      ‖Y μ τ‖ ≤ (C0 + C1) * τ.im ^ (0 : ℝ) * Real.exp (-(min c0 c1 * τ.im)) := by
    intro μ τ hτ
    rw [Real.rpow_zero, mul_one]
    have e0 : Real.exp (-(c0 * τ.im)) ≤ Real.exp (-(min c0 c1 * τ.im)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c0 c1, τ.im_pos])
    have e1 : Real.exp (-(c1 * τ.im)) ≤ Real.exp (-(min c0 c1 * τ.im)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c0 c1, τ.im_pos])
    have x0 := Real.exp_pos (-(min c0 c1 * τ.im))
    rcases zmod2_cases' μ with rfl | rfl
    · have := h0 τ hτ
      change ‖T.adjMuPos (2 * j) (((0 : ZMod 2).val : ℕ) : ℤ) f τ‖ ≤ _
      rw [hv0]
      nlinarith [mul_le_mul_of_nonneg_left e0 hC0.le]
    · have := h1 τ hτ
      change ‖T.adjMuPos (2 * j) (((1 : ZMod 2).val : ℕ) : ℤ) f τ‖ ≤ _
      rw [hv1]
      nlinarith [mul_le_mul_of_nonneg_left e1 hC1.le]
  have hmin : 0 < min c0 c1 := lt_min hc0 hc1
  have hDr : ((D.natAbs : ℕ) : ℝ) = (D : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (natAbs_cast_eq_of_pos hDpos)
    rwa [Int.cast_natCast] at this
  have hDc : ((D.natAbs : ℕ) : ℂ) = (D : ℂ) := by
    have := congrArg (Int.cast : ℤ → ℂ) (natAbs_cast_eq_of_pos hDpos)
    rwa [Int.cast_natCast] at this
  have hμ : (((D.natAbs : ℕ) : ZMod 2).val : ℤ) = muDPos D.natAbs := by
    rw [ZMod.val_natCast]
    rfl
  have hF : ∀ (v : ℝ) (hv : 0 < v),
      ∫ u in Set.Ioo (0 : ℝ) 1, Y (D.natAbs : ZMod 2) ⟨(u : ℂ) + v * I, by simpa using hv⟩ *
          cexp (-(2 * π * I * ((D.natAbs : ℂ) * u / 4))) =
        bAdjPos j (by omega) D hD hDpos f * Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) := by
    intro v hv
    have h := adjFourierPosAllD_cuspForm (j := j) (by omega) hD hDpos f hv
    have hl : (fun u : ℝ ↦ Y (D.natAbs : ZMod 2) ⟨(u : ℂ) + v * I, by simpa using hv⟩ *
          cexp (-(2 * π * I * ((D.natAbs : ℂ) * u / 4)))) =
        fun u : ℝ ↦ T.adjMuPos (2 * j) (muDPos D.natAbs) f
          (⟨(u : ℂ) + (v : ℂ) * I, by simpa using hv⟩ : ℍ) *
          cexp (-2 * π * I * (D : ℂ) * (u : ℂ) / 4) := by
      funext u
      simp only [Y, hμ, hDc]
      congr 2
      ring_nf
    rw [hl, h, hDr]
    congr 2
    ring_nf
  have key := integral_fdo_poincarePos_pair_Ioo (lam := 2 * j) (by omega) ⟨j, two_mul j⟩
    (D := D.natAbs) (by omega) (hmod_of_fund hD hDpos)
    (PosPlusPair.ofMslashAndDecay (C := C0 + C1) (c := min c0 c1) (a := 0) (y₀ := 1 / 2) Y hM hC
      hmin hdecay) (bAdjPos j (by omega) D hD hDpos f) hF
  have e0 : ∀ τ : ℍ, Y 0 τ = T.adjMuPos (2 * j) 0 f τ := fun τ ↦
    congrArg (fun m : ℤ ↦ T.adjMuPos (2 * j) m f (τ : ℂ)) hv0
  have e1 : ∀ τ : ℍ, Y 1 τ = T.adjMuPos (2 * j) 1 f τ := fun τ ↦
    congrArg (fun m : ℤ ↦ T.adjMuPos (2 * j) m f (τ : ℂ)) hv1
  simp only [PosPlusPair.ofMslashAndDecay, PosPlusPair.ofMslashOfIsBigO, e0, e1] at key
  exact key

/-! ## Reality of `L(f ⊗ χ_D, 2j)` for every positive fundamental discriminant `D > 0` -/

/-- **Reality of `L(f ⊗ χ_D, 2j)`**: for every `j ≥ 1`, every positive fundamental discriminant
`D > 0` (including `D = 1`), and every level-one cusp form `f ∈ S_{4j}` with real Fourier
coefficients, the central value `L(f ⊗ χ_D, 2j)` is real. -/
theorem L_twistOne_chiD_pos_im_eq_zero {j : ℕ} (hj : 1 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) [NeZero D.natAbs]
    (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ))
    (hf_real : ∀ n : ℕ, ((qExpansion 1 f).coeff n).im = 0) :
    (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * j : ℕ) : ℂ)).im = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hsign : (-1 : ℂ) ^ ((2 * m + 1) + 1) * (D.sign : ℂ) = 1 := by
    rw [Int.sign_eq_one_of_pos hDpos, show (2 * m + 1) + 1 = 2 * (m + 1) by omega, pow_mul]
    norm_num
  have hL := L_twistOne_chiD_center hD (n := 2 * m + 1) f hsign
    (by omega : (0 : ℤ) < ((2 * (2 * m + 1) + 2 : ℕ) : ℤ))
  have hs : Summable fun n : ℕ ↦ chiD hD n * (qExpansion 1 f).coeff n *
      (Gint (2 * m + 1) (n * (2 * π / D.natAbs)) : ℂ) := by
    have h := summable_integral_norm_axisTerm (twistOne (chiD hD) f) (n := 2 * m + 1)
      (by omega)
    refine Summable.of_norm ?_
    refine h.congr fun n ↦ ?_
    rw [integral_norm_axisTerm, coeff_twistOne, xN_sq, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Gint_nonneg (2 * m + 1) _)]
  have himTerm : ∀ n : ℕ, (chiD hD n * (qExpansion 1 f).coeff n *
      (Gint (2 * m + 1) (n * (2 * π / D.natAbs)) : ℂ)).im = 0 := fun n ↦ by
    have hchi : (chiD hD n).im = 0 := by
      simp [chiD, fundamentalDiscriminantCharCast, MulChar.ringHomComp_apply]
    rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.mul_im, hchi, hf_real n]
    ring
  have himSum : (∑' n : ℕ, chiD hD n * (qExpansion 1 f).coeff n *
      (Gint (2 * m + 1) (n * (2 * π / D.natAbs)) : ℂ)).im = 0 := by
    rw [Complex.im_tsum hs]
    simp_rw [himTerm]
    simp
  have hc : 2 * (2 * (π : ℂ) / D.natAbs) ^ ((2 * m + 1) + 1) / (((2 * m + 1).factorial : ℂ)) =
      ((2 * (2 * π / D.natAbs) ^ ((2 * m + 1) + 1) / ((2 * m + 1).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  have hcast : ((2 * (m + 1) : ℕ) : ℂ) = ((2 * m + 1 : ℕ) : ℂ) + 1 := by
    push_cast; ring
  rw [hcast, hL, hc, Complex.im_ofReal_mul, himSum, mul_zero]

theorem conj_bAdjPos {j : ℕ} (hj : 1 ≤ j) {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ))
    (hf_real : ∀ n : ℕ, ((qExpansion 1 f).coeff n).im = 0) :
    conj (bAdjPos j hj D hD hDpos f) = bAdjPos j hj D hD hDpos f := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have hLc := Complex.conj_eq_iff_im.mpr (L_twistOne_chiD_pos_im_eq_zero hj hD hDpos f hf_real)
  unfold bAdjPos
  simp only [map_mul, map_div₀, map_pow, map_neg, map_one, map_intCast, hLc, Complex.conj_ofReal,
    map_natCast, map_ofNat]

/-! ## Normalized Kohnen–Zagier Petersson norm on `PosPlusCuspForm` -/

/-- **Kohnen–Zagier (1981) normalized Petersson norm** on `S⁺_{λ + 1/2}(Γ₀(4))`:
`⟨H, H⟩_{Γ₀(4)} = 4^{−(λ + 1/2)} ∫_{𝒟ᵒ} (|H₀|² + |H₁|²) v^{λ + 1/2} dμ`, matching
`PlusSpace.plusPet`. -/
noncomputable def plusPetPosNorm {lam : ℕ} (H : PosPlusCuspForm lam) : ℝ :=
  (4 : ℝ) ^ (-((lam : ℝ) + 1 / 2)) * plusPetPos H

theorem plusPetPosNorm_pos_of_ne_zero {lam : ℕ} {H : PosPlusCuspForm lam} (hH : H ≠ 0) :
    0 < plusPetPosNorm H :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (plusPetPos_pos_of_ne_zero hH)

theorem plusPetPosNorm_hSix_pos : 0 < plusPetPosNorm hSix :=
  plusPetPosNorm_pos_of_ne_zero hSix_ne_zero

theorem plusPetPosNorm_hEight_pos : 0 < plusPetPosNorm hEight :=
  plusPetPosNorm_pos_of_ne_zero hEight_ne_zero

theorem plusPetPosNorm_hTenPos_pos : 0 < plusPetPosNorm hTenPos :=
  plusPetPosNorm_pos_of_ne_zero hTenPos_ne_zero

private theorem four_rpow_neg_half_eq (lam : ℕ) :
    ((4 : ℝ) ^ (-((lam : ℝ) + 1 / 2)) : ℝ) = ((2 : ℝ) ^ (2 * lam + 1))⁻¹ := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * -((lam : ℝ) + 1 / 2) = -(((2 * lam + 1 : ℕ) : ℝ)) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]

private theorem rpow_sub_half_mul_sqrt {D : ℤ} (hDpos : 0 < D) (lam : ℕ) :
    (((D.natAbs : ℝ) ^ ((lam : ℝ) - 1 / 2) : ℝ) : ℂ) * (Real.sqrt (D.natAbs : ℝ) : ℂ) =
      (D : ℂ) ^ lam := by
  have ht : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hDpos.ne'
  have hDr : (D.natAbs : ℝ) = (D : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (natAbs_cast_eq_of_pos hDpos)
    rwa [Int.cast_natCast] at this
  have h : (D.natAbs : ℝ) ^ ((lam : ℝ) - 1 / 2) * Real.sqrt (D.natAbs : ℝ) = (D : ℝ) ^ lam := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht,
      show ((lam : ℝ) - 1 / 2) + 1 / 2 = (lam : ℝ) by ring, Real.rpow_natCast, hDr]
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) h
  push_cast at hC
  exact hC

private theorem liftCDPos_even (t j : ℕ) :
    liftCDPos t (2 * j) = (-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j + 1) * (Real.sqrt (t : ℝ) : ℂ) := by
  unfold liftCDPos
  rw [pow_mul, mul_pow, I_sq]
  have h : ((2 : ℂ) ^ 2 * (-1 : ℂ)) ^ j = (-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j) := by
    rw [mul_pow, ← pow_mul, mul_comm]
  rw [h, pow_succ]
  ring

private theorem posPlusCuspForm_lift_dec {lam : ℕ} (H : PosPlusCuspForm lam) :
    ∃ C, 0 ≤ C ∧ ∃ c, 0 < c ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖H.hMu0 τ‖ ≤ C * Real.exp (-(c * τ.im)) ∧ ‖H.hMu1 τ‖ ≤ C * Real.exp (-(c * τ.im)) := by
  obtain ⟨C, hC0, hC⟩ := H.exists_norm_comp_le_exp (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨C, hC0, π / 2, by positivity, fun τ hτ ↦ ⟨?_, ?_⟩⟩
  · simpa [PosPlusCuspForm.hMu0_coe] using hC (τ : ℂ) (by simpa using hτ) 0
  · simpa [PosPlusCuspForm.hMu1_coe] using hC (τ : ℂ) (by simpa using hτ) 1

/-! ## Generic 1D positive-discriminant Kohnen–Zagier theorem (`λ = 2j ≥ 4`) -/

/-- **Generic 1D Kohnen–Zagier formula for all positive fundamental discriminants `D > 0`
(including `D = 1`)** in the unscaled `plusPetPos` normalization:
`c(D)² / plusPetPos H₀ = 2^{−(4j+1)} ((2j−1)!/π^{2j}) D^{2j−1/2} L(f₀ ⊗ χ_D, 2j) / petOne f₀`. -/
theorem kohnenZagierPosAllD_raw_of_dim_one {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    H₀.coeff D.natAbs ^ 2 / (plusPetPos H₀ : ℂ) =
      ((2 : ℂ) ^ (2 * (2 * j) + 1))⁻¹ *
        (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        (((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ) / (petOne f₀ : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have hDnat : 0 < D.natAbs := Int.natAbs_pos.mpr hDpos.ne'
  have hlam4 : 4 ≤ 2 * j := by omega
  have heven : Even (2 * j) := ⟨j, two_mul j⟩
  set P := poincarePos (2 * j) hlam4 heven D.natAbs hDnat (hmod_of_fund hD hDpos)
  set β : ℂ := 2 * H₀.coeff D.natAbs * (kappaPos (2 * j) D.natAbs : ℂ) / (plusPetPos H₀ : ℂ)
  -- Express `P = β • H₀` via reproducing property and 1D hypothesis
  have hPeq : P = β • H₀ := by
    have hP := hHdim P
    have hI := plusInnerPos_poincarePos hlam4 heven hDnat (hmod_of_fund hD hDpos) H₀
    have hI' : plusInnerPos P H₀ = P.coeff 1 * (plusPetPos H₀ : ℂ) := by
      conv_lhs => rw [hP]
      rw [plusInnerPos_smul_left, plusInnerPos_self]
    have hP0 : (plusPetPos H₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hHpet.ne'
    have hconjH : conj (H₀.coeff D.natAbs) = H₀.coeff D.natAbs :=
      Complex.conj_eq_iff_im.mpr (hHreal D.natAbs)
    have hc : P.coeff 1 = β := by
      rw [eq_div_iff hP0, ← hI', hI, hconjH]
    rw [← hc]
    exact hP
  -- Pair `P` with `Φ*_D(f₀)`
  have hpair := integral_fdo_poincarePos_adjPos hj hD hDpos f₀
  -- Rewrite `P 0 τ`, `P 1 τ` using `P = β • H₀`
  have hrew : ∀ τ : ℍ,
      (P 0 τ * conj ((kdDPos D hD hDpos).adjMuPos (2 * j) 0 f₀ τ) +
        P 1 τ * conj ((kdDPos D hD hDpos).adjMuPos (2 * j) 1 f₀ τ)) *
        ((τ.im ^ (((2 * j : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) =
      β * ((H₀.hMu0 τ * conj ((kdDPos D hD hDpos).adjMuPos (2 * j) 0 f₀ τ) +
        H₀.hMu1 τ * conj ((kdDPos D hD hDpos).adjMuPos (2 * j) 1 f₀ τ)) *
        ((τ.im ^ (((2 * j : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    intro τ
    have e0 : P 0 τ = β * H₀.hMu0 τ := by
      change P.comp 0 τ = β * H₀.comp 0 τ
      rw [hPeq, PosPlusCuspForm.smul_comp]
    have e1 : P 1 τ = β * H₀.hMu1 τ := by
      change P.comp 1 τ = β * H₀.comp 1 τ
      rw [hPeq, PosPlusCuspForm.smul_comp]
    rw [e0, e1]
    ring
  rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet (fun τ _ ↦ hrew τ),
    integral_const_mul] at hpair
  -- Apply adjointness `lift_adjoint_pos`
  have hadj := (kdDPos D hD hDpos).lift_adjoint_pos (lam := 2 * j)
    (show Continuous fun τ : ℍ ↦ H₀.hMu0 τ from H₀.continuous_comp 0)
    (show Continuous fun τ : ℍ ↦ H₀.hMu1 τ from H₀.continuous_comp 1)
    (posPlusCuspForm_lift_dec H₀)
    (by positivity : (0 : ℤ) ≤ ((2 * (2 * j) : ℕ) : ℤ)) f₀
  rw [← hadj] at hpair
  -- Identify `Φ_D(H₀) = liftCDPos |D| (2j) * H₀.coeff |D| * f₀` via 1D hypothesis
  have hlift : ∀ z : ℍ, (kdDPos D hD hDpos).shkLiftPos H₀.hMu0 H₀.hMu1 (2 * j) z =
      liftCDPos D.natAbs (2 * j) * H₀.coeff D.natAbs * f₀ z := by
    intro z
    rw [← shkCuspPosAllD_apply hD hDpos H₀ (by omega) heven]
    set g := shkCuspPosAllD hD hDpos H₀ (by omega) heven
    have hgc := hfdim g
    have h1 : (qExpansion 1 g).coeff 1 = liftCDPos D.natAbs (2 * j) * H₀.coeff D.natAbs := by
      have := qExpansion_coeff_shkCuspPosAllD hD hDpos H₀ (by omega) heven 1
      rwa [Nat.cast_one, liftCoeffPos_one] at this
    have hz := congrArg (fun F : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ) ↦ F z) hgc
    simp only [smul_apply, smul_eq_mul] at hz
    rw [hz, h1]
  have hint : ∀ z : ℍ,
      (kdDPos D hD hDpos).shkLiftPos H₀.hMu0 H₀.hMu1 (2 * j) z *
        (conj (f₀ z) * ((z.im ^ (2 * (2 * j)) : ℝ) : ℂ)) =
      (liftCDPos D.natAbs (2 * j) * H₀.coeff D.natAbs) *
        ((Complex.normSq (f₀ z) * z.im ^ (((2 * (2 * j) : ℕ) : ℤ)) : ℝ) : ℂ) := by
    intro z
    rw [hlift z, zpow_natCast]
    push_cast
    rw [← Complex.mul_conj]
    ring
  rw [setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet (fun z _ ↦ hint z),
    integral_const_mul, integral_complex_ofReal, conj_bAdjPos (by omega) hD hDpos f₀ hfreal]
    at hpair
  change β * (liftCDPos D.natAbs (2 * j) * H₀.coeff D.natAbs * (petOne f₀ : ℂ)) =
    2 * bAdjPos j (by omega) D hD hDpos f₀ * (kappaPos (2 * j) D.natAbs : ℂ) at hpair
  -- Cancel `2 * kappaPos` and `(-1)^j * √D`
  have hkap : (kappaPos (2 * j) D.natAbs : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kappaPos_pos (by omega) hDnat).ne'
  have hPh : (plusPetPos H₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hHpet.ne'
  have hPf : (petOne f₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfpet.ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqD : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDnat)).ne'
  have h2kap : (2 : ℂ) * (kappaPos (2 * j) D.natAbs : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hkap
  have hkey : liftCDPos D.natAbs (2 * j) * H₀.coeff D.natAbs ^ 2 * (petOne f₀ : ℂ) =
      bAdjPos j (by omega) D hD hDpos f₀ * (plusPetPos H₀ : ℂ) := by
    apply mul_left_cancel₀ h2kap
    have hβmul : β * (plusPetPos H₀ : ℂ) =
        2 * H₀.coeff D.natAbs * (kappaPos (2 * j) D.natAbs : ℂ) := div_mul_cancel₀ _ hPh
    have hmul : (β * (plusPetPos H₀ : ℂ)) *
          (liftCDPos D.natAbs (2 * j) * H₀.coeff D.natAbs * (petOne f₀ : ℂ)) =
        2 * bAdjPos j (by omega) D hD hDpos f₀ * (kappaPos (2 * j) D.natAbs : ℂ) *
          (plusPetPos H₀ : ℂ) := by
      linear_combination (plusPetPos H₀ : ℂ) * hpair
    rw [hβmul] at hmul
    linear_combination hmul
  rw [liftCDPos_even] at hkey
  unfold bAdjPos at hkey
  have hDpow := rpow_sub_half_mul_sqrt hDpos (2 * j)
  have hsign0 : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have h2pow0 : ((2 : ℂ) ^ (2 * (2 * j) + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hkey2 : (2 : ℂ) ^ (2 * j + 1) * (Real.sqrt (D.natAbs : ℝ) : ℂ) *
        H₀.coeff D.natAbs ^ 2 * (petOne f₀ : ℂ) =
      ((D : ℂ) / 2) ^ (2 * j) * (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ) * (plusPetPos H₀ : ℂ) := by
    apply mul_left_cancel₀ hsign0
    linear_combination hkey
  rw [div_eq_div_iff hPh hPf]
  apply mul_right_cancel₀ hsqD
  have h2split : (2 : ℂ) ^ (2 * (2 * j) + 1) = (2 : ℂ) ^ (2 * j) * (2 : ℂ) ^ (2 * j + 1) := by
    rw [← pow_add]; congr 1; omega
  have hLHS : H₀.coeff D.natAbs ^ 2 * (petOne f₀ : ℂ) * (Real.sqrt (D.natAbs : ℝ) : ℂ) =
      ((2 : ℂ) ^ (2 * j + 1))⁻¹ *
        ((2 : ℂ) ^ (2 * j + 1) * (Real.sqrt (D.natAbs : ℝ) : ℂ) *
          H₀.coeff D.natAbs ^ 2 * (petOne f₀ : ℂ)) := by
    field_simp
  rw [hLHS, hkey2, div_pow, ← hDpow, h2split]
  field_simp

/-- **Generic 1D Kohnen–Zagier (1981, Theorem 1) for all positive fundamental discriminants
`D > 0` (including `D = 1`)** in the classical `Γ₀(4)` Petersson norm `plusPetPosNorm`:
`c(D)² / ⟨H₀, H₀⟩_{Γ₀(4)} = ((2j−1)!/π^{2j}) D^{2j−1/2} L(f₀ ⊗ χ_D, 2j) / ⟨f₀, f₀⟩`. -/
theorem kohnenZagierPosAllD_of_dim_one {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    H₀.coeff D.natAbs ^ 2 / (plusPetPosNorm H₀ : ℂ) =
      (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        (((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ) / (petOne f₀ : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have hraw := kohnenZagierPosAllD_raw_of_dim_one hj hD hDpos H₀ hHpet hHdim hHreal f₀ hfpet hfdim
    hfreal
  have hnorm : (plusPetPosNorm H₀ : ℂ) =
      ((2 : ℂ) ^ (2 * (2 * j) + 1))⁻¹ * (plusPetPos H₀ : ℂ) := by
    unfold plusPetPosNorm
    rw [four_rpow_neg_half_eq]
    push_cast
    rfl
  have h2pow0 : ((2 : ℂ) ^ (2 * (2 * j) + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hnorm, div_mul_eq_div_div_swap, hraw]
  field_simp

/-! ## Generic Waldspurger corollaries and `D = 1` integer-square ratios -/

/-- Explicit real-valued formula for `L(f₀ ⊗ χ_D, 2j)` for every fundamental `D > 0`
(including `D = 1`). -/
theorem L_twistOne_chiD_pos_re_eq {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
        (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ)).re =
      (π ^ (2 * j) / ((2 * j - 1).factorial : ℝ)) *
        (D.natAbs : ℝ) ^ (-(((2 * j : ℕ) : ℝ) - 1 / 2)) *
        (petOne f₀ / plusPetPosNorm H₀) * (H₀.coeff D.natAbs).re ^ 2 := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have hkz := kohnenZagierPosAllD_of_dim_one hj hD hDpos H₀ hHpet hHdim hHreal f₀ hfpet hfdim hfreal
  have hL : ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
      (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ) =
      ((ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
        (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ)).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using L_twistOne_chiD_pos_im_eq_zero (by omega) hD hDpos f₀ hfreal
  have hc : H₀.coeff D.natAbs = ((H₀.coeff D.natAbs).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hHreal D.natAbs
  rw [hL, hc] at hkz
  have hre : (H₀.coeff D.natAbs).re ^ 2 / plusPetPosNorm H₀ =
      (((2 * j - 1).factorial : ℝ) / π ^ (2 * j) *
          (D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) / petOne f₀) *
        (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ)).re := by
    have h1 := congrArg Complex.re hkz
    have hC1 : ((H₀.coeff D.natAbs).re : ℂ) ^ 2 / (plusPetPosNorm H₀ : ℂ) =
        (((H₀.coeff D.natAbs).re ^ 2 / plusPetPosNorm H₀ : ℝ) : ℂ) := by push_cast; ring
    have hC2 : (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
          (((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
          ((ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
            (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ)).re : ℂ) / (petOne f₀ : ℂ) =
        (((((2 * j - 1).factorial : ℝ) / π ^ (2 * j) *
            (D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) / petOne f₀) *
          (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
            (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ)).re : ℝ) : ℂ) := by
      push_cast; ring
    rw [hC1, hC2, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact h1
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hDpos.ne'
  have hfac : ((2 * j - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * j - 1).factorial_ne_zero
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hpow : (D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos htpos _).ne'
  have hPh : plusPetPosNorm H₀ ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hHpet).ne'
  have hPf : petOne f₀ ≠ 0 := hfpet.ne'
  rw [Real.rpow_neg htpos.le]
  field_simp at hre ⊢
  linarith

theorem L_twistOne_chiD_pos_nonneg {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    0 ≤ (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
      (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ)).re := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  rw [L_twistOne_chiD_pos_re_eq hj hD hDpos H₀ hHpet hHdim hHreal f₀ hfpet hfdim hfreal]
  have hPh : 0 < plusPetPosNorm H₀ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hHpet
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hDpos.ne'
  have hfac : (0 : ℝ) < ((2 * j - 1).factorial : ℝ) := by exact_mod_cast (2 * j - 1).factorial_pos
  have hpi : 0 < π := Real.pi_pos
  have hrp : 0 < (D.natAbs : ℝ) ^ (-(((2 * j : ℕ) : ℝ) - 1 / 2)) :=
    Real.rpow_pos_of_pos htpos _
  positivity

theorem L_twistOne_chiD_pos_pos_iff {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    0 < (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
        (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ)).re ↔
      H₀.coeff D.natAbs ≠ 0 := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  rw [L_twistOne_chiD_pos_re_eq hj hD hDpos H₀ hHpet hHdim hHreal f₀ hfpet hfdim hfreal]
  have hPh : 0 < plusPetPosNorm H₀ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hHpet
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hDpos.ne'
  have hfac : (0 : ℝ) < ((2 * j - 1).factorial : ℝ) := by exact_mod_cast (2 * j - 1).factorial_pos
  have hpi : 0 < π := Real.pi_pos
  have hpre : 0 < (π ^ (2 * j) / ((2 * j - 1).factorial : ℝ)) *
      (D.natAbs : ℝ) ^ (-(((2 * j : ℕ) : ℝ) - 1 / 2)) * (petOne f₀ / plusPetPosNorm H₀) := by
    have hrp : 0 < (D.natAbs : ℝ) ^ (-(((2 * j : ℕ) : ℝ) - 1 / 2)) :=
      Real.rpow_pos_of_pos htpos _
    positivity
  rw [mul_pos_iff_of_pos_left hpre, sq_pos_iff]
  constructor
  · intro h h0
    apply h
    rw [h0, Complex.zero_re]
  · intro h h0
    apply h
    exact Complex.ext h0 (hHreal D.natAbs)

theorem L_twistOne_chiD_pos_ne_zero_iff {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
        (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ) ≠ 0 ↔
      H₀.coeff D.natAbs ≠ 0 := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  rw [← L_twistOne_chiD_pos_pos_iff hj hD hDpos H₀ hHpet hHdim hHreal f₀ hfpet hfdim hfreal]
  have hnn := L_twistOne_chiD_pos_nonneg hj hD hDpos H₀ hHpet hHdim hHreal f₀ hfpet hfdim hfreal
  have him := L_twistOne_chiD_pos_im_eq_zero (by omega) hD hDpos f₀ hfreal
  constructor
  · intro hne
    refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
    exact Complex.ext h0.symm him
  · intro hpos h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

/-- **Untwisted central-value positivity at `D = 1`**: if `H₀.coeff 1 = 1`, then
`0 < (L(f₀, 2j)).re` and `L(f₀, 2j) ≠ 0`. -/
theorem L_untwisted_pos_of_dim_one {j : ℕ} (hj : 2 ≤ j)
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0) (hH1 : H₀.coeff 1 = 1)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0) :
    0 < (ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
      f₀ ((2 * j : ℕ) : ℂ)).re := by
  have h := (L_twistOne_chiD_pos_pos_iff hj Int.isFundamentalDiscr_one zero_lt_one H₀ hHpet hHdim
    hHreal f₀ hfpet hfdim hfreal).mpr (by simp [hH1])
  rwa [L_twistOne_chiD_one] at h

/-- **Exact ratio normalized at `D = 1`**: when `H₀.coeff 1 = 1`, for every fundamental `D > 0`,
`D^{2j−1/2} · L(f₀ ⊗ χ_D, 2j) / L(f₀, 2j) = H₀.coeff D ^ 2`. -/
theorem L_twistOne_chiD_pos_div_one {j : ℕ} (hj : 2 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (H₀ : PosPlusCuspForm (2 * j)) (hHpet : 0 < plusPetPos H₀)
    (hHdim : ∀ F : PosPlusCuspForm (2 * j), F = F.coeff 1 • H₀)
    (hHreal : ∀ N : ℕ, (H₀.coeff N).im = 0) (hH1 : H₀.coeff 1 = 1)
    (f₀ : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) (hfpet : 0 < petOne f₀)
    (hfdim : ∀ f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ), f = (qExpansion 1 f).coeff 1 • f₀)
    (hfreal : ∀ n : ℕ, ((qExpansion 1 f₀).coeff n).im = 0) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    (((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ) /
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
          f₀ ((2 * j : ℕ) : ℂ) =
      H₀.coeff D.natAbs ^ 2 := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have hD' := kohnenZagierPosAllD_of_dim_one hj hD hDpos H₀ hHpet hHdim hHreal f₀ hfpet hfdim hfreal
  have h1 := kohnenZagierPosAllD_of_dim_one hj Int.isFundamentalDiscr_one zero_lt_one H₀ hHpet
    hHdim hHreal f₀ hfpet hfdim hfreal
  rw [L_twistOne_chiD_one] at h1
  simp only [Int.natAbs_one, hH1, one_pow, Nat.cast_one, Real.one_rpow, Complex.ofReal_one,
    mul_one] at h1
  have hPh : (plusPetPosNorm H₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hHpet).ne'
  have hPf : (petOne f₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfpet.ne'
  have hL1pos := L_untwisted_pos_of_dim_one hj H₀ hHpet hHdim hHreal hH1 f₀ hfpet hfdim hfreal
  have hL1ne : ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
      f₀ ((2 * j : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hL1pos
    exact lt_irrefl 0 hL1pos
  have hfac : ((2 * j - 1).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (2 * j - 1).factorial_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hC0 : (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) / (petOne f₀ : ℂ) ≠ 0 :=
    div_ne_zero (div_ne_zero hfac (pow_ne_zero _ hpi)) hPf
  rw [div_eq_iff hL1ne]
  have h1' : (plusPetPosNorm H₀ : ℂ)⁻¹ =
      (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) / (petOne f₀ : ℂ) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ)) f₀ ((2 * j : ℕ) : ℂ) := by
    simpa [one_div, mul_div_assoc, div_mul_eq_mul_div] using h1
  have hD'' : H₀.coeff D.natAbs ^ 2 * (plusPetPosNorm H₀ : ℂ)⁻¹ =
      (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) / (petOne f₀ : ℂ) *
        ((((D.natAbs : ℝ) ^ (((2 * j : ℕ) : ℝ) - 1 / 2) : ℝ) : ℂ) *
          ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
            (twistOne (chiD hD) f₀) ((2 * j : ℕ) : ℂ)) := by
    rw [← div_eq_mul_inv, hD']
    ring
  rw [h1'] at hD''
  apply mul_left_cancel₀ hC0
  linear_combination -hD''

/-! ## Weight 12 (`S₁₂ = ℂ · Δ`, `hSix`, `λ = 6`) -/

/-- **Uniform Kohnen–Zagier (1981, Theorem 1) for Ramanujan's `Δ`** across EVERY positive
fundamental discriminant `D > 0` (including `D = 1`):
`c₆(D)² / ⟨h₆, h₆⟩_{Γ₀(4)} = (5!/π⁶) D^{11/2} L(Δ ⊗ χ_D, 6) / ⟨Δ, Δ⟩`. -/
theorem kohnenZagierDeltaAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    hSix.coeff D.natAbs ^ 2 / (plusPetPosNorm hSix : ℂ) =
      ((Nat.factorial 5 : ℂ) / (π : ℂ) ^ 6) *
        (((D.natAbs : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 12) (twistOne (chiD hD) deltaForm) 6 /
        (petOne deltaForm : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have h := kohnenZagierPosAllD_of_dim_one (j := 3) (by norm_num) hD hDpos hSix
    plusPetPos_hSix_pos eq_smul_hSix im_coeff_hSix deltaForm petOne_deltaForm_pos
    cuspForm_eq_smul_deltaForm im_coeff_deltaForm
  have hexp : (((2 * 3 : ℕ) : ℝ) - 1 / 2) = (11 : ℝ) / 2 := by norm_num
  have h6 : ((2 * 3 : ℕ) : ℂ) = 6 := by norm_num
  simpa only [hexp, h6] using h

theorem L_delta_chiD_six_nonneg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    0 ≤ (ModularForm.L (by norm_num : (0 : ℤ) < 12) (twistOne (chiD hD) deltaForm) 6).re :=
  L_twistOne_chiD_pos_nonneg (j := 3) (by norm_num) hD hDpos hSix plusPetPos_hSix_pos eq_smul_hSix
    im_coeff_hSix deltaForm petOne_deltaForm_pos cuspForm_eq_smul_deltaForm im_coeff_deltaForm

theorem L_delta_chiD_six_pos_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    0 < (ModularForm.L (by norm_num : (0 : ℤ) < 12) (twistOne (chiD hD) deltaForm) 6).re ↔
      hSix.coeff D.natAbs ≠ 0 :=
  L_twistOne_chiD_pos_pos_iff (j := 3) (by norm_num) hD hDpos hSix plusPetPos_hSix_pos eq_smul_hSix
    im_coeff_hSix deltaForm petOne_deltaForm_pos cuspForm_eq_smul_deltaForm im_coeff_deltaForm

theorem L_delta_chiD_six_ne_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ModularForm.L (by norm_num : (0 : ℤ) < 12) (twistOne (chiD hD) deltaForm) 6 ≠ 0 ↔
      hSix.coeff D.natAbs ≠ 0 :=
  L_twistOne_chiD_pos_ne_zero_iff (j := 3) (by norm_num) hD hDpos hSix plusPetPos_hSix_pos
    eq_smul_hSix im_coeff_hSix deltaForm petOne_deltaForm_pos cuspForm_eq_smul_deltaForm
    im_coeff_deltaForm

/-- **Exact integer-square ratio for `Δ`** for every positive fundamental `D > 0`:
`D^{11/2} L(Δ ⊗ χ_D, 6) / L(Δ, 6) = c₆(D)²`. -/
theorem L_delta_chiD_six_div_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    (((D.natAbs : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 12) (twistOne (chiD hD) deltaForm) 6 /
        ModularForm.L (by norm_num : (0 : ℤ) < 12) deltaForm 6 =
      hSix.coeff D.natAbs ^ 2 := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have h := L_twistOne_chiD_pos_div_one (j := 3) (by norm_num) hD hDpos hSix plusPetPos_hSix_pos
    eq_smul_hSix im_coeff_hSix hSix_coeff_one deltaForm petOne_deltaForm_pos
    cuspForm_eq_smul_deltaForm im_coeff_deltaForm
  have hexp : (((2 * 3 : ℕ) : ℝ) - 1 / 2) = (11 : ℝ) / 2 := by norm_num
  have h6 : ((2 * 3 : ℕ) : ℂ) = 6 := by norm_num
  simpa only [hexp, h6] using h

/-! ## Weight 16 (`S₁₆ = ℂ · ΔE₄`, `hEight`, `λ = 8`) -/

/-- **Uniform Kohnen–Zagier (1981, Theorem 1) for `ΔE₄`** across EVERY positive fundamental
discriminant `D > 0` (including `D = 1`):
`c₈(D)² / ⟨h₈, h₈⟩_{Γ₀(4)} = (7!/π⁸) D^{15/2} L(ΔE₄ ⊗ χ_D, 8) / ⟨ΔE₄, ΔE₄⟩`. -/
theorem kohnenZagierDeltaE4AllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    hEight.coeff D.natAbs ^ 2 / (plusPetPosNorm hEight : ℂ) =
      ((Nat.factorial 7 : ℂ) / (π : ℂ) ^ 8) *
        (((D.natAbs : ℝ) ^ ((15 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 16) (twistOne (chiD hD) deltaE4Form) 8 /
        (petOne deltaE4Form : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have h := kohnenZagierPosAllD_of_dim_one (j := 4) (by norm_num) hD hDpos hEight
    plusPetPos_hEight_pos eq_smul_hEight im_coeff_hEight deltaE4Form petOne_deltaE4Form_pos
    cuspForm_eq_smul_deltaE4Form im_coeff_deltaE4Form
  have hexp : (((2 * 4 : ℕ) : ℝ) - 1 / 2) = (15 : ℝ) / 2 := by norm_num
  have h8 : ((2 * 4 : ℕ) : ℂ) = 8 := by norm_num
  simpa only [hexp, h8] using h

theorem L_deltaE4_chiD_eight_nonneg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    0 ≤ (ModularForm.L (by norm_num : (0 : ℤ) < 16) (twistOne (chiD hD) deltaE4Form) 8).re :=
  L_twistOne_chiD_pos_nonneg (j := 4) (by norm_num) hD hDpos hEight plusPetPos_hEight_pos
    eq_smul_hEight im_coeff_hEight deltaE4Form petOne_deltaE4Form_pos
    cuspForm_eq_smul_deltaE4Form im_coeff_deltaE4Form

theorem L_deltaE4_chiD_eight_pos_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    0 < (ModularForm.L (by norm_num : (0 : ℤ) < 16) (twistOne (chiD hD) deltaE4Form) 8).re ↔
      hEight.coeff D.natAbs ≠ 0 :=
  L_twistOne_chiD_pos_pos_iff (j := 4) (by norm_num) hD hDpos hEight plusPetPos_hEight_pos
    eq_smul_hEight im_coeff_hEight deltaE4Form petOne_deltaE4Form_pos
    cuspForm_eq_smul_deltaE4Form im_coeff_deltaE4Form

theorem L_deltaE4_chiD_eight_ne_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ModularForm.L (by norm_num : (0 : ℤ) < 16) (twistOne (chiD hD) deltaE4Form) 8 ≠ 0 ↔
      hEight.coeff D.natAbs ≠ 0 :=
  L_twistOne_chiD_pos_ne_zero_iff (j := 4) (by norm_num) hD hDpos hEight plusPetPos_hEight_pos
    eq_smul_hEight im_coeff_hEight deltaE4Form petOne_deltaE4Form_pos
    cuspForm_eq_smul_deltaE4Form im_coeff_deltaE4Form

theorem L_deltaE4_eight_pos :
    0 < (ModularForm.L (by norm_num : (0 : ℤ) < 16) deltaE4Form 8).re :=
  L_untwisted_pos_of_dim_one (j := 4) (by norm_num) hEight plusPetPos_hEight_pos eq_smul_hEight
    im_coeff_hEight hEight_coeff_one deltaE4Form petOne_deltaE4Form_pos
    cuspForm_eq_smul_deltaE4Form im_coeff_deltaE4Form

/-- **Exact integer-square ratio for `ΔE₄`** for every positive fundamental `D > 0`:
`D^{15/2} L(ΔE₄ ⊗ χ_D, 8) / L(ΔE₄, 8) = c₈(D)²`. -/
theorem L_deltaE4_chiD_eight_div_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    (((D.natAbs : ℝ) ^ ((15 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 16) (twistOne (chiD hD) deltaE4Form) 8 /
        ModularForm.L (by norm_num : (0 : ℤ) < 16) deltaE4Form 8 =
      hEight.coeff D.natAbs ^ 2 := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have h := L_twistOne_chiD_pos_div_one (j := 4) (by norm_num) hD hDpos hEight
    plusPetPos_hEight_pos eq_smul_hEight im_coeff_hEight hEight_coeff_one deltaE4Form
    petOne_deltaE4Form_pos cuspForm_eq_smul_deltaE4Form im_coeff_deltaE4Form
  have hexp : (((2 * 4 : ℕ) : ℝ) - 1 / 2) = (15 : ℝ) / 2 := by norm_num
  have h8 : ((2 * 4 : ℕ) : ℂ) = 8 := by norm_num
  simpa only [hexp, h8] using h

/-! ## Weight 20 (`S₂₀ = ℂ · ΔE₄²`, `hTenPos`, `λ = 10`) -/

/-- **Uniform Kohnen–Zagier (1981, Theorem 1) for `ΔE₄²`** across EVERY positive fundamental
discriminant `D > 0` (including `D = 1`):
`c₁₀(D)² / ⟨h₁₀, h₁₀⟩_{Γ₀(4)} = (9!/π¹⁰) D^{19/2} L(ΔE₄² ⊗ χ_D, 10) / ⟨ΔE₄², ΔE₄²⟩`. -/
theorem kohnenZagierDeltaE4SqAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    hTenPos.coeff D.natAbs ^ 2 / (plusPetPosNorm hTenPos : ℂ) =
      ((Nat.factorial 9 : ℂ) / (π : ℂ) ^ 10) *
        (((D.natAbs : ℝ) ^ ((19 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 20) (twistOne (chiD hD) deltaE4SqForm) 10 /
        (petOne deltaE4SqForm : ℂ) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have h := kohnenZagierPosAllD_of_dim_one (j := 5) (by norm_num) hD hDpos hTenPos
    plusPetPos_hTenPos_pos eq_smul_hTenPos im_coeff_hTenPos deltaE4SqForm petOne_deltaE4SqForm_pos
    cuspForm_eq_smul_deltaE4SqForm im_coeff_deltaE4SqForm
  have hexp : (((2 * 5 : ℕ) : ℝ) - 1 / 2) = (19 : ℝ) / 2 := by norm_num
  have h10 : ((2 * 5 : ℕ) : ℂ) = 10 := by norm_num
  simpa only [hexp, h10] using h

theorem L_deltaE4Sq_chiD_ten_nonneg {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    0 ≤ (ModularForm.L (by norm_num : (0 : ℤ) < 20) (twistOne (chiD hD) deltaE4SqForm) 10).re :=
  L_twistOne_chiD_pos_nonneg (j := 5) (by norm_num) hD hDpos hTenPos plusPetPos_hTenPos_pos
    eq_smul_hTenPos im_coeff_hTenPos deltaE4SqForm petOne_deltaE4SqForm_pos
    cuspForm_eq_smul_deltaE4SqForm im_coeff_deltaE4SqForm

theorem L_deltaE4Sq_chiD_ten_pos_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    0 < (ModularForm.L (by norm_num : (0 : ℤ) < 20) (twistOne (chiD hD) deltaE4SqForm) 10).re ↔
      hTenPos.coeff D.natAbs ≠ 0 :=
  L_twistOne_chiD_pos_pos_iff (j := 5) (by norm_num) hD hDpos hTenPos plusPetPos_hTenPos_pos
    eq_smul_hTenPos im_coeff_hTenPos deltaE4SqForm petOne_deltaE4SqForm_pos
    cuspForm_eq_smul_deltaE4SqForm im_coeff_deltaE4SqForm

theorem L_deltaE4Sq_chiD_ten_ne_zero_iff {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    ModularForm.L (by norm_num : (0 : ℤ) < 20) (twistOne (chiD hD) deltaE4SqForm) 10 ≠ 0 ↔
      hTenPos.coeff D.natAbs ≠ 0 :=
  L_twistOne_chiD_pos_ne_zero_iff (j := 5) (by norm_num) hD hDpos hTenPos plusPetPos_hTenPos_pos
    eq_smul_hTenPos im_coeff_hTenPos deltaE4SqForm petOne_deltaE4SqForm_pos
    cuspForm_eq_smul_deltaE4SqForm im_coeff_deltaE4SqForm

theorem L_deltaE4Sq_ten_pos :
    0 < (ModularForm.L (by norm_num : (0 : ℤ) < 20) deltaE4SqForm 10).re :=
  L_untwisted_pos_of_dim_one (j := 5) (by norm_num) hTenPos plusPetPos_hTenPos_pos eq_smul_hTenPos
    im_coeff_hTenPos hTenPos_coeff_one deltaE4SqForm petOne_deltaE4SqForm_pos
    cuspForm_eq_smul_deltaE4SqForm im_coeff_deltaE4SqForm

/-- **Exact integer-square ratio for `ΔE₄²`** for every positive fundamental `D > 0`:
`D^{19/2} L(ΔE₄² ⊗ χ_D, 10) / L(ΔE₄², 10) = c₁₀(D)²`. -/
theorem L_deltaE4Sq_chiD_ten_div_one {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
    (((D.natAbs : ℝ) ^ ((19 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 20) (twistOne (chiD hD) deltaE4SqForm) 10 /
        ModularForm.L (by norm_num : (0 : ℤ) < 20) deltaE4SqForm 10 =
      hTenPos.coeff D.natAbs ^ 2 := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have h := L_twistOne_chiD_pos_div_one (j := 5) (by norm_num) hD hDpos hTenPos
    plusPetPos_hTenPos_pos eq_smul_hTenPos im_coeff_hTenPos hTenPos_coeff_one deltaE4SqForm
    petOne_deltaE4SqForm_pos cuspForm_eq_smul_deltaE4SqForm im_coeff_deltaE4SqForm
  have hexp : (((2 * 5 : ℕ) : ℝ) - 1 / 2) = (19 : ℝ) / 2 := by norm_num
  have h10 : ((2 * 5 : ℕ) : ℂ) = 10 := by norm_num
  simpa only [hexp, h10] using h

/-! ## Critical-value positivity of Ramanujan's `Δ`: `L(Δ, 2) > 0`, `L(Δ, 4) > 0`, `L(Δ, 6) > 0` -/

/-- `L(Δ, 6)` is real. -/
theorem L_delta_six_im_eq_zero : (TauTrack.Cohomology.LΔ 6).im = 0 := by
  have h := L_twistOne_chiD_pos_im_eq_zero (j := 3) (by norm_num) Int.isFundamentalDiscr_one
    zero_lt_one deltaForm im_coeff_deltaForm
  rw [L_twistOne_chiD_one] at h
  exact h

/-- **`L(Δ, 6) > 0`** unconditionally (from `kohnenZagierDeltaAllD` at `D = 1` and
`hSix.coeff 1 = 1`). -/
theorem L_delta_six_pos : 0 < (TauTrack.Cohomology.LΔ 6).re :=
  L_untwisted_pos_of_dim_one (j := 3) (by norm_num) hSix plusPetPos_hSix_pos eq_smul_hSix
    im_coeff_hSix hSix_coeff_one deltaForm petOne_deltaForm_pos cuspForm_eq_smul_deltaForm
    im_coeff_deltaForm

/-- **`L(Δ, 6) ≠ 0`** unconditionally. -/
theorem L_delta_six_ne_zero : TauTrack.Cohomology.LΔ 6 ≠ 0 := by
  intro h0
  have hpos := L_delta_six_pos
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **`L(Δ, 2)` is real** (via `L(Δ, 6) = (π⁴ / 18) L(Δ, 2)`). -/
theorem L_delta_two_im_eq_zero : (TauTrack.Cohomology.LΔ 2).im = 0 := by
  have h6 := TauTrack.Cohomology.L_delta_six
  have hc : ((π : ℂ) ^ 4 / 18) = (((π ^ 4 / 18 : ℝ) : ℂ)) := by push_cast; ring
  have him := congrArg Complex.im h6
  rw [L_delta_six_im_eq_zero, hc, Complex.im_ofReal_mul] at him
  have hpos : (0 : ℝ) < π ^ 4 / 18 := by positivity
  exact (mul_eq_zero.mp him.symm).resolve_left hpos.ne'

/-- **`L(Δ, 2) > 0`** unconditionally (via `L(Δ, 6) = (π⁴ / 18) L(Δ, 2)` and `L(Δ, 6) > 0`). -/
theorem L_delta_two_pos : 0 < (TauTrack.Cohomology.LΔ 2).re := by
  have h6 := TauTrack.Cohomology.L_delta_six
  have hc : ((π : ℂ) ^ 4 / 18) = (((π ^ 4 / 18 : ℝ) : ℂ)) := by push_cast; ring
  have hre := congrArg Complex.re h6
  rw [hc, Complex.re_ofReal_mul] at hre
  have hpos6 := L_delta_six_pos
  rw [hre] at hpos6
  exact pos_of_mul_pos_right hpos6 (by positivity : (0 : ℝ) ≤ π ^ 4 / 18)

/-- **`L(Δ, 2) ≠ 0`** unconditionally. -/
theorem L_delta_two_ne_zero : TauTrack.Cohomology.LΔ 2 ≠ 0 := by
  intro h0
  have hpos := L_delta_two_pos
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **`L(Δ, 4)` is real** (via `L(Δ, 4) = (25 π² / 72) L(Δ, 2)`). -/
theorem L_delta_four_im_eq_zero : (TauTrack.Cohomology.LΔ 4).im = 0 := by
  have h4 := TauTrack.Cohomology.L_delta_four
  have hc : 25 * (π : ℂ) ^ 2 / 72 = (((25 * π ^ 2 / 72 : ℝ) : ℂ)) := by push_cast; ring
  rw [h4, hc, Complex.im_ofReal_mul, L_delta_two_im_eq_zero, mul_zero]

/-- **`L(Δ, 4) > 0`** unconditionally (via `L(Δ, 4) = (25 π² / 72) L(Δ, 2)` and `L(Δ, 2) > 0`). -/
theorem L_delta_four_pos : 0 < (TauTrack.Cohomology.LΔ 4).re := by
  have h4 := TauTrack.Cohomology.L_delta_four
  have hc : 25 * (π : ℂ) ^ 2 / 72 = (((25 * π ^ 2 / 72 : ℝ) : ℂ)) := by push_cast; ring
  rw [h4, hc, Complex.re_ofReal_mul]
  exact mul_pos (by positivity) L_delta_two_pos

/-- **`L(Δ, 4) ≠ 0`** unconditionally. -/
theorem L_delta_four_ne_zero : TauTrack.Cohomology.LΔ 4 ≠ 0 := by
  intro h0
  have hpos := L_delta_four_pos
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end TauTrack.ShimuraKohnen
