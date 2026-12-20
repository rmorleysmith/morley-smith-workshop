module

public import TauTrack.ShimuraKohnen.PosPlusSpace
public import TauTrack.ShimuraKohnen.PoincareJacobi
public import TauTrack.ShimuraKohnen.LiftFourier
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Algebra.DirectSum.Internal
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Coordinate
import all TauCeti.Analysis.Meromorphic.Germ
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.Modular.Generators
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.RepresentationTheory.Subrepresentation
import all TauCeti.Topology.PathComponent
import all TauTrack.Braiding.Metaplectic
import all TauTrack.Braiding.RankOneCondense
import all TauTrack.Braiding.RankOnePlus
import all TauTrack.Haberland.PeterssonPlane
import all TauTrack.RankinSelberg.CosetSum
import all TauTrack.RankinSelberg.Unfolding
import all TauTrack.S54.Gauss32
import all TauTrack.S73.RotationAverage
import all TauTrack.ShimuraKohnen.PoincareJacobi
import all TauTrack.ShimuraKohnen.PosPlusSpace
import all TauTrack.Siegel.LevelOneSeries
import TauCeti.Data.Multiset.Rel
import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.Topology.MetricSpace.Antilipschitz

/-!
# Direct `Mp₂(ℤ)` vector-valued Poincaré series `P_{λ, D}` for `posRep 1`

For every even `λ ≥ 4` and every positive integer `D` with `D ≡ 0, 1 (mod 4)`, this file
constructs the vector-valued Poincaré series `P_{λ, D} ∈ S⁺_{λ + 1/2}` directly on `Mp₂(ℤ)`
for the Weil representation `posRep 1` of `⟨2⟩`, with no Jacobi variable `z` and no fibre
integral.

* **Section 1 (Unitarity and Petersson invariance).** `posRep_one_unitary` (by `mp_induction`
  on `s, r`), `norm_mAut_eq` (`‖mAut k g τ‖ = ‖denom (toSL g) τ‖^{-(k/2)}`), and pointwise
  Petersson invariance `petersson_inner_mslash`.
* **Section 2 (Seed and coset independence).** `seedPos D` (supported on `μ_D = (D : ZMod 2)`
  with value `e(Dτ/4)`), invariance under `t`, `s²` (for even `λ`), and `s⁴`, and bottom-row
  well-definedness `mslash_seedPos_eq_of_row`, defining `termPos lam D v`.
* **Section 3 (Convergence, holomorphy, modularity, cusp decay).** Sharp termwise bound
  `norm_termPos_le`, compact Eisenstein majorant `exists_majorantPos`, locally uniform
  convergence `tendstoLocallyUniformlyOn_poincarePosC`, holomorphy `differentiableOn_poincarePosC`,
  `Mp₂(ℤ)`-invariance `mslash_poincarePosVec`, and cusp decay `tendsto_poincarePosVec_atImInfty`.
* **Section 4 (Fourier expansion and `poincarePos : PosPlusCuspForm lam`).** Extraction of
  `q`-expansions via `UpperHalfPlane.hasSum_qExpansion` (period `1` on `μ = 0`, period `4` on
  `μ = 1` with `T`-law forcing support on `N ≡ 1 (4)`), bundling into `poincarePos`.
* **Section 5 (General unfolding and reproducing identity).** `kappaPos lam D =
  Γ(λ − 1/2) / (πD)^{λ − 1/2}`, the container `PosPlusPair lam` (covering both holomorphic
  forms and non-holomorphic adjoints `adjMuPos`), `integral_fdo_poincarePos_pair`,
  `integral_fdo_poincarePos_pair_Ioo`, `plusInnerPos_poincarePos_of_decay`, and
  `plusInnerPos_poincarePos`.
* **Section 6 (One-dimensional specialization for `λ = 6, 8, 10`).** Explicit proportionality
  `poincarePos_eq_smul_hSix`, `poincarePos_eq_smul_hEight`, `poincarePos_eq_smul_hTenPos`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open UpperHalfPlane hiding I
open scoped Real ComplexConjugate Interval MatrixGroups UpperHalfPlane ModularForm Manifold

namespace TauTrack.ShimuraKohnen.PoincarePos

open TauTrack.Braiding.WeilOwn
open TauTrack.Braiding.Metaplectic TauTrack.Braiding.HalfIntegralBridge
open TauTrack.Braiding.RankOnePlus TauTrack.Braiding.RankOneCondense
open TauTrack.Siegel (jden jmob jden_ne_zero im_jmob im_jmob_pos jden_mul jmob_mul det_SL2
  qser hasSum_qser qser_coeff_eq_zero_of_eq_zero)
open TauTrack.RankinSelberg (Pairs pairLift pairLift_row isCoprime_pair strip GammaInf
  cosetOfPair measurableSet_strip pt im_pt coe_pt)
open TauTrack.ShimuraKohnen
open TauTrack.ShimuraKohnen.PosPlusSpace

/-! ## Section 1: Unitarity of `posRep 1`, norm of `mAut`, and Petersson invariance -/

private theorem zmod2_cases (μ : ZMod 2) : μ = 0 ∨ μ = 1 := by
  match μ with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private theorem sum_zmod2 (f : ZMod 2 → ℂ) : ∑ μ : ZMod 2, f μ = f 0 + f 1 := by
  exact Fin.sum_univ_two f

private theorem posRep_one_t_unitary (v w : ZMod 2 → ℂ) :
    ∑ μ : ZMod 2, (posRep 1 t : Module.End ℂ (posModule 1 → ℂ)) v μ *
        conj ((posRep 1 t : Module.End ℂ (posModule 1 → ℂ)) w μ) =
      ∑ μ : ZMod 2, v μ * conj (w μ) := by
  rw [sum_zmod2, sum_zmod2, posRep_one_t_apply v 0, posRep_one_t_apply w 0,
    posRep_one_t_apply v 1, posRep_one_t_apply w 1]
  simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, one_mul, map_mul, Complex.conj_I]
  linear_combination (-(v 1 * conj (w 1))) * I_sq

private theorem posRep_one_s_unitary (v w : ZMod 2 → ℂ) :
    ∑ μ : ZMod 2, (posRep 1 s : Module.End ℂ (posModule 1 → ℂ)) v μ *
        conj ((posRep 1 s : Module.End ℂ (posModule 1 → ℂ)) w μ) =
      ∑ μ : ZMod 2, v μ * conj (w μ) := by
  rw [sum_zmod2, sum_zmod2, posRep_one_s_apply v 0, posRep_one_s_apply w 0,
    posRep_one_s_apply v 1, posRep_one_s_apply w 1]
  simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, one_mul, neg_one_mul, map_mul,
    map_div₀, map_sub, map_add, map_one, map_ofNat, map_neg, Complex.conj_I]
  linear_combination (-(v 0 * conj (w 0) + v 1 * conj (w 1)) / 2) * I_sq

/-- **Unitarity of `posRep 1`**: for every `g : Mp2Z`, `posRep 1 g` preserves the standard
Hermitian inner product on `ZMod 2 → ℂ`. -/
theorem posRep_one_unitary (g : Mp2Z) (v w : ZMod 2 → ℂ) :
    ∑ μ : ZMod 2, (posRep 1 g : Module.End ℂ (posModule 1 → ℂ)) v μ *
        conj ((posRep 1 g : Module.End ℂ (posModule 1 → ℂ)) w μ) =
      ∑ μ : ZMod 2, v μ * conj (w μ) := by
  refine mp_induction (P := fun g ↦ ∀ v w : ZMod 2 → ℂ,
      ∑ μ : ZMod 2, (posRep 1 g : Module.End ℂ (posModule 1 → ℂ)) v μ *
          conj ((posRep 1 g : Module.End ℂ (posModule 1 → ℂ)) w μ) =
        ∑ μ : ZMod 2, v μ * conj (w μ))
    ?_ ?_ ?_ ?_ g v w
  · intro v w
    simp only [map_one, Units.val_one, one_apply_eq_self]
  · exact posRep_one_s_unitary
  · intro v w
    rw [r_eq_s_mul_t]
    simp only [map_mul, Units.val_mul, mul_apply_eq_comp]
    rw [posRep_one_s_unitary, posRep_one_t_unitary]
  · intro a b ha hb v w
    simp only [map_mul, Units.val_mul, mul_apply_eq_comp]
    rw [ha, hb]

/-- Unitarity of the inverse operator `(posRep 1 g)⁻¹`. -/
theorem posRep_one_inv_unitary (g : Mp2Z) (v w : ZMod 2 → ℂ) :
    ∑ μ : ZMod 2, (↑(posRep 1 g)⁻¹ : Module.End ℂ (posModule 1 → ℂ)) v μ *
        conj ((↑(posRep 1 g)⁻¹ : Module.End ℂ (posModule 1 → ℂ)) w μ) =
      ∑ μ : ZMod 2, v μ * conj (w μ) := by
  simpa only [← map_inv] using posRep_one_unitary g⁻¹ v w

/-- Squared-norm preservation by `(posRep 1 g)⁻¹`. -/
theorem posRep_one_inv_norm_sq (g : Mp2Z) (v : ZMod 2 → ℂ) :
    ‖(↑(posRep 1 g)⁻¹ : Module.End ℂ (posModule 1 → ℂ)) v 0‖ ^ 2 +
        ‖(↑(posRep 1 g)⁻¹ : Module.End ℂ (posModule 1 → ℂ)) v 1‖ ^ 2 =
      ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  have h := posRep_one_inv_unitary g v v
  rw [sum_zmod2, sum_zmod2, Complex.mul_conj, Complex.mul_conj, Complex.mul_conj,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

private theorem coe_smul_eq_jmob (g : SL(2, ℤ)) (z : ℍ) : ((g • z : ℍ) : ℂ) = jmob g z := by
  simp [jmob, jden, UpperHalfPlane.coe_specialLinearGroup_apply]

private theorem jden_eq_denom (g : SL(2, ℤ)) (τ : ℍ) :
    jden g τ = UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ := by
  simp [jden, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private theorem norm_halfPow (z : ℂ) : ‖halfPow z‖ = ‖z‖ ^ ((1 : ℝ) / 2) := by
  have hsq : ‖halfPow z‖ ^ 2 = (‖z‖ ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [← norm_pow, halfPow_sq, ← Real.rpow_natCast (‖z‖ ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul (norm_nonneg z)]
    norm_num
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _) two_ne_zero).mp hsq

private theorem norm_mAut_one_jden (g : Mp2Z) (τ : ℍ) :
    ‖mAut 1 g τ‖ = ‖jden (toSL g) τ‖ ^ (-(1 / 2 : ℝ)) := by
  refine mp_induction (P := fun g ↦ ∀ τ : ℍ,
      ‖mAut 1 g τ‖ = ‖jden (toSL g) τ‖ ^ (-(1 / 2 : ℝ))) ?_ ?_ ?_ ?_ g τ
  · intro τ
    rw [mAut_one, map_one]
    simp [jden]
  · intro τ
    rw [mAut_s, toSL_s, pow_one, norm_inv, norm_halfPow, Real.rpow_neg (norm_nonneg _)]
    have hjd : jden ModularGroup.S τ = (τ : ℂ) := by simp [jden, ModularGroup.coe_S]
    rw [hjd]
  · intro τ
    rw [mAut_r, toSL_r, pow_one, norm_inv, norm_halfPow, Real.rpow_neg (norm_nonneg _)]
    have hjd : jden TauCeti.ModularGroup.R τ = (τ : ℂ) + 1 := by
      simp [jden, TauCeti.ModularGroup.R, ModularGroup.coe_S, ModularGroup.coe_T]
    rw [hjd]
  · intro a b ha hb τ
    rw [mAut_mul, norm_mul, hb, ha, map_mul, coe_smul_eq_jmob,
      jden_mul (toSL a) (toSL b) τ.im_pos, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_comm]

/-- **Norm of the metaplectic automorphy factor** in terms of `jden`:
`‖mAut k g τ‖ = ‖jden (toSL g) τ‖ ^ (-(k / 2))` (note `mAut` already carries the inverse
`(√(cτ + d))⁻¹` matching `mslash_apply`). -/
theorem norm_mAut_eq_jden (k : ℕ) (g : Mp2Z) (τ : ℍ) :
    ‖mAut k g τ‖ = ‖jden (toSL g) τ‖ ^ (-((k : ℝ) / 2)) := by
  rw [mAut_pow, norm_pow, norm_mAut_one_jden, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

/-- **Norm of the metaplectic automorphy factor**:
`‖mAut k g τ‖ = ‖UpperHalfPlane.denom (mapGL ℝ (toSL g)) τ‖ ^ (-(k / 2))`. -/
theorem norm_mAut_eq (k : ℕ) (g : Mp2Z) (τ : ℍ) :
    ‖mAut k g τ‖ =
      ‖UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (toSL g)) τ‖ ^
        (-((k : ℝ) / 2)) := by
  rw [← jden_eq_denom, norm_mAut_eq_jden]

private theorem im_smul_eq_div_norm_jden_sq (g : SL(2, ℤ)) (τ : ℍ) :
    (g • τ).im = τ.im / ‖jden g τ‖ ^ 2 := by
  rw [← UpperHalfPlane.coe_im, coe_smul_eq_jmob, im_jmob, Complex.normSq_eq_norm_sq,
    UpperHalfPlane.coe_im]

/-- **Pointwise Petersson invariance** under `mslash (2 * lam + 1) (posRep 1)`:
`⟨(F ∣ g)(τ), (G ∣ g)(τ)⟩ · Im(τ)^{λ + 1/2} = ⟨F(gτ), G(gτ)⟩ · Im(gτ)^{λ + 1/2}`. -/
theorem petersson_inner_mslash (lam : ℕ) (g : Mp2Z)
    (F G : ℍ → (posModule 1 → ℂ)) (τ : ℍ) :
    (∑ μ : ZMod 2, mslash (2 * lam + 1) (posRep 1) g F τ μ *
        conj (mslash (2 * lam + 1) (posRep 1) g G τ μ)) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) =
      (∑ μ : ZMod 2, F (toSL g • τ) μ * conj (G (toSL g • τ) μ)) *
        (((toSL g • τ).im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  have hj0 : 0 < ‖jden (toSL g) τ‖ := norm_pos_iff.mpr (jden_ne_zero (toSL g) τ.im_pos)
  have hm : mAut (2 * lam + 1) g τ * conj (mAut (2 * lam + 1) g τ) =
      ((‖jden (toSL g) τ‖ ^ (-(2 * ((lam : ℝ) + 1 / 2))) : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mAut_eq_jden,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hj0.le]
    congr 2
    push_cast
    ring
  have him : ‖jden (toSL g) τ‖ ^ (-(2 * ((lam : ℝ) + 1 / 2))) * τ.im ^ ((lam : ℝ) + 1 / 2) =
      (toSL g • τ).im ^ ((lam : ℝ) + 1 / 2) := by
    rw [im_smul_eq_div_norm_jden_sq, Real.div_rpow τ.im_pos.le (sq_nonneg _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hj0.le, Real.rpow_neg hj0.le,
      div_eq_inv_mul, Nat.cast_ofNat]
    ring
  have hsum :
      ∑ μ : ZMod 2, mslash (2 * lam + 1) (posRep 1) g F τ μ *
          conj (mslash (2 * lam + 1) (posRep 1) g G τ μ) =
        (mAut (2 * lam + 1) g τ * conj (mAut (2 * lam + 1) g τ)) *
          ∑ μ : ZMod 2, F (toSL g • τ) μ * conj (G (toSL g • τ) μ) := by
    rw [← posRep_one_inv_unitary g (F (toSL g • τ)) (G (toSL g • τ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mslash_apply, mslash_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul]
    ring
  rw [hsum, hm, mul_right_comm, ← Complex.ofReal_mul, him, mul_comm]

/-- Real Petersson norm invariance for any `mslash (2 * lam + 1) (posRep 1)`-invariant vector. -/
theorem petNorm_smul_of_mslash {lam : ℕ} {F : ℍ → (posModule 1 → ℂ)}
    (hF : ∀ g : Mp2Z, mslash (2 * lam + 1) (posRep 1) g F = F) (γ : SL(2, ℤ)) (τ : ℍ) :
    (‖F (γ • τ) 0‖ ^ 2 + ‖F (γ • τ) 1‖ ^ 2) * (γ • τ).im ^ ((lam : ℝ) + 1 / 2) =
      (‖F τ 0‖ ^ 2 + ‖F τ 1‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2) := by
  obtain ⟨g, rfl⟩ := toSL_surjective γ
  have h := petersson_inner_mslash lam g F F τ
  rw [hF g, sum_zmod2, sum_zmod2, Complex.mul_conj, Complex.mul_conj, Complex.mul_conj,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h.symm

/-! ## Section 2: The seed `seedPos D`, stabilizer, and coset independence -/

/-- The Poincaré seed `e(Dτ/4) · e_{μ_D}` supported on coordinate `(D : ZMod 2)`. -/
noncomputable def seedPos (D : ℕ) (τ : ℍ) : posModule 1 → ℂ :=
  fun μ ↦ if μ = (D : ZMod 2) then cexp (2 * π * I * (D : ℂ) * (τ : ℂ) / 4) else 0

private theorem zmod2_cast_of_mod_four {D : ℕ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    ((D : ZMod 2).val : ℕ) = D % 4 := by
  rcases hD with h | h
  · have h2 : D % 2 = 0 := by omega
    rw [ZMod.val_natCast, h, h2]
  · have h2 : D % 2 = 1 := by omega
    rw [ZMod.val_natCast, h, h2]

private theorem exp_two_pi_I_div_four_mul {D : ℕ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    cexp (2 * π * I * (D : ℂ) / 4) = if (D : ZMod 2) = 0 then 1 else I := by
  set q : ℕ := D / 4
  rcases hD with h | h
  · have h0 : (D : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff D 2).mpr (by omega)
    simp only [h0, ↓reduceIte]
    have hD4 : (D : ℂ) = 4 * (q : ℂ) := by exact_mod_cast (by omega : D = 4 * q)
    rw [hD4, show 2 * (π : ℂ) * I * (4 * (q : ℂ)) / 4 =
        ((q : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  · have h1 : (D : ZMod 2) = 1 := by
      have h2 : D % 2 = 1 := by omega
      have : ((D : ZMod 2).val) = 1 := by rw [ZMod.val_natCast, h2]
      rcases zmod2_cases (D : ZMod 2) with h0 | h1
      · simp [h0] at this
      · exact h1
    simp only [h1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
    have hD4 : (D : ℂ) = 4 * (q : ℂ) + 1 := by
      exact_mod_cast (by omega : D = 4 * q + 1)
    rw [hD4, show 2 * (π : ℂ) * I * (4 * (q : ℂ) + 1) / 4 =
        ((q : ℤ) : ℂ) * (2 * π * I) + π / 2 * I by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_div_two_mul_I]

/-- **`t`-invariance of `seedPos D`** for `D ≡ 0, 1 (mod 4)` in any weight `k/2`. -/
theorem mslash_t_seedPos (k D : ℕ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    mslash k (posRep 1) t (seedPos D) = seedPos D := by
  funext τ
  rw [mslash_t_apply]
  have hT : seedPos D (ModularGroup.T • τ) =
      (posRep 1 t : Module.End ℂ (posModule 1 → ℂ)) (seedPos D τ) := by
    funext μ
    rw [posRep_one_t_apply]
    by_cases hμ : μ = (D : ZMod 2)
    · subst hμ
      simp only [seedPos, ↓reduceIte, coe_T_smul]
      rw [show 2 * (π : ℂ) * I * (D : ℂ) * ((τ : ℂ) + 1) / 4 =
            2 * π * I * (D : ℂ) / 4 + 2 * π * I * (D : ℂ) * (τ : ℂ) / 4 by ring,
        Complex.exp_add, exp_two_pi_I_div_four_mul hD]
    · simp [seedPos, hμ]
  rw [hT]
  generalize posRep 1 t = u
  exact units_inv_apply_apply u (seedPos D τ)

private theorem posRep_one_s_sq (v : ZMod 2 → ℂ) :
    (posRep 1 (s ^ 2) : Module.End ℂ (posModule 1 → ℂ)) v = (-I) • v := by
  rw [map_pow, Units.val_pow_eq_pow_val, sq, mul_apply_eq_comp]
  funext μ
  rw [posRep_one_s_apply, posRep_one_s_apply, posRep_one_s_apply, Pi.smul_apply, smul_eq_mul]
  rcases zmod2_cases μ with rfl | rfl
  · simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, one_mul, neg_one_mul]
    linear_combination (v 0 / 2) * I_sq
  · simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, one_mul, neg_one_mul]
    linear_combination (v 1 / 2) * I_sq

private theorem posRep_one_s_sq_inv (v : ZMod 2 → ℂ) :
    (↑(posRep 1 (s ^ 2))⁻¹ : Module.End ℂ (posModule 1 → ℂ)) v = I • v := by
  have h := congrArg (↑(posRep 1 (s ^ 2))⁻¹ : Module.End ℂ (posModule 1 → ℂ)) (posRep_one_s_sq v)
  rw [units_inv_apply_apply, map_smul] at h
  have hI : I * (-I) = (1 : ℂ) := by linear_combination -I_sq
  calc (↑(posRep 1 (s ^ 2))⁻¹ : Module.End ℂ (posModule 1 → ℂ)) v
      = (1 : ℂ) • (↑(posRep 1 (s ^ 2))⁻¹ : Module.End ℂ (posModule 1 → ℂ)) v := (one_smul _ _).symm
    _ = (I * (-I)) • (↑(posRep 1 (s ^ 2))⁻¹ : Module.End ℂ (posModule 1 → ℂ)) v := by rw [hI]
    _ = I • ((-I) • (↑(posRep 1 (s ^ 2))⁻¹ : Module.End ℂ (posModule 1 → ℂ)) v) := by
          rw [mul_smul]
    _ = I • v := by rw [← h]

/-- **`s²`-invariance for even `λ`**: for any function `F : ℍ → (posModule 1 → ℂ)` and even `λ`,
`mslash (2 * lam + 1) (posRep 1) (s ^ 2) F = F`. -/
theorem mslash_s_sq_eq_self {lam : ℕ} (heven : Even lam) (F : ℍ → (posModule 1 → ℂ)) :
    mslash (2 * lam + 1) (posRep 1) (s ^ 2) F = F := by
  obtain ⟨j, rfl⟩ := heven
  have hsq : mslash (2 * (j + j) + 1) (posRep 1) (s ^ 2) F =
      (slashS (2 * (j + j) + 1) (posRep 1) ^ 2) F := by
    rw [sq, mslash_mul, mslash_s, mslash_s, sq, mul_apply_eq_comp]
  rw [hsq, slashS_sq]
  funext τ
  simp only [ptw, LinearMap.coe_mk, AddHom.coe_mk]
  rw [posRep_one_s_sq_inv (F τ), smul_smul]
  have hI : (I ^ (2 * (j + j) + 1))⁻¹ * I = 1 := by
    have hp : I ^ (2 * (j + j) + 1) = I := by
      rw [pow_succ, show 2 * (j + j) = 4 * j by ring, pow_mul, I_pow_four, one_pow, one_mul]
    rw [hp, inv_mul_cancel₀ I_ne_zero]
  rw [hI, one_smul]

/-- **`s⁴`-invariance**: for every `lam : ℕ` (and every `F`), `s⁴` acts trivially under
`mslash (2 * lam + 1) (posRep 1)`. -/
theorem mslash_s_pow_four_eq_self (lam : ℕ) (F : ℍ → (posModule 1 → ℂ)) :
    mslash (2 * lam + 1) (posRep 1) (s ^ 4) F = F := by
  have h4 : s ^ 4 = s ^ 2 * s ^ 2 := by rw [← pow_add]
  have hs2 : ∀ G : ℍ → (posModule 1 → ℂ),
      mslash (2 * lam + 1) (posRep 1) (s ^ 2) G = (((-1 : ℂ) ^ lam) • G) := by
    intro G
    have hsq : mslash (2 * lam + 1) (posRep 1) (s ^ 2) G =
        (slashS (2 * lam + 1) (posRep 1) ^ 2) G := by
      rw [sq, mslash_mul, mslash_s, mslash_s, sq, mul_apply_eq_comp]
    rw [hsq, slashS_sq]
    funext τ
    simp only [ptw, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply]
    rw [posRep_one_s_sq_inv (G τ), smul_smul]
    have hI : (I ^ (2 * lam + 1))⁻¹ * I = (-1 : ℂ) ^ lam := by
      rw [pow_succ, pow_mul, I_sq, mul_inv, mul_assoc, inv_mul_cancel₀ I_ne_zero, mul_one,
        ← inv_pow, inv_neg, inv_one]
    rw [hI]
  rw [h4, mslash_mul, hs2, hs2]
  funext τ
  simp only [Pi.smul_apply, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private theorem mslash_t_zpow_seedPos (k D : ℕ) (hD : D % 4 = 0 ∨ D % 4 = 1) (m : ℤ) :
    mslash k (posRep 1) (t ^ m) (seedPos D) = seedPos D := by
  let H : Subgroup Mp2Z :=
    { carrier := {g | mslash k (posRep 1) g (seedPos D) = seedPos D}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mslash_mul, ha, hb]
      one_mem' := mslash_one k (posRep 1) (seedPos D)
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        conv_lhs => rw [← ha]
        rw [← mslash_mul, mul_inv_cancel, mslash_one] }
  exact H.zpow_mem (mslash_t_seedPos k D hD) m

private theorem toSL_s_sq : toSL (s ^ 2) = (-1 : SL(2, ℤ)) := by
  rw [map_pow, toSL_s, sq, ModularGroup.S_mul_S_eq]

/-- Any `u : Mp2Z` whose image in `SL(2, ℤ)` is upper-triangular stabilizes `seedPos D`
for even `λ` and `D ≡ 0, 1 (mod 4)`. -/
theorem mslash_seedPos_of_c_eq_zero {lam D : ℕ} (heven : Even lam) (hD : D % 4 = 0 ∨ D % 4 = 1)
    {u : Mp2Z} (hc : (toSL u : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0) :
    mslash (2 * lam + 1) (posRep 1) u (seedPos D) = seedPos D := by
  set γ : SL(2, ℤ) := toSL u
  have hdet : γ 0 0 * γ 1 1 = 1 := by
    have := det_SL2 γ
    rw [hc, mul_zero, sub_zero] at this
    exact this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · have hγ : γ = ModularGroup.T ^ (γ 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, ModularGroup.coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    have h1 : toSL (u * (t ^ (γ 0 1))⁻¹) = 1 := by
      rw [map_mul, map_inv, map_zpow, toSL_t, ← hγ, mul_inv_cancel]
    rcases toSL_eq_one_iff.mp h1 with h | h
    · have hu : u = t ^ (γ 0 1) := eq_of_mul_inv_eq_one h
      rw [hu]
      exact mslash_t_zpow_seedPos (2 * lam + 1) D hD (γ 0 1)
    · have hu : u = s ^ 4 * t ^ (γ 0 1) := by
        rw [← h, mul_assoc, inv_mul_cancel, mul_one]
      rw [hu, mslash_mul, mslash_s_pow_four_eq_self,
        mslash_t_zpow_seedPos (2 * lam + 1) D hD (γ 0 1)]
  · have hγ0 : γ = -ModularGroup.T ^ (-(γ 0 1)) := by
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, ModularGroup.coe_T_zpow]
      fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    have hγ : γ = (-1 : SL(2, ℤ)) * ModularGroup.T ^ (-(γ 0 1)) := by
      rw [neg_one_mul]
      exact hγ0
    have h1 : toSL (u * (s ^ 2 * t ^ (-(γ 0 1)))⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, toSL_s_sq, map_zpow, toSL_t, ← hγ, mul_inv_cancel]
    rcases toSL_eq_one_iff.mp h1 with h | h
    · have hu : u = s ^ 2 * t ^ (-(γ 0 1)) := eq_of_mul_inv_eq_one h
      rw [hu, mslash_mul, mslash_s_sq_eq_self heven,
        mslash_t_zpow_seedPos (2 * lam + 1) D hD (-(γ 0 1))]
    · have hu : u = s ^ 4 * (s ^ 2 * t ^ (-(γ 0 1))) := by
        rw [← h, mul_assoc, inv_mul_cancel, mul_one]
      rw [hu, mslash_mul, mslash_s_pow_four_eq_self, mslash_mul, mslash_s_sq_eq_self heven,
        mslash_t_zpow_seedPos (2 * lam + 1) D hD (-(γ 0 1))]

/-- **Coset independence**: for even `λ` and `D ≡ 0, 1 (mod 4)`, `seedPos D ∣ g` depends only on
the bottom row of `toSL g` up to sign. -/
theorem mslash_seedPos_eq_of_row {lam D : ℕ} (heven : Even lam) (hD : D % 4 = 0 ∨ D % 4 = 1)
    {g₁ g₂ : Mp2Z}
    (hrow : (toSL g₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 = (toSL g₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 ∨
      (toSL g₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 = -(toSL g₂ : Matrix (Fin 2) (Fin 2) ℤ) 1) :
    mslash (2 * lam + 1) (posRep 1) g₁ (seedPos D) =
      mslash (2 * lam + 1) (posRep 1) g₂ (seedPos D) := by
  have hc : (toSL (g₁ * g₂⁻¹) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    rw [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one]
    rcases hrow with h | h
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      rw [h0, h1]; ring
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Pi.neg_apply] at h0 h1
      rw [h0, h1]; ring
  have hg : g₁ = (g₁ * g₂⁻¹) * g₂ := by group
  rw [hg, mslash_mul, mslash_seedPos_of_c_eq_zero heven hD hc]

/-- A chosen lift of `γ ∈ SL(2, ℤ)` to `Mp₂(ℤ)`. -/
noncomputable def mpLift (γ : SL(2, ℤ)) : Mp2Z := (toSL_surjective γ).choose

theorem toSL_mpLift (γ : SL(2, ℤ)) : toSL (mpLift γ) = γ := (toSL_surjective γ).choose_spec

/-- The Poincaré summand at a coprime pair `v = (c, d)`:
`(seedPos D ∣[λ + 1/2, posRep 1] g_v)(τ)` for a lift `g_v` of `pairLift v`. -/
noncomputable def termPos (lam D : ℕ) (v : Pairs) : ℍ → (posModule 1 → ℂ) :=
  mslash (2 * lam + 1) (posRep 1) (mpLift (pairLift v)) (seedPos D)

/-- Slashing a Poincaré summand by `h : Mp2Z` permutes the coprime pairs via `pairsEquiv`. -/
theorem mslash_termPos {lam D : ℕ} (heven : Even lam) (hD : D % 4 = 0 ∨ D % 4 = 1)
    (h : Mp2Z) (v : Pairs) :
    mslash (2 * lam + 1) (posRep 1) h (termPos lam D v) =
      termPos lam D (pairsEquiv (toSL h) v) := by
  unfold termPos
  rw [← mslash_mul]
  refine mslash_seedPos_eq_of_row heven hD (Or.inl ?_)
  rw [map_mul, toSL_mpLift, toSL_mpLift]
  exact row_pairLift_mul v (toSL h)

/-! ## Section 3: Convergence, holomorphy, `Mp₂(ℤ)`-invariance, and cusp decay -/

private theorem norm_seedPos_coord (D : ℕ) (τ : ℍ) :
    ‖seedPos D τ 0‖ ^ 2 + ‖seedPos D τ 1‖ ^ 2 =
      Real.exp (-(π * (D : ℝ) * τ.im / 2)) ^ 2 := by
  have hexp : ‖cexp (2 * π * I * (D : ℂ) * (τ : ℂ) / 4)‖ =
      Real.exp (-(π * (D : ℝ) * τ.im / 2)) := by
    rw [Complex.norm_exp]
    congr 1
    have h1 : (2 * (π : ℂ) * I * (D : ℂ) * (τ : ℂ) / 4) =
        (((π * (D : ℝ) / 2 : ℝ) : ℂ) * I) * (τ : ℂ) := by push_cast; ring
    rw [h1, Complex.mul_re, Complex.mul_im]
    simp [UpperHalfPlane.coe_im]
    ring
  rcases zmod2_cases (D : ZMod 2) with h | h <;>
    simp [seedPos, h, hexp]

/-- **Sharp pointwise bound on a Poincaré summand**:
`‖termPos lam D v τ μ‖ ≤ ‖cτ + d‖^{-(λ + 1/2)} exp(-π D Im(γ_v τ) / 2)`. -/
theorem norm_termPos_le_exp (lam D : ℕ) (v : Pairs) (τ : ℍ) (μ : ZMod 2) :
    ‖termPos lam D v τ μ‖ ≤
      ‖jden (pairLift v) τ‖ ^ (-((lam : ℝ) + 1 / 2)) *
        Real.exp (-(π * (D : ℝ) * (pairLift v • τ).im / 2)) := by
  unfold termPos
  rw [mslash_apply, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mAut_eq_jden, toSL_mpLift]
  have hexp : -(((2 * lam + 1 : ℕ) : ℝ) / 2) = -((lam : ℝ) + 1 / 2) := by push_cast; ring
  rw [hexp]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have hsq : ‖(↑(posRep 1 (mpLift (pairLift v)))⁻¹ : Module.End ℂ (posModule 1 → ℂ))
      (seedPos D (pairLift v • τ)) μ‖ ^ 2 ≤
      Real.exp (-(π * (D : ℝ) * (pairLift v • τ).im / 2)) ^ 2 := by
    have hle : ‖(↑(posRep 1 (mpLift (pairLift v)))⁻¹ : Module.End ℂ (posModule 1 → ℂ))
        (seedPos D (pairLift v • τ)) μ‖ ^ 2 ≤
        ‖(↑(posRep 1 (mpLift (pairLift v)))⁻¹ : Module.End ℂ (posModule 1 → ℂ))
          (seedPos D (pairLift v • τ)) 0‖ ^ 2 +
        ‖(↑(posRep 1 (mpLift (pairLift v)))⁻¹ : Module.End ℂ (posModule 1 → ℂ))
          (seedPos D (pairLift v • τ)) 1‖ ^ 2 := by
      rcases zmod2_cases μ with rfl | rfl <;> linarith [sq_nonneg
        ‖(↑(posRep 1 (mpLift (pairLift v)))⁻¹ : Module.End ℂ (posModule 1 → ℂ))
          (seedPos D (pairLift v • τ)) 0‖, sq_nonneg
        ‖(↑(posRep 1 (mpLift (pairLift v)))⁻¹ : Module.End ℂ (posModule 1 → ℂ))
          (seedPos D (pairLift v • τ)) 1‖]
    rw [posRep_one_inv_norm_sq, norm_seedPos_coord] at hle
    exact hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp hsq

/-- **Coarse pointwise bound on a Poincaré summand**:
`‖termPos lam D v τ μ‖ ≤ ‖(v.1 : ℂ) * τ + v.2‖ ^ (-(lam : ℝ) - 1 / 2)`. -/
theorem norm_termPos_le (lam D : ℕ) (v : Pairs) (τ : ℍ) (μ : ZMod 2) :
    ‖termPos lam D v τ μ‖ ≤
      ‖((v : Fin 2 → ℤ) 0 : ℂ) * (τ : ℂ) + ((v : Fin 2 → ℤ) 1 : ℂ)‖ ^
        (-((lam : ℝ) + 1 / 2)) := by
  have he : Real.exp (-(π * (D : ℝ) * (pairLift v • τ).im / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 := (pairLift v • τ).im_pos
    have h2 := Real.pi_pos
    have h3 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    nlinarith [mul_nonneg (mul_nonneg h2.le h3) h1.le]
  rw [← jden_pairLift v τ]
  calc ‖termPos lam D v τ μ‖
      ≤ ‖jden (pairLift v) τ‖ ^ (-((lam : ℝ) + 1 / 2)) *
          Real.exp (-(π * (D : ℝ) * (pairLift v • τ).im / 2)) :=
        norm_termPos_le_exp lam D v τ μ
    _ ≤ ‖jden (pairLift v) τ‖ ^ (-((lam : ℝ) + 1 / 2)) * 1 :=
        mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (norm_nonneg _) _)
    _ = ‖jden (pairLift v) τ‖ ^ (-((lam : ℝ) + 1 / 2)) := mul_one _

/-- Extension of `termPos lam D v · μ` to `ℂ` (zero off `ℍ`). -/
noncomputable def termPosC (lam D : ℕ) (v : Pairs) (μ : ZMod 2) (τ : ℂ) : ℂ :=
  if h : 0 < τ.im then termPos lam D v ⟨τ, h⟩ μ else 0

/-- The direct `Mp₂(ℤ)` Poincaré series on `ℍ`, componentwise. -/
noncomputable def poincarePosVec (lam D : ℕ) (τ : ℍ) : posModule 1 → ℂ :=
  fun μ ↦ ∑' v : Pairs, termPos lam D v τ μ

/-- The direct `Mp₂(ℤ)` Poincaré series on `ℂ` (zero off `ℍ`). -/
noncomputable def poincarePosC (lam D : ℕ) (μ : ZMod 2) (τ : ℂ) : ℂ :=
  ∑' v : Pairs, termPosC lam D v μ τ

theorem poincarePosC_coe (lam D : ℕ) (μ : ZMod 2) (τ : ℍ) :
    poincarePosC lam D μ (τ : ℂ) = poincarePosVec lam D τ μ := by
  unfold poincarePosC poincarePosVec
  refine tsum_congr fun v ↦ ?_
  simp [termPosC, τ.im_pos]

private theorem exists_majorantPos {lam : ℕ} (hlam : 4 ≤ lam) (D : ℕ) (μ : ZMod 2)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {τ : ℂ | 0 < τ.im}) :
    ∃ u : Pairs → ℝ, Summable u ∧ ∀ v : Pairs, ∀ τ ∈ K, ‖termPosC lam D v μ τ‖ ≤ u v := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, summable_zero, fun _ _ h ↦ h.elim⟩
  obtain ⟨τ₀, hτ₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  set B := τ₀.im
  have hB : 0 < B := hKU hτ₀
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn Complex.continuous_re.continuousOn
  set r := EisensteinSeries.r ⟨⟨A, B⟩, hB⟩
  have hk2 : (2 : ℝ) < (lam : ℝ) + 1 / 2 := by
    have : (4 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
    linarith
  have hsum := (EisensteinSeries.summable_one_div_norm_rpow hk2).subtype
    (· ∈ EisensteinSeries.gammaSet 1 1 0)
  refine ⟨fun v ↦ r ^ (-((lam : ℝ) + 1 / 2)) * ‖(v : Fin 2 → ℤ)‖ ^ (-((lam : ℝ) + 1 / 2)),
    hsum.mul_left _, fun v τ hτ ↦ ?_⟩
  have hτim : 0 < τ.im := hKU hτ
  have hBτ : B ≤ τ.im := isMinOn_iff.mp hmin τ hτ
  set zH : ℍ := ⟨τ, hτim⟩
  have hz : zH ∈ UpperHalfPlane.verticalStrip A B := by
    refine ⟨?_, hBτ⟩
    have := hA τ hτ
    rwa [Real.norm_eq_abs] at this
  have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := (lam : ℝ) + 1 / 2)
    (by linarith) (v : Fin 2 → ℤ) hB hz
  simp only [termPosC, hτim, ↓reduceDIte]
  exact (norm_termPos_le lam D v zH μ).trans hb

theorem summable_termPos {lam : ℕ} (hlam : 4 ≤ lam) (D : ℕ) (τ : ℍ) (μ : ZMod 2) :
    Summable fun v : Pairs ↦ termPos lam D v τ μ := by
  obtain ⟨u, hu, hb⟩ := exists_majorantPos hlam D μ (isCompact_singleton (x := (τ : ℂ)))
    (by simpa using τ.im_pos)
  refine Summable.of_norm_bounded hu fun v ↦ ?_
  have h := hb v (τ : ℂ) rfl
  simpa [termPosC, τ.im_pos] using h

private theorem tendstoLocallyUniformlyOn_poincarePosC {lam : ℕ} (hlam : 4 ≤ lam) (D : ℕ)
    (μ : ZMod 2) :
    TendstoLocallyUniformlyOn
      (fun t : Finset Pairs ↦ fun τ : ℂ ↦ ∑ v ∈ t, termPosC lam D v μ τ)
      (poincarePosC lam D μ) atTop {τ : ℂ | 0 < τ.im} := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  obtain ⟨u, hu, hb⟩ := exists_majorantPos hlam D μ hK hKU
  exact tendstoUniformlyOn_tsum hu fun v τ hτ ↦ hb v τ hτ

private noncomputable def mAutC (k : ℕ) (g : Mp2Z) (τ : ℂ) : ℂ :=
  if h : 0 < τ.im then mAut k g ⟨τ, h⟩ else 0

private theorem differentiableOn_jmob (γ : SL(2, ℤ)) :
    DifferentiableOn ℂ (jmob γ) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ (γ 0 0 : ℂ) * w + γ 0 1) τ :=
    (differentiableAt_id.const_mul _).add_const _
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ jden γ w) τ :=
    (differentiableAt_id.const_mul _).add_const _
  exact (hnum.div hden (jden_ne_zero γ hτ)).differentiableWithinAt

private theorem differentiableOn_mAutC (k : ℕ) (g : Mp2Z) :
    DifferentiableOn ℂ (mAutC k g) {τ : ℂ | 0 < τ.im} := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  refine mp_induction (P := fun g ↦ DifferentiableOn ℂ (mAutC k g) {τ : ℂ | 0 < τ.im})
    ?_ ?_ ?_ ?_ g
  · refine (differentiableOn_const (1 : ℂ)).congr fun τ hτ ↦ ?_
    have hτ' : 0 < τ.im := hτ
    simp [mAutC, hτ', mAut_one]
  · intro τ hτ
    have hτ' : 0 < τ.im := hτ
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ (halfPow w ^ k)⁻¹) τ :=
      ((hasDerivAt_halfPow hτ').differentiableAt.pow k).inv
        (pow_ne_zero k (halfPow_ne_zero hτ'))
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hU.mem_nhds hτ'] with w hw
    have hw' : 0 < w.im := hw
    simp [mAutC, hw', mAut_s]
  · intro τ hτ
    have hτ' : 0 < τ.im := hτ
    have hτ1 : 0 < (τ + 1).im := by simpa using hτ'
    have h0 : DifferentiableAt ℂ halfPow (τ + 1) := (hasDerivAt_halfPow hτ1).differentiableAt
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ halfPow (w + 1)) τ :=
      DifferentiableAt.comp (g := halfPow) (f := fun w : ℂ ↦ w + 1) τ h0
        (differentiableAt_id.add_const 1)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ halfPow (w + 1) ^ k) τ := h1.pow k
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ (halfPow (w + 1) ^ k)⁻¹) τ :=
      h2.inv (pow_ne_zero k (halfPow_ne_zero hτ1))
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hU.mem_nhds hτ'] with w hw
    have hw' : 0 < w.im := hw
    simp [mAutC, hw', mAut_r]
  · intro a b ha hb
    have hcomp : DifferentiableOn ℂ (mAutC k a ∘ jmob (toSL b)) {τ : ℂ | 0 < τ.im} :=
      ha.comp (differentiableOn_jmob (toSL b)) fun τ hτ ↦ im_jmob_pos (toSL b) hτ
    refine (hb.mul hcomp).congr fun τ hτ ↦ ?_
    have hτ' : 0 < τ.im := hτ
    have hτ'' : 0 < (jmob (toSL b) τ).im := im_jmob_pos (toSL b) hτ'
    have heq : toSL b • (⟨τ, hτ'⟩ : ℍ) = ⟨jmob (toSL b) τ, hτ''⟩ :=
      UpperHalfPlane.ext (coe_smul_eq_jmob (toSL b) ⟨τ, hτ'⟩)
    simp only [mAutC, hτ', ↓reduceDIte, Pi.mul_apply, Function.comp_apply, hτ'']
    rw [mAut_mul, heq]

private theorem differentiableOn_termPosC (lam D : ℕ) (v : Pairs) (μ : ZMod 2) :
    DifferentiableOn ℂ (termPosC lam D v μ) {τ : ℂ | 0 < τ.im} := by
  set g : Mp2Z := mpLift (pairLift v)
  set eD : posModule 1 → ℂ := fun ν ↦ if ν = (D : ZMod 2) then 1 else 0
  set c : ℂ := (↑(posRep 1 g)⁻¹ : Module.End ℂ (posModule 1 → ℂ)) eD μ
  have hseed : ∀ z : ℍ, seedPos D z = cexp (2 * π * I * (D : ℂ) * (z : ℂ) / 4) • eD := fun z ↦ by
    funext ν
    simp only [seedPos, Pi.smul_apply, smul_eq_mul, eD]
    split_ifs <;> simp
  have hexp : DifferentiableOn ℂ
      (fun τ : ℂ ↦ cexp (2 * π * I * (D : ℂ) * jmob (pairLift v) τ / 4)) {τ : ℂ | 0 < τ.im} := by
    intro τ hτ
    have hj := (differentiableOn_jmob (pairLift v)).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ)
    exact (((hj.const_mul (2 * π * I * (D : ℂ))).div_const 4).cexp).differentiableWithinAt
  have hprod : DifferentiableOn ℂ
      (fun τ : ℂ ↦ mAutC (2 * lam + 1) g τ *
        (cexp (2 * π * I * (D : ℂ) * jmob (pairLift v) τ / 4) * c)) {τ : ℂ | 0 < τ.im} :=
    (differentiableOn_mAutC (2 * lam + 1) g).mul (hexp.mul_const c)
  refine hprod.congr fun τ hτ ↦ ?_
  have hτ' : 0 < τ.im := hτ
  simp only [termPosC, hτ', ↓reduceDIte, termPos, mslash_apply, mAutC, Pi.smul_apply, smul_eq_mul]
  rw [hseed, map_smul, Pi.smul_apply, smul_eq_mul, toSL_mpLift, coe_smul_eq_jmob]

/-- **Holomorphy of the Poincaré series** on `{τ : ℂ | 0 < τ.im}`. -/
theorem differentiableOn_poincarePosC {lam : ℕ} (hlam : 4 ≤ lam) (D : ℕ) (μ : ZMod 2) :
    DifferentiableOn ℂ (poincarePosC lam D μ) {τ : ℂ | 0 < τ.im} := by
  have hU : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  refine (tendstoLocallyUniformlyOn_poincarePosC hlam D μ).differentiableOn
    (Eventually.of_forall fun t ↦ ?_) hU
  exact DifferentiableOn.fun_sum fun v _ ↦ differentiableOn_termPosC lam D v μ

/-- **`Mp₂(ℤ)`-invariance of `poincarePosVec`** for even `λ ≥ 4` and `D ≡ 0, 1 (mod 4)`. -/
theorem mslash_poincarePosVec {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (h : Mp2Z) :
    mslash (2 * lam + 1) (posRep 1) h (poincarePosVec lam D) = poincarePosVec lam D := by
  set φ : Module.End ℂ (posModule 1 → ℂ) := ↑(posRep 1 h)⁻¹
  have hlin : ∀ (w : posModule 1 → ℂ) (μ : ZMod 2),
      φ w μ = w 0 * φ (fun ν ↦ if ν = 0 then 1 else 0) μ +
        w 1 * φ (fun ν ↦ if ν = 1 then 1 else 0) μ := by
    intro w μ
    have hw : w = w 0 • (fun ν : ZMod 2 ↦ if ν = 0 then (1 : ℂ) else 0) +
        w 1 • (fun ν : ZMod 2 ↦ if ν = 1 then (1 : ℂ) else 0) := by
      funext ν
      rcases zmod2_cases ν with rfl | rfl <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  funext τ μ
  have hs0 := summable_termPos hlam D (toSL h • τ) 0
  have hs1 := summable_termPos hlam D (toSL h • τ) 1
  have hms : mslash (2 * lam + 1) (posRep 1) h (poincarePosVec lam D) τ μ =
      ∑' v : Pairs, mslash (2 * lam + 1) (posRep 1) h (termPos lam D v) τ μ := by
    rw [mslash_apply, Pi.smul_apply, smul_eq_mul]
    change mAut (2 * lam + 1) h τ * φ (poincarePosVec lam D (toSL h • τ)) μ = _
    rw [hlin, poincarePosVec, poincarePosVec, ← tsum_mul_right, ← tsum_mul_right,
      ← (hs0.mul_right _).tsum_add (hs1.mul_right _), ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    rw [mslash_apply, Pi.smul_apply, smul_eq_mul]
    change _ = mAut (2 * lam + 1) h τ * φ (termPos lam D v (toSL h • τ)) μ
    rw [hlin (termPos lam D v (toSL h • τ)) μ]
  rw [hms]
  simp_rw [mslash_termPos heven hD h]
  rw [poincarePosVec]
  exact (pairsEquiv (toSL h)).tsum_eq fun v ↦ termPos lam D v τ μ

noncomputable def sThree : ℝ := ∑' v : Pairs, ‖(v : Fin 2 → ℤ)‖ ^ (-(3 : ℝ))

private theorem summable_sThree : Summable fun v : Pairs ↦ ‖(v : Fin 2 → ℤ)‖ ^ (-(3 : ℝ)) :=
  (EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 3)).subtype
    (· ∈ EisensteinSeries.gammaSet 1 1 0)

private theorem norm_termPos_le_decay {lam : ℕ} (hlam : 4 ≤ lam) (D : ℕ) (v : Pairs)
    {τ : ℍ} (hu : |τ.re| ≤ 1) (hv : 1 ≤ τ.im) (μ : ZMod 2) :
    ‖termPos lam D v τ μ‖ ≤
      (Real.exp (-(π * (D : ℝ) * τ.im / 2)) + τ.im⁻¹ * rOne ^ (-(3 : ℝ))) *
        ‖(v : Fin 2 → ℤ)‖ ^ (-(3 : ℝ)) := by
  have hτ : 0 < τ.im := by linarith
  set x : Fin 2 → ℤ := (v : Fin 2 → ℤ)
  have hjv := jden_pairLift v (τ : ℂ)
  by_cases hc : x 0 = 0
  · have hd : x 1 = 1 ∨ x 1 = -1 := by
      have : IsCoprime (0 : ℤ) (x 1) := by rw [← hc]; exact isCoprime_pair v
      exact Int.isUnit_iff.mp (isCoprime_zero_left.mp this)
    have hj1 : ‖jden (pairLift v) τ‖ = 1 := by
      rw [hjv]
      change ‖((x 0 : ℤ) : ℂ) * (τ : ℂ) + ((x 1 : ℤ) : ℂ)‖ = 1
      rcases hd with h | h <;> simp [hc, h]
    have hx1 : ‖x‖ = 1 := by
      rw [EisensteinSeries.norm_eq_max_natAbs, hc]
      rcases hd with h | h <;> simp [h]
    have hw : (pairLift v • τ).im = τ.im := by
      rw [im_smul_eq_div_norm_jden_sq, hj1]
      simp
    refine (norm_termPos_le_exp lam D v τ μ).trans ?_
    rw [hj1, hw, hx1, Real.one_rpow, Real.one_rpow, one_mul, mul_one]
    have hnn : 0 ≤ τ.im⁻¹ * rOne ^ (-(3 : ℝ)) := by
      have := rOne_pos
      positivity
    linarith
  · have hjn : 0 < ‖jden (pairLift v) τ‖ := norm_pos_iff.mpr (jden_ne_zero _ hτ)
    have hjge : τ.im ≤ ‖jden (pairLift v) τ‖ := by
      have him : (jden (pairLift v) τ).im = (x 0 : ℝ) * τ.im := by
        rw [hjv]; simp [x, UpperHalfPlane.coe_im]
      have hc1 : (1 : ℝ) ≤ |(x 0 : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc
      calc τ.im ≤ |(x 0 : ℝ)| * τ.im := le_mul_of_one_le_left hτ.le hc1
        _ = |(jden (pairLift v) τ).im| := by rw [him, abs_mul, abs_of_pos hτ]
        _ ≤ ‖jden (pairLift v) τ‖ := Complex.abs_im_le_norm _
    have hj1 : 1 ≤ ‖jden (pairLift v) τ‖ := hv.trans hjge
    have hlamR : (4 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
    have hpow : ‖jden (pairLift v) τ‖ ^ (-((lam : ℝ) + 1 / 2)) ≤
        ‖jden (pairLift v) τ‖ ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hj1 (by linarith)
    have hsplit : ‖jden (pairLift v) τ‖ ^ (-(4 : ℝ)) =
        ‖jden (pairLift v) τ‖⁻¹ * ‖jden (pairLift v) τ‖ ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hjn]
      norm_num
    have hz : τ ∈ UpperHalfPlane.verticalStrip 1 1 := ⟨hu, hv⟩
    have b3 := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 3) (by norm_num) x
      one_pos hz
    have hj' : ((x 0 : ℂ) * (τ : ℂ) + (x 1 : ℂ)) = jden (pairLift v) τ := by rw [hjv]
    rw [hj'] at b3
    have hinv : ‖jden (pairLift v) τ‖⁻¹ ≤ τ.im⁻¹ :=
      inv_anti₀ hτ hjge
    refine (norm_termPos_le lam D v τ μ).trans ?_
    rw [← jden_pairLift v (τ : ℂ)]
    calc ‖jden (pairLift v) τ‖ ^ (-((lam : ℝ) + 1 / 2))
        ≤ ‖jden (pairLift v) τ‖ ^ (-(4 : ℝ)) := hpow
      _ = ‖jden (pairLift v) τ‖⁻¹ * ‖jden (pairLift v) τ‖ ^ (-(3 : ℝ)) := hsplit
      _ ≤ τ.im⁻¹ * (rOne ^ (-(3 : ℝ)) * ‖x‖ ^ (-(3 : ℝ))) := by
          gcongr
          exact b3
      _ = (τ.im⁻¹ * rOne ^ (-(3 : ℝ))) * ‖x‖ ^ (-(3 : ℝ)) := by ring
      _ ≤ (Real.exp (-(π * (D : ℝ) * τ.im / 2)) + τ.im⁻¹ * rOne ^ (-(3 : ℝ))) *
            ‖x‖ ^ (-(3 : ℝ)) := by
          gcongr
          linarith [Real.exp_pos (-(π * (D : ℝ) * τ.im / 2))]

private theorem poincarePosVec_T {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (τ : ℍ) (μ : ZMod 2) :
    poincarePosVec lam D (ModularGroup.T • τ) μ =
      (if μ = 0 then 1 else I) * poincarePosVec lam D τ μ := by
  have h := rep_apply_eq_of_mslash (mslash_poincarePosVec hlam heven hD t) τ
  rw [mAut_t, one_smul, toSL_t] at h
  have hμ := congrFun h μ
  rw [posRep_one_t_apply] at hμ
  exact hμ.symm

private theorem norm_poincarePosVec_vadd {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (m : ℤ) (τ : ℍ) (μ : ZMod 2) :
    ‖poincarePosVec lam D ((m : ℝ) +ᵥ τ) μ‖ = ‖poincarePosVec lam D τ μ‖ := by
  have h1 : ∀ z : ℍ, ‖poincarePosVec lam D ((1 : ℝ) +ᵥ z) μ‖ = ‖poincarePosVec lam D z μ‖ := by
    intro z
    rw [← UpperHalfPlane.modular_T_smul, poincarePosVec_T hlam heven hD z μ, norm_mul]
    rcases zmod2_cases μ with rfl | rfl <;> simp
  have hper : Function.Periodic (fun x : ℝ ↦ ‖poincarePosVec lam D (x +ᵥ τ) μ‖) 1 := by
    intro x
    dsimp only
    rw [add_comm, ← vadd_vadd, h1]
  have := hper.int_mul m 0
  simpa using this

/-- **Cusp decay bound**: for `1 ≤ τ.im`,
`‖poincarePosVec lam D τ μ‖ ≤ (exp(-π D Im τ / 2) + (Im τ)⁻¹ r₁⁻³) S₃`. -/
theorem norm_poincarePosVec_le_decay {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) {τ : ℍ} (hv : 1 ≤ τ.im) (μ : ZMod 2) :
    ‖poincarePosVec lam D τ μ‖ ≤
      (Real.exp (-(π * (D : ℝ) * τ.im / 2)) + τ.im⁻¹ * rOne ^ (-(3 : ℝ))) * sThree := by
  set k : ℤ := round τ.re
  set τ' : ℍ := ((-k : ℤ) : ℝ) +ᵥ τ
  have hre : |τ'.re| ≤ 1 := by
    have h := abs_sub_round τ.re
    have heq : τ'.re = τ.re - k := by simp [τ', sub_eq_add_neg, add_comm]
    rw [heq]
    linarith
  have him : τ'.im = τ.im := by simp [τ']
  have hv' : 1 ≤ τ'.im := him ▸ hv
  rw [← norm_poincarePosVec_vadd hlam heven hD (-k) τ μ]
  change ‖poincarePosVec lam D τ' μ‖ ≤ _
  have hb := fun v ↦ norm_termPos_le_decay hlam D v hre hv' μ
  have hs : Summable fun v : Pairs ↦
      (Real.exp (-(π * (D : ℝ) * τ'.im / 2)) + τ'.im⁻¹ * rOne ^ (-(3 : ℝ))) *
        ‖(v : Fin 2 → ℤ)‖ ^ (-(3 : ℝ)) := summable_sThree.mul_left _
  have hn : Summable fun v : Pairs ↦ ‖termPos lam D v τ' μ‖ :=
    hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  rw [← him]
  calc ‖poincarePosVec lam D τ' μ‖
      ≤ ∑' v : Pairs, ‖termPos lam D v τ' μ‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' v : Pairs,
          (Real.exp (-(π * (D : ℝ) * τ'.im / 2)) + τ'.im⁻¹ * rOne ^ (-(3 : ℝ))) *
            ‖(v : Fin 2 → ℤ)‖ ^ (-(3 : ℝ)) := hn.tsum_le_tsum hb hs
    _ = _ := by rw [tsum_mul_left, sThree]

/-- **Vanishing at the cusp `i∞`** of `poincarePosVec lam D · μ` for `0 < D`. -/
theorem tendsto_poincarePosVec_atImInfty {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hD : D % 4 = 0 ∨ D % 4 = 1) (μ : ZMod 2) :
    Tendsto (fun τ : ℍ ↦ poincarePosVec lam D τ μ) UpperHalfPlane.atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hD' : (0 : ℝ) < π * (D : ℝ) / 2 := by
    have : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
    positivity
  have h1 : Tendsto (fun v : ℝ ↦ Real.exp (-(π * (D : ℝ) * v / 2))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hD')
    refine this.congr fun v ↦ ?_
    simp only [Function.comp_apply, id_eq]
    congr 1; ring
  have h2 : Tendsto (fun v : ℝ ↦ v⁻¹ * rOne ^ (-(3 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun v : ℝ ↦ v⁻¹) atTop (𝓝 0)).mul_const
      (rOne ^ (-(3 : ℝ)))
  have h3 : Tendsto (fun v : ℝ ↦
      (Real.exp (-(π * (D : ℝ) * v / 2)) + v⁻¹ * rOne ^ (-(3 : ℝ))) * sThree) atTop (𝓝 0) := by
    simpa using (h1.add h2).mul_const sThree
  have h3' : Tendsto (fun τ : ℍ ↦
      (Real.exp (-(π * (D : ℝ) * τ.im / 2)) + τ.im⁻¹ * rOne ^ (-(3 : ℝ))) * sThree)
      UpperHalfPlane.atImInfty (𝓝 0) :=
    h3.comp Filter.tendsto_comap
  have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun z hz ↦ hz⟩
  refine squeeze_zero' (Eventually.of_forall fun τ ↦ norm_nonneg _) ?_ h3'
  filter_upwards [hev] with τ hτ
  exact norm_poincarePosVec_le_decay hlam heven hD hτ μ

/-! ## Section 4: Fourier expansion and bundling into `poincarePos : PosPlusCuspForm lam` -/

private theorem mdifferentiable_poincarePosVec {lam : ℕ} (hlam : 4 ≤ lam) (D : ℕ) (μ : ZMod 2) :
    MDiff (fun τ : ℍ ↦ poincarePosVec lam D τ μ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (differentiableOn_poincarePosC hlam D μ).congr fun z hz ↦ ?_
  change poincarePosVec lam D (UpperHalfPlane.ofComplex z) μ = poincarePosC lam D μ z
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, ← poincarePosC_coe]

private theorem periodic_poincarePosVec_zero {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam)
    {D : ℕ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Function.Periodic ((fun τ : ℍ ↦ poincarePosVec lam D τ 0) ∘ UpperHalfPlane.ofComplex)
      ((1 : ℝ) : ℂ) := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have h := poincarePosVec_T hlam heven hD τ 0
  simp only [↓reduceIte, one_mul, UpperHalfPlane.modular_T_smul] at h
  exact h

private theorem periodic_poincarePosVec_one {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam)
    {D : ℕ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    Function.Periodic ((fun τ : ℍ ↦ poincarePosVec lam D τ 1) ∘ UpperHalfPlane.ofComplex)
      ((4 : ℝ) : ℂ) := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have h1 : ∀ z : ℍ, poincarePosVec lam D ((1 : ℝ) +ᵥ z) 1 = I * poincarePosVec lam D z 1 :=
    fun z ↦ by
      have h := poincarePosVec_T hlam heven hD z 1
      simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, UpperHalfPlane.modular_T_smul] at h
      exact h
  have h4 : ((4 : ℝ) +ᵥ τ : ℍ) = (1 : ℝ) +ᵥ (1 : ℝ) +ᵥ (1 : ℝ) +ᵥ (1 : ℝ) +ᵥ τ := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.coe_vadd]
    push_cast; ring
  rw [h4, h1, h1, h1, h1, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    show I * I * I * I = I ^ 4 by ring, I_pow_four, one_mul]

noncomputable def poincareA0 (lam D m : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ poincarePosVec lam D τ 0)).coeff m

noncomputable def poincareA1 (lam D N : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 4 (fun τ : ℍ ↦ poincarePosVec lam D τ 1)).coeff N

private theorem hasSum_poincareA0 {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hD : D % 4 = 0 ∨ D % 4 = 1) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ poincareA0 lam D m * cexp (2 * π * I * (m : ℂ) * (τ : ℂ)))
      (poincarePosVec lam D τ 0) := by
  have h := UpperHalfPlane.hasSum_qExpansion one_pos
    (periodic_poincarePosVec_zero hlam heven hD)
    (mdifferentiable_poincarePosVec hlam D 0)
    (UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty
      (tendsto_poincarePosVec_atImInfty hlam heven hDpos hD 0)) τ
  convert h using 2 with m
  rw [smul_eq_mul, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  unfold poincareA0
  congr 2
  push_cast; ring

private theorem poincareA0_zero {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hD : D % 4 = 0 ∨ D % 4 = 1) : poincareA0 lam D 0 = 0 := by
  have hper := periodic_poincarePosVec_zero hlam heven hD
  have hmd := mdifferentiable_poincarePosVec hlam D 0
  have h0 := tendsto_poincarePosVec_atImInfty hlam heven hDpos hD 0
  have hbdd := UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty h0
  unfold poincareA0
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hmd hbdd) hper]
  exact UpperHalfPlane.IsZeroAtImInfty.valueAtInfty_eq_zero h0

private theorem hasSum_poincareA1 {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hD : D % 4 = 0 ∨ D % 4 = 1) (τ : ℍ) :
    HasSum (fun N : ℕ ↦ poincareA1 lam D N * cexp (2 * π * I * (N : ℂ) * ((τ : ℂ) / 4)))
      (poincarePosVec lam D τ 1) := by
  have h := UpperHalfPlane.hasSum_qExpansion (h := 4) four_pos
    (periodic_poincarePosVec_one hlam heven hD)
    (mdifferentiable_poincarePosVec hlam D 1)
    (UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty
      (tendsto_poincarePosVec_atImInfty hlam heven hDpos hD 1)) τ
  convert h using 2 with N
  rw [smul_eq_mul, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  unfold poincareA1
  congr 2
  push_cast; ring

private theorem poincareA1_zero {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hD : D % 4 = 0 ∨ D % 4 = 1) : poincareA1 lam D 0 = 0 := by
  have hper := periodic_poincarePosVec_one hlam heven hD
  have hmd := mdifferentiable_poincarePosVec hlam D 1
  have h0 := tendsto_poincarePosVec_atImInfty hlam heven hDpos hD 1
  have hbdd := UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty h0
  unfold poincareA1
  rw [UpperHalfPlane.qExpansion_coeff_zero four_pos
    (UpperHalfPlane.analyticAt_cuspFunction_zero four_pos hper hmd hbdd) hper]
  exact UpperHalfPlane.IsZeroAtImInfty.valueAtInfty_eq_zero h0

private theorem poincareA1_eq_zero_of_mod_ne_one {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam)
    {D : ℕ} (hDpos : 0 < D) (hD : D % 4 = 0 ∨ D % 4 = 1) {N : ℕ} (hN : N % 4 ≠ 1) :
    poincareA1 lam D N = 0 := by
  set b : ℤ → ℂ := fun n ↦
    if 0 < n then poincareA1 lam D n.toNat * (cexp (2 * π * I * (n : ℂ) / 4) - I) else 0
  have hb0 : ∀ n ≤ 0, b n = 0 := fun n hn ↦ by simp [b, not_lt.mpr hn]
  have hsum_nat : ∀ y : ℝ, 0 < y →
      Summable fun n : ℕ ↦ ‖poincareA1 lam D n‖ * Real.exp (-(2 * π * (n : ℝ) * y)) := by
    intro y hy
    have h := summable_norm_iff.mpr
      (hasSum_poincareA1 hlam heven hDpos hD (pt 0 (show 0 < 4 * y by positivity))).summable
    refine h.congr fun n ↦ ?_
    rw [norm_mul, coe_pt, Complex.norm_exp]
    congr 2
    simp only [Complex.ofReal_zero, zero_add, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hqs : TauTrack.Siegel.QSummable b := by
    intro y hy
    have hZ : Summable fun n : ℤ ↦
        if 0 ≤ n then 2 * (‖poincareA1 lam D n.toNat‖ * Real.exp (-(2 * π * (n : ℝ) * y)))
        else 0 := by
      refine (Nat.cast_injective (R := ℤ)).summable_iff (f := fun n : ℤ ↦
        if 0 ≤ n then 2 * (‖poincareA1 lam D n.toNat‖ * Real.exp (-(2 * π * (n : ℝ) * y)))
        else 0) ?_ |>.mp ?_
      · intro n hn
        have hneg : n < 0 := by
          by_contra h; push Not at h; exact hn ⟨n.toNat, Int.toNat_of_nonneg h⟩
        simp [not_le.mpr hneg]
      · refine ((hsum_nat y hy).mul_left 2).congr fun n ↦ by simp
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hZ
    unfold b
    split_ifs with h1 h2
    · have hbd : ‖cexp (2 * π * I * (n : ℂ) / 4) - I‖ ≤ 2 := by
        calc ‖cexp (2 * π * I * (n : ℂ) / 4) - I‖
            ≤ ‖cexp (2 * π * I * (n : ℂ) / 4)‖ + ‖I‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [Complex.norm_exp, Complex.norm_I]
              have : (2 * (π : ℂ) * I * (n : ℂ) / 4).re = 0 := by
                simp [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im]
              rw [this, Real.exp_zero]
          _ = 2 := by norm_num
      rw [norm_mul]
      calc ‖poincareA1 lam D n.toNat‖ * ‖cexp (2 * π * I * (n : ℂ) / 4) - I‖ *
              Real.exp (-(2 * π * (n : ℝ) * y))
          ≤ ‖poincareA1 lam D n.toNat‖ * 2 * Real.exp (-(2 * π * (n : ℝ) * y)) := by gcongr
        _ = 2 * (‖poincareA1 lam D n.toNat‖ * Real.exp (-(2 * π * (n : ℝ) * y))) := by ring
    · exfalso; exact h2 (le_of_lt h1)
    · simp; positivity
    · simp
  have hvan : ∀ w : ℂ, 0 < w.im → qser b w = 0 := by
    intro w hw
    have h4w : 0 < (4 * w).im := by simp [hw]
    set τ : ℍ := ⟨4 * w, h4w⟩
    have hT : poincarePosVec lam D (ModularGroup.T • τ) 1 = I * poincarePosVec lam D τ 1 := by
      have h := poincarePosVec_T hlam heven hD τ 1
      simpa using h
    have hsT := hasSum_poincareA1 hlam heven hDpos hD (ModularGroup.T • τ)
    have hsI := (hasSum_poincareA1 hlam heven hDpos hD τ).mul_left I
    have hsub : HasSum (fun n : ℕ ↦
        poincareA1 lam D n * (cexp (2 * π * I * (n : ℂ) / 4) - I) *
          cexp (2 * π * I * ((n : ℂ) * w))) 0 := by
      have h0 : poincarePosVec lam D (ModularGroup.T • τ) 1 -
          I * poincarePosVec lam D τ 1 = 0 := sub_eq_zero.mpr hT
      rw [← h0]
      convert hsT.sub hsI using 1
      funext n
      rw [coe_T_smul]
      have hτw : ((τ : ℂ) / 4) = w := by change (4 * w) / 4 = w; ring
      have hτ1w : (((τ : ℂ) + 1) / 4) = w + 1 / 4 := by change (4 * w + 1) / 4 = w + 1 / 4; ring
      rw [hτw, hτ1w, mul_add, Complex.exp_add]
      have e1 : 2 * (π : ℂ) * I * (n : ℂ) * w = 2 * π * I * ((n : ℂ) * w) := by ring
      have e2 : 2 * (π : ℂ) * I * (n : ℂ) * (1 / 4) = 2 * π * I * (n : ℂ) / 4 := by ring
      rw [e1, e2]
      ring
    have hq := hasSum_qser hqs hb0 hw
    have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := Nat.cast_injective
    have hsupp : ∀ m ∉ Set.range (fun n : ℕ ↦ (n : ℤ)),
        b m * cexp (2 * π * I * (m * w)) = 0 := by
      intro m hm
      have hm0 : m ≤ 0 := by
        by_contra hpos; exact hm ⟨m.toNat, by simp only; omega⟩
      rw [hb0 m hm0, zero_mul]
    have hq' := (hinj.hasSum_iff hsupp).mpr hq
    refine hq'.unique ?_
    refine hsub.congr_fun fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [b, poincareA1_zero hlam heven hDpos hD]
    · simp only [Function.comp_apply, b, Int.natCast_pos, hn, ↓reduceIte, Int.toNat_natCast,
        Int.cast_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact poincareA1_zero hlam heven hDpos hD
  have hbn := qser_coeff_eq_zero_of_eq_zero hqs hb0 hvan (N : ℤ)
  simp only [b, Int.natCast_pos, hNpos, ↓reduceIte, Int.toNat_natCast, Int.cast_natCast] at hbn
  refine (mul_eq_zero.mp hbn).resolve_right ?_
  intro hEq
  have hEq' : cexp (2 * π * I * (N : ℂ) / 4) = I := sub_eq_zero.mp hEq
  set q : ℕ := N / 4
  have hdiv : (N : ℂ) = 4 * (q : ℂ) + ((N % 4 : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod N 4).symm
  rw [hdiv, show 2 * (π : ℂ) * I * (4 * (q : ℂ) + ((N % 4 : ℕ) : ℂ)) / 4 =
      ((q : ℤ) : ℂ) * (2 * π * I) + 2 * π * I * ((N % 4 : ℕ) : ℂ) / 4 by
        push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul] at hEq'
  have hmod : N % 4 = 0 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hmod with h | h | h
  · rw [h] at hEq'
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero] at hEq'
    have := congrArg Complex.re hEq'; simp at this
  · rw [h] at hEq'
    rw [show 2 * (π : ℂ) * I * ((2 : ℕ) : ℂ) / 4 = π * I by push_cast; ring,
      Complex.exp_pi_mul_I] at hEq'
    have := congrArg Complex.re hEq'; simp at this
  · rw [h] at hEq'
    rw [show 2 * (π : ℂ) * I * ((3 : ℕ) : ℂ) / 4 = π * I + π / 2 * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I] at hEq'
    have := congrArg Complex.im hEq'
    simp at this
    norm_num at this

noncomputable def poincareCoeff (lam D N : ℕ) : ℂ :=
  if N % 4 = 0 then poincareA0 lam D (N / 4)
  else if N % 4 = 1 then poincareA1 lam D N
  else 0

theorem qsummable_poincareCoeff {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hD : D % 4 = 0 ∨ D % 4 = 1) (y : ℝ) (hy : 0 < y) :
    Summable fun N : ℕ ↦ ‖poincareCoeff lam D N‖ * Real.exp (-(2 * π * (N : ℝ) * y)) := by
  have hs0_m : Summable fun m : ℕ ↦
      ‖poincareA0 lam D m‖ * Real.exp (-(2 * π * ((4 * m : ℕ) : ℝ) * y)) := by
    have h := summable_norm_iff.mpr
      (hasSum_poincareA0 hlam heven hDpos hD (pt 0 (show 0 < 4 * y by positivity))).summable
    refine h.congr fun m ↦ ?_
    rw [norm_mul, coe_pt, Complex.norm_exp]
    congr 2
    simp only [Complex.ofReal_zero, zero_add, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      Complex.re_ofNat, Complex.im_ofNat]
    push_cast; ring
  have hs0 : Summable fun N : ℕ ↦
      if N % 4 = 0 then ‖poincareA0 lam D (N / 4)‖ * Real.exp (-(2 * π * (N : ℝ) * y)) else 0 := by
    have hinj : Function.Injective (fun m : ℕ ↦ 4 * m) := fun a b hab ↦ by
      simp only at hab; omega
    refine (hinj.summable_iff (f := fun N : ℕ ↦
      if N % 4 = 0 then ‖poincareA0 lam D (N / 4)‖ * Real.exp (-(2 * π * (N : ℝ) * y)) else 0)
      ?_).mp ?_
    · intro N hN
      have hmod : N % 4 ≠ 0 := fun h ↦ hN ⟨N / 4, by simp only; omega⟩
      simp [hmod]
    · refine hs0_m.congr fun m ↦ ?_
      simp [Nat.mul_mod_right, Nat.mul_div_right _ four_pos]
  have hs1 : Summable fun N : ℕ ↦
      ‖poincareA1 lam D N‖ * Real.exp (-(2 * π * (N : ℝ) * y)) := by
    have h := summable_norm_iff.mpr
      (hasSum_poincareA1 hlam heven hDpos hD (pt 0 (show 0 < 4 * y by positivity))).summable
    refine h.congr fun N ↦ ?_
    rw [norm_mul, coe_pt, Complex.norm_exp]
    congr 2
    simp only [Complex.ofReal_zero, zero_add, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun N ↦ ?_) (hs0.add hs1)
  unfold poincareCoeff
  split_ifs with h0 h1
  · linarith [mul_nonneg (norm_nonneg (poincareA1 lam D N))
      (Real.exp_pos (-(2 * π * (N : ℝ) * y))).le]
  · linarith
  · simp; positivity

private theorem posComp_poincareCoeff {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hD : D % 4 = 0 ∨ D % 4 = 1) (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    posComp (poincareCoeff lam D) μ τ = poincarePosVec lam D ⟨τ, hτ⟩ μ := by
  have hx : 0 < (τ / 4).im := by rw [Complex.div_ofNat_im]; positivity
  have hqsc : ∀ y : ℝ, 0 < y →
      Summable fun N : ℕ ↦ ‖poincareCoeff lam D N‖ * Real.exp (-(2 * π * (N : ℝ) * y)) :=
    qsummable_poincareCoeff hlam heven hDpos hD
  have hqsZ : TauTrack.Siegel.QSummable (posRes (poincareCoeff lam D) μ) := by
    intro y hy
    have hZ : Summable fun N : ℤ ↦
        if 0 ≤ N then ‖poincareCoeff lam D N.toNat‖ * Real.exp (-(2 * π * (N : ℝ) * y))
        else 0 := by
      refine (Nat.cast_injective (R := ℤ)).summable_iff (f := fun N : ℤ ↦
        if 0 ≤ N then ‖poincareCoeff lam D N.toNat‖ * Real.exp (-(2 * π * (N : ℝ) * y))
        else 0) ?_ |>.mp ?_
      · intro N hN
        have hneg : N < 0 := by
          by_contra h; push Not at h; exact hN ⟨N.toNat, Int.toNat_of_nonneg h⟩
        simp [not_le.mpr hneg]
      · refine (hqsc y hy).congr fun N ↦ by simp
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun N ↦ ?_) hZ
    unfold posRes
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 (le_of_lt h1.1)
    · simp; positivity
    · simp
  have hnp : ∀ N ≤ 0, posRes (poincareCoeff lam D) μ N = 0 := fun N hN ↦ by
    simp [posRes, not_lt.mpr hN]
  have hq := hasSum_qser hqsZ hnp hx
  rcases zmod2_cases μ with rfl | rfl
  · have hinj : Function.Injective (fun m : ℕ ↦ (4 * m : ℤ)) := fun a b hab ↦ by
      simp only at hab; omega
    have hsupp : ∀ N ∉ Set.range (fun m : ℕ ↦ (4 * m : ℤ)),
        posRes (poincareCoeff lam D) 0 N * cexp (2 * π * I * (N * (τ / 4))) = 0 := by
      intro N hN
      suffices posRes (poincareCoeff lam D) 0 N = 0 by rw [this, zero_mul]
      by_contra hc
      unfold posRes at hc
      split_ifs at hc with hcond
      · apply hN
        refine ⟨(N / 4).toNat, ?_⟩
        simp only [ZMod.val_zero, Nat.cast_zero] at hcond
        simp only; omega
      · exact hc rfl
    have hq' := (hinj.hasSum_iff hsupp).mpr hq
    refine hq'.unique ?_
    refine (hasSum_poincareA0 hlam heven hDpos hD ⟨τ, hτ⟩).congr_fun fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [posRes, poincareA0_zero hlam heven hDpos hD]
    · simp only [Function.comp_apply, posRes, ZMod.val_zero, Nat.cast_zero]
      have hcond : 0 < (4 * (m : ℤ)) ∧ (4 * (m : ℤ)) % 4 = 0 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte]
      have htn : (4 * (m : ℤ)).toNat = 4 * m := by omega
      rw [htn]
      simp only [poincareCoeff, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ four_pos]
      congr 2; push_cast; ring
  · have hinj : Function.Injective (fun N : ℕ ↦ (N : ℤ)) := Nat.cast_injective
    have hsupp : ∀ N ∉ Set.range (fun m : ℕ ↦ (m : ℤ)),
        posRes (poincareCoeff lam D) 1 N * cexp (2 * π * I * (N * (τ / 4))) = 0 := by
      intro N hN
      have hle : N ≤ 0 := by
        by_contra hpos; exact hN ⟨N.toNat, by simp only; omega⟩
      rw [hnp N hle, zero_mul]
    have hq' := (hinj.hasSum_iff hsupp).mpr hq
    refine hq'.unique ?_
    refine (hasSum_poincareA1 hlam heven hDpos hD ⟨τ, hτ⟩).congr_fun fun N ↦ ?_
    simp only [Function.comp_apply, posRes, ZMod.val_one, Nat.cast_one]
    by_cases hcond : 0 < (N : ℤ) ∧ (N : ℤ) % 4 = 1
    · simp only [hcond, and_self, ↓reduceIte, Int.toNat_natCast]
      have hN1 : N % 4 = 1 := by omega
      simp only [poincareCoeff, hN1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      congr 2; push_cast; ring
    · simp only [hcond, ↓reduceIte, zero_mul]
      have hmod : N % 4 ≠ 1 := by
        intro h1
        apply hcond
        exact ⟨by omega, by omega⟩
      rw [poincareA1_eq_zero_of_mod_ne_one hlam heven hDpos hD hmod, zero_mul]

/-- **The direct `Mp₂(ℤ)` vector-valued Poincaré series `P_{λ, D} ∈ S⁺_{λ + 1/2}`**
for every even `λ ≥ 4` and every `D > 0` with `D ≡ 0, 1 (mod 4)`. -/
noncomputable def poincarePos (lam : ℕ) (hlam : 4 ≤ lam) (heven : Even lam) (D : ℕ)
    (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) : PosPlusCuspForm lam where
  coeff := poincareCoeff lam D
  coeff_zero := by
    simp only [poincareCoeff, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
    exact poincareA0_zero hlam heven hDpos hDmod
  coeff_plus := fun N hN ↦ by
    unfold poincareCoeff at hN
    split_ifs at hN with h0 h1
    · exact Or.inl h0
    · exact Or.inr h1
    · exact absurd rfl hN
  qsummable := qsummable_poincareCoeff hlam heven hDpos hDmod
  sLaw := fun τ hτ μ ↦ by
    have hτ' : 0 < (-1 / τ).im := by
      simpa [jmob, jden, ModularGroup.coe_S] using im_jmob_pos ModularGroup.S hτ
    rw [posComp_poincareCoeff hlam heven hDpos hDmod μ hτ',
      posComp_poincareCoeff hlam heven hDpos hDmod 0 hτ,
      posComp_poincareCoeff hlam heven hDpos hDmod 1 hτ]
    set z : ℍ := ⟨τ, hτ⟩
    have hSz : (⟨-1 / τ, hτ'⟩ : ℍ) = ModularGroup.S • z := by
      apply UpperHalfPlane.ext
      rw [TauTrack.Braiding.Metaplectic.coe_S_smul]
      change -1 / τ = -τ⁻¹
      ring
    rw [hSz]
    have h := rep_apply_eq_of_mslash (mslash_poincarePosVec hlam heven hDmod s) z
    rw [mAut_s, toSL_s] at h
    have hh : halfPow (z : ℂ) ^ (2 * lam + 1) ≠ 0 := pow_ne_zero _ (halfPow_ne_zero z.im_pos)
    have hS : poincarePosVec lam D (ModularGroup.S • z) =
        halfPow (z : ℂ) ^ (2 * lam + 1) •
          (posRep 1 s : Module.End ℂ (posModule 1 → ℂ)) (poincarePosVec lam D z) := by
      rw [h, smul_smul, mul_inv_cancel₀ hh, one_smul]
    have hμ := congrFun hS μ
    rw [Pi.smul_apply, smul_eq_mul, posRep_one_s_apply] at hμ
    rw [hμ]
    ring

/-- Evaluation of `poincarePos` on `ℍ` recovers the Poincaré series `poincarePosVec`. -/
theorem poincarePos_apply (lam : ℕ) (hlam : 4 ≤ lam) (heven : Even lam) (D : ℕ)
    (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) (μ : ZMod 2) (τ : ℍ) :
    poincarePos lam hlam heven D hDpos hDmod μ τ = ∑' v : Pairs, termPos lam D v τ μ := by
  change posComp (poincareCoeff lam D) μ (τ : ℂ) = poincarePosVec lam D τ μ
  exact posComp_poincareCoeff hlam heven hDpos hDmod μ τ.im_pos

theorem poincarePos_vec_eq (lam : ℕ) (hlam : 4 ≤ lam) (heven : Even lam) (D : ℕ)
    (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) :
    (poincarePos lam hlam heven D hDpos hDmod).vec = poincarePosVec lam D := by
  funext τ μ
  exact poincarePos_apply lam hlam heven D hDpos hDmod μ τ

/-! ## Section 5: General unfolding and Petersson reproducing identity -/

/-- The Petersson unfolding constant `κ_{λ, D} = Γ(λ − 1/2) / (π D)^{λ − 1/2}`. -/
noncomputable def kappaPos (lam D : ℕ) : ℝ :=
  Real.Gamma ((lam : ℝ) - 1 / 2) / (π * (D : ℝ)) ^ ((lam : ℝ) - 1 / 2)

theorem kappaPos_pos {lam D : ℕ} (hlam : 1 ≤ lam) (hD : 0 < D) : 0 < kappaPos lam D := by
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)

private theorem kappaPos_eq_rpow_mul {lam D : ℕ} (hD : 0 < D) :
    kappaPos lam D =
      (1 / (π * (D : ℝ))) ^ ((lam : ℝ) - 1 / 2) * Real.Gamma ((lam : ℝ) - 1 / 2) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  unfold kappaPos
  rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  ring

/-- A weight-`(λ + 1/2)` positive-discriminant plus-space pair `Y : ZMod 2 → ℍ → ℂ`
(not required to be holomorphic!) with `Mp₂(ℤ)`-invariance for `posRep 1`, continuity on `ℍ`,
and globally bounded Petersson density `(|Y 0 τ|² + |Y 1 τ|²) (Im τ)^{λ + 1/2}`.
Covers both `PosPlusCuspForm lam` and non-holomorphic Shimura–Kohnen adjoints `adjMuPos`. -/
structure PosPlusPair (lam : ℕ) where
  toFun : ZMod 2 → ℍ → ℂ
  mslash_eq : ∀ g : Mp2Z,
    mslash (2 * lam + 1) (posRep 1) g (fun τ μ ↦ toFun μ τ) = fun τ μ ↦ toFun μ τ
  continuous_comp : ∀ μ : ZMod 2, Continuous (toFun μ)
  bdd : ∃ P : ℝ, ∀ τ : ℍ,
    (‖toFun 0 τ‖ ^ 2 + ‖toFun 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2) ≤ P

/-- Any holomorphic form `H : PosPlusCuspForm lam` gives a `PosPlusPair lam`. -/
noncomputable def PosPlusPair.ofForm {lam : ℕ} (H : PosPlusCuspForm lam) : PosPlusPair lam where
  toFun μ τ := H μ τ
  mslash_eq := H.mslash_vec
  continuous_comp := H.continuous_comp
  bdd := exists_bound_petNormPos H

/-- Build a `PosPlusPair lam` from `Mp₂(ℤ)`-invariance, continuity, and `O(1)` Petersson
density at `i∞`. -/
noncomputable def PosPlusPair.ofMslashOfIsBigO {lam : ℕ} (Y : ZMod 2 → ℍ → ℂ)
    (hM : ∀ g : Mp2Z, mslash (2 * lam + 1) (posRep 1) g (fun τ μ ↦ Y μ τ) = fun τ μ ↦ Y μ τ)
    (hC : ∀ μ : ZMod 2, Continuous (Y μ))
    (hO : (fun τ : ℍ ↦ (‖Y 0 τ‖ ^ 2 + ‖Y 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2))
      =O[UpperHalfPlane.atImInfty] fun τ ↦ τ.im ^ (0 : ℝ)) : PosPlusPair lam where
  toFun := Y
  mslash_eq := hM
  continuous_comp := hC
  bdd := by
    have hcont : Continuous fun τ : ℍ ↦
        (‖Y 0 τ‖ ^ 2 + ‖Y 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2) :=
      (((hC 0).norm.pow 2).add ((hC 1).norm.pow 2)).mul
        (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ .inl τ.im_ne_zero)
    have hsmul : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
        (‖Y 0 (γ • τ)‖ ^ 2 + ‖Y 1 (γ • τ)‖ ^ 2) * (γ • τ).im ^ ((lam : ℝ) + 1 / 2) =
          (‖Y 0 τ‖ ^ 2 + ‖Y 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2) :=
      fun γ τ ↦ petNorm_smul_of_mslash (F := fun z μ ↦ Y μ z) hM γ τ
    obtain ⟨P, hP⟩ := ModularGroup.exists_bound_of_invariant_of_isBigO hcont le_rfl hO hsmul
    refine ⟨P, fun τ ↦ ?_⟩
    have h := hP τ
    have hnn : 0 ≤ (‖Y 0 τ‖ ^ 2 + ‖Y 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2) := by
      have := τ.im_pos; positivity
    rwa [Real.rpow_zero, mul_one, Real.norm_of_nonneg hnn] at h

/-- Build a `PosPlusPair lam` from `Mp₂(ℤ)`-invariance, continuity, and exponential cusp decay
`‖Y μ τ‖ ≤ C · τ.im ^ a · exp(-c · τ.im)` for `τ.im ≥ y₀` (covers both `a = 0` and `a = 1/2`). -/
noncomputable def PosPlusPair.ofMslashAndDecay {lam : ℕ} (Y : ZMod 2 → ℍ → ℂ)
    (hM : ∀ g : Mp2Z, mslash (2 * lam + 1) (posRep 1) g (fun τ μ ↦ Y μ τ) = fun τ μ ↦ Y μ τ)
    (hC : ∀ μ : ZMod 2, Continuous (Y μ))
    {C c a y₀ : ℝ} (hc : 0 < c)
    (hdecay : ∀ (μ : ZMod 2) (τ : ℍ), y₀ ≤ τ.im →
      ‖Y μ τ‖ ≤ C * τ.im ^ a * Real.exp (-(c * τ.im))) : PosPlusPair lam :=
  PosPlusPair.ofMslashOfIsBigO Y hM hC <| by
    have hC0 : 0 ≤ max C 0 := le_max_right C 0
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * a + ((lam : ℝ) + 1 / 2))
      (2 * c) (by positivity)
    have hev : ∀ᶠ v in atTop,
        v ^ (2 * a + ((lam : ℝ) + 1 / 2)) * Real.exp (-(2 * c) * v) ∈ Set.Iic 1 ∧
          max y₀ 1 ≤ v :=
      (ht.eventually (Iic_mem_nhds one_pos)).and (eventually_ge_atTop (max y₀ 1))
    refine Asymptotics.IsBigO.of_bound (2 * (max C 0) ^ 2) ?_
    filter_upwards [hev.comap UpperHalfPlane.im] with τ hτ
    obtain ⟨h1, hge⟩ := hτ
    have h1 : τ.im ^ (2 * a + ((lam : ℝ) + 1 / 2)) * Real.exp (-(2 * c) * τ.im) ≤ 1 := h1
    have hy0 : y₀ ≤ τ.im := (le_max_left y₀ 1).trans hge
    have hv := τ.im_pos
    have hnn : 0 ≤ (‖Y 0 τ‖ ^ 2 + ‖Y 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2) := by positivity
    rw [Real.rpow_zero, norm_one, mul_one, Real.norm_of_nonneg hnn]
    have hbd : ∀ μ : ZMod 2, ‖Y μ τ‖ ≤ max C 0 * τ.im ^ a * Real.exp (-(c * τ.im)) := fun μ ↦
      (hdecay μ τ hy0).trans (by gcongr; exact le_max_left C 0)
    have hsq : ∀ μ : ZMod 2,
        ‖Y μ τ‖ ^ 2 ≤ (max C 0) ^ 2 * (τ.im ^ (2 * a) * Real.exp (-(2 * c) * τ.im)) := by
      intro μ
      calc ‖Y μ τ‖ ^ 2
          ≤ (max C 0 * τ.im ^ a * Real.exp (-(c * τ.im))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hbd μ) 2
        _ = (max C 0) ^ 2 * ((τ.im ^ a) ^ 2 * Real.exp (-(c * τ.im)) ^ 2) := by ring
        _ = (max C 0) ^ 2 * (τ.im ^ (2 * a) * Real.exp (-(2 * c) * τ.im)) := by
            congr 2
            · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hv.le]; congr 1; ring
            · rw [sq, ← Real.exp_add]; congr 1; ring
    have hr : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
    calc (‖Y 0 τ‖ ^ 2 + ‖Y 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2)
        ≤ ((max C 0) ^ 2 * (τ.im ^ (2 * a) * Real.exp (-(2 * c) * τ.im)) +
            (max C 0) ^ 2 * (τ.im ^ (2 * a) * Real.exp (-(2 * c) * τ.im))) *
            τ.im ^ ((lam : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_right (add_le_add (hsq 0) (hsq 1)) hr
      _ = 2 * (max C 0) ^ 2 *
            ((τ.im ^ (2 * a) * τ.im ^ ((lam : ℝ) + 1 / 2)) * Real.exp (-(2 * c) * τ.im)) := by
          ring
      _ = 2 * (max C 0) ^ 2 *
            (τ.im ^ (2 * a + ((lam : ℝ) + 1 / 2)) * Real.exp (-(2 * c) * τ.im)) := by
          rw [← Real.rpow_add hv]
      _ ≤ 2 * (max C 0) ^ 2 := mul_le_of_le_one_right (by positivity) h1

/-- `mslash`-invariance from explicit `T`- and `S`-laws for `posRep 1`. -/
theorem mslash_eq_of_S_T {lam : ℕ} {Y : ZMod 2 → ℍ → ℂ}
    (hT : ∀ (τ : ℍ) (μ : ZMod 2),
      Y μ (ModularGroup.T • τ) = (if μ = 0 then 1 else I) * Y μ τ)
    (hS : ∀ (τ : ℍ) (μ : ZMod 2),
      Y μ (ModularGroup.S • τ) =
        halfPow (τ : ℂ) ^ (2 * lam + 1) * ((1 - I) / 2) *
          (Y 0 τ + (if μ = 0 then 1 else -1) * Y 1 τ)) (g : Mp2Z) :
    mslash (2 * lam + 1) (posRep 1) g (fun τ μ ↦ Y μ τ) = fun τ μ ↦ Y μ τ := by
  set F : ℍ → (posModule 1 → ℂ) := fun τ μ ↦ Y μ τ
  refine mslash_eq_self_of_s_t (F := F) ?_ ?_ g
  · funext τ
    rw [mslash_apply, mAut_s, toSL_s]
    have h0 : halfPow (τ : ℂ) ^ (2 * lam + 1) ≠ 0 := pow_ne_zero _ (halfPow_ne_zero τ.im_pos)
    have hSv : F (ModularGroup.S • τ) =
        halfPow (τ : ℂ) ^ (2 * lam + 1) •
          (posRep 1 s : Module.End ℂ (posModule 1 → ℂ)) (F τ) := by
      funext μ
      rw [Pi.smul_apply, smul_eq_mul, posRep_one_s_apply]
      change Y μ (ModularGroup.S • τ) = _
      rw [hS τ μ]
      ring
    rw [hSv, map_smul]
    generalize posRep 1 s = u
    rw [units_inv_apply_apply u, smul_smul, inv_mul_cancel₀ h0, one_smul]
  · funext τ
    rw [mslash_t_apply]
    have hTv : F (ModularGroup.T • τ) =
        (posRep 1 t : Module.End ℂ (posModule 1 → ℂ)) (F τ) := by
      funext μ
      rw [posRep_one_t_apply]
      exact hT τ μ
    rw [hTv]
    generalize posRep 1 t = u
    exact units_inv_apply_apply u (F τ)

private noncomputable def uFPos (lam D : ℕ) (Y : PosPlusPair lam) (τ : ℍ) : ℂ :=
  cexp (2 * π * I * (D : ℂ) * (τ : ℂ) / 4) * conj (Y.toFun (D : ZMod 2) τ) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

private theorem uFPos_vadd {lam D : ℕ} (hD : D % 4 = 0 ∨ D % 4 = 1) (Y : PosPlusPair lam)
    (m : ℤ) (τ : ℍ) : uFPos lam D Y ((m : ℝ) +ᵥ τ) = uFPos lam D Y τ := by
  have h1 : ∀ z : ℍ, uFPos lam D Y ((1 : ℝ) +ᵥ z) = uFPos lam D Y z := by
    intro z
    have hY := rep_apply_eq_of_mslash (Y.mslash_eq t) z
    rw [mAut_t, one_smul, toSL_t] at hY
    have hYμ := congrFun hY (D : ZMod 2)
    rw [posRep_one_t_apply] at hYμ
    have him : (ModularGroup.T • z).im = z.im := by
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]
    rw [← UpperHalfPlane.modular_T_smul]
    unfold uFPos
    rw [coe_T_smul, him, ← hYμ,
      show 2 * (π : ℂ) * I * (D : ℂ) * ((z : ℂ) + 1) / 4 =
          2 * π * I * (D : ℂ) / 4 + 2 * π * I * (D : ℂ) * (z : ℂ) / 4 by ring,
      Complex.exp_add, exp_two_pi_I_div_four_mul hD, map_mul]
    rcases zmod2_cases (D : ZMod 2) with h | h
    · simp [h]
    · simp only [h, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Complex.conj_I]
      linear_combination -(cexp (2 * π * I * (D : ℂ) * (z : ℂ) / 4) *
        conj (Y.toFun 1 z) * ((z.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) * I_sq
  have hper : Function.Periodic (fun x : ℝ ↦ uFPos lam D Y (x +ᵥ τ)) 1 := by
    intro x
    dsimp only
    rw [add_comm, ← vadd_vadd, h1]
  have := hper.int_mul m 0
  simpa using this

private theorem hasSum_uFPos {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) (Y : PosPlusPair lam) (τ : ℍ) :
    HasSum (fun v : Pairs ↦ uFPos lam D Y (pairLift v • τ))
      ((poincarePos lam hlam heven D hDpos hDmod 0 τ * conj (Y.toFun 0 τ) +
          poincarePos lam hlam heven D hDpos hDmod 1 τ * conj (Y.toFun 1 τ)) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  have h0 : HasSum (fun v : Pairs ↦ termPos lam D v τ 0)
      (poincarePos lam hlam heven D hDpos hDmod 0 τ) := by
    rw [poincarePos_apply]
    exact (summable_termPos hlam D τ 0).hasSum
  have h1 : HasSum (fun v : Pairs ↦ termPos lam D v τ 1)
      (poincarePos lam hlam heven D hDpos hDmod 1 τ) := by
    rw [poincarePos_apply]
    exact (summable_termPos hlam D τ 1).hasSum
  have hsum := ((h0.mul_right (conj (Y.toFun 0 τ))).add
    (h1.mul_right (conj (Y.toFun 1 τ)))).mul_right ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  refine hsum.congr_fun fun v ↦ ?_
  symm
  have hinv := petersson_inner_mslash lam (mpLift (pairLift v)) (seedPos D)
    (fun z μ ↦ Y.toFun μ z) τ
  rw [Y.mslash_eq, toSL_mpLift, sum_zmod2, sum_zmod2] at hinv
  change (termPos lam D v τ 0 * conj (Y.toFun 0 τ) +
      termPos lam D v τ 1 * conj (Y.toFun 1 τ)) * ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) = _
  simp only [termPos]
  beta_reduce at hinv ⊢
  rw [hinv]
  unfold uFPos seedPos
  rcases zmod2_cases (D : ZMod 2) with h | h <;> simp [h]

private theorem tsum_uFPos {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) (Y : PosPlusPair lam) (τ : ℍ) :
    ∑' q : PSL(2, ℤ) ⧸ GammaInf, uFPos lam D Y (((q.out : PSL(2, ℤ)))⁻¹ • τ) =
      ((poincarePos lam hlam heven D hDpos hDmod 0 τ * conj (Y.toFun 0 τ) +
          poincarePos lam hlam heven D hDpos hDmod 1 τ * conj (Y.toFun 1 τ)) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) / 2 := by
  have h := hasSum_uFPos hlam heven hDpos hDmod Y τ
  have hs : Summable fun v : Pairs ↦
      uFPos lam D Y (((cosetOfPair v).out : PSL(2, ℤ))⁻¹ • τ) := by
    simp only [out_inv_smul_cosetOfPair (uFPos_vadd hDmod Y)]
    exact h.summable
  have e := tsum_cosetOfPair_complex (fun q ↦ uFPos lam D Y ((q.out : PSL(2, ℤ))⁻¹ • τ)) hs
  simp only [out_inv_smul_cosetOfPair (uFPos_vadd hDmod Y)] at e
  rw [h.tsum_eq] at e
  rw [e]
  ring

private theorem continuous_uFPos (lam D : ℕ) (Y : PosPlusPair lam) :
    Continuous (uFPos lam D Y) := by
  have hY := Y.continuous_comp (D : ZMod 2)
  have hi := UpperHalfPlane.continuous_im
  have hc := UpperHalfPlane.continuous_coe
  unfold uFPos
  refine ((Complex.continuous_exp.comp
      (((continuous_const.mul hc).div_const 4))).mul
      (Complex.continuous_conj.comp hY)).mul
    (Complex.continuous_ofReal.comp (hi.rpow_const fun τ ↦ .inl τ.im_ne_zero))

private theorem rpow_lam_sub_seven_half_le {lam : ℕ} (hlam : 4 ≤ lam) {v : ℝ} (hv : 0 < v) :
    v ^ ((lam : ℝ) - 7 / 2) ≤ 1 + v ^ (lam - 3) := by
  have hlamR : (4 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have h0 : (0 : ℝ) ≤ (lam : ℝ) - 7 / 2 := by linarith
  have h1 : (lam : ℝ) - 7 / 2 ≤ ((lam - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  rcases le_or_gt v 1 with h | h
  · have := Real.rpow_le_one hv.le h h0
    linarith [pow_nonneg hv.le (lam - 3)]
  · have hp := Real.rpow_le_rpow_of_exponent_le h.le h1
    rw [Real.rpow_natCast] at hp
    linarith

private theorem exists_norm_uFPos_le {lam : ℕ} (hlam : 4 ≤ lam) {D : ℕ} (hDpos : 0 < D)
    (Y : PosPlusPair lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℍ,
      ‖uFPos lam D Y τ‖ ≤ K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im))) := by
  obtain ⟨P, hP⟩ := Y.bdd
  have hP0 : 0 ≤ P := by
    have hI := hP UpperHalfPlane.I
    have hnn : 0 ≤ (‖Y.toFun 0 UpperHalfPlane.I‖ ^ 2 + ‖Y.toFun 1 UpperHalfPlane.I‖ ^ 2) *
        UpperHalfPlane.I.im ^ ((lam : ℝ) + 1 / 2) := by
      have := UpperHalfPlane.I.im_pos; positivity
    exact hnn.trans hI
  set d : ℕ := lam - 3
  set B : ℝ := 1 + (d.factorial : ℝ) / (π / 2) ^ d
  have hB0 : 0 ≤ B := by positivity
  refine ⟨Real.sqrt (P * B), Real.sqrt_nonneg _, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set s := v ^ ((lam : ℝ) + 1 / 2) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hv.le _
  set Nm := ‖Y.toFun (D : ZMod 2) τ‖ with hNm
  have h2 : Nm ^ 2 * s ≤ P := by
    have hY := hP τ
    have h0 : 0 ≤ ‖Y.toFun 0 τ‖ ^ 2 * s := by positivity
    have h1 : 0 ≤ ‖Y.toFun 1 τ‖ ^ 2 * s := by positivity
    rw [hNm]
    rcases zmod2_cases (D : ZMod 2) with h | h <;> rw [h] <;> nlinarith
  set E := Real.exp (-(π * (D : ℝ) * v / 2)) with hEdef
  set e1 := Real.exp (-(π / 2 * v)) with he1def
  set e2 := Real.exp (-(π / 4 * v)) with he2def
  have hnorm : ‖uFPos lam D Y τ‖ = s * E * Nm := by
    unfold uFPos
    have hexp : ‖cexp (2 * π * I * (D : ℂ) * (τ : ℂ) / 4)‖ = E := by
      rw [Complex.norm_exp, hEdef]
      congr 1
      have : 2 * (π : ℂ) * I * (D : ℂ) * (τ : ℂ) / 4 =
          (((π * (D : ℝ) / 2 : ℝ) : ℂ) * I) * (τ : ℂ) := by push_cast; ring
      rw [this, Complex.mul_re, Complex.mul_im]
      simp [UpperHalfPlane.coe_im, hvdef]
      ring
    rw [norm_mul, norm_mul, hexp, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hs0, hs, hNm]
    ring
  have hsplit : s = v ^ 4 * v ^ ((lam : ℝ) - 7 / 2) := by
    rw [hs, show (lam : ℝ) + 1 / 2 = ((4 : ℕ) : ℝ) + ((lam : ℝ) - 7 / 2) by push_cast; ring,
      Real.rpow_add hv, Real.rpow_natCast]
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDpos
  have hE2 : E ^ 2 ≤ e1 * e2 ^ 2 := by
    have h1 : E ^ 2 = Real.exp (-(π * (D : ℝ) * v)) := by
      rw [hEdef, sq, ← Real.exp_add]; congr 1; ring
    have h2' : e1 * e2 ^ 2 = Real.exp (-(π * v)) := by
      rw [he1def, he2def, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h1, h2', Real.exp_le_exp]
    have hpv : 0 < π * v := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hD1 hpv.le]
  have hd : v ^ d * e1 ≤ (d.factorial : ℝ) / (π / 2) ^ d :=
    pow_mul_exp_neg_le d (by positivity) hv.le
  have he1le : e1 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hcore : (1 + v ^ d) * e1 ≤ B := by rw [add_mul, one_mul]; linarith
  have hr := rpow_lam_sub_seven_half_le hlam hv
  have hsE : s * E ^ 2 ≤ v ^ 4 * B * e2 ^ 2 := by
    rw [hsplit]
    have hnn1 : 0 ≤ e1 := (Real.exp_pos _).le
    have hnn2 : 0 ≤ e2 ^ 2 := sq_nonneg _
    calc v ^ 4 * v ^ ((lam : ℝ) - 7 / 2) * E ^ 2
        ≤ v ^ 4 * (1 + v ^ d) * (e1 * e2 ^ 2) := by gcongr
      _ = v ^ 4 * ((1 + v ^ d) * e1) * e2 ^ 2 := by ring
      _ ≤ v ^ 4 * B * e2 ^ 2 := by gcongr
  have hsq : ‖uFPos lam D Y τ‖ ^ 2 ≤ (Real.sqrt (P * B) * (v ^ 2 * e2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm]
    have hsE0 : 0 ≤ s * E ^ 2 := by positivity
    calc (s * E * Nm) ^ 2 = (Nm ^ 2 * s) * (s * E ^ 2) := by ring
      _ ≤ P * (v ^ 4 * B * e2 ^ 2) := by gcongr
      _ = P * B * (v ^ 2 * e2) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

private theorem lintegral_strip_uFPos_ne_top {lam : ℕ} (hlam : 4 ≤ lam) {D : ℕ} (hDpos : 0 < D)
    (Y : PosPlusPair lam) : ∫⁻ τ in strip, ‖uFPos lam D Y τ‖ₑ ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_uFPos_le hlam hDpos Y
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top (r := π / 4) hK0 (by positivity))
    (lintegral_mono fun τ ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK τ)

private theorem integrableOn_uFPos {lam : ℕ} (hlam : 4 ≤ lam) {D : ℕ} (hDpos : 0 < D)
    (Y : PosPlusPair lam) : IntegrableOn (uFPos lam D Y) strip :=
  ⟨(continuous_uFPos lam D Y).measurable.aestronglyMeasurable,
    lt_top_iff_ne_top.mpr (lintegral_strip_uFPos_ne_top hlam hDpos Y)⟩

private theorem uFPos_pt (lam D : ℕ) (Y : PosPlusPair lam) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uFPos lam D Y (pt x hy) =
      ((y ^ ((lam : ℝ) + 1 / 2) * Real.exp (-(π * (D : ℝ) * y / 2)) : ℝ) : ℂ) *
        conj (Y.toFun (D : ZMod 2) (pt x hy) *
          cexp (-(2 * π * I * ((D : ℂ) * (x : ℂ) / 4)))) := by
  unfold uFPos
  rw [im_pt, coe_pt]
  have e1 : 2 * π * I * (D : ℂ) * ((x : ℂ) + y * I) / 4 =
      2 * π * I * ((D : ℂ) * x / 4) + ((-(π * (D : ℝ) * y / 2)) : ℝ) := by
    push_cast
    linear_combination (π * (D : ℂ) * y / 2) * I_sq
  have e2 : conj (cexp (-(2 * π * I * ((D : ℂ) * x / 4)))) =
      cexp (2 * π * I * ((D : ℂ) * x / 4)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  rw [e1, Complex.exp_add, map_mul, e2, ← Complex.ofReal_exp]
  push_cast
  ring

/-- **General unfolding theorem (interval-integral Fourier hypothesis)**:
for any `Y : PosPlusPair lam` (not required to be holomorphic!) whose `(D : ZMod 2)`-component
has `D`-th Fourier integral `b * exp(-π D v / 2)`,
`∫_{𝒟ᵒ} (P₀ Ȳ₀ + P₁ Ȳ₁) v^{λ + 1/2} dμ = 2 · b̄ · κ_{λ, D}`. -/
theorem integral_fdo_poincarePos_pair {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) (Y : PosPlusPair lam) (b : ℂ)
    (hF : ∀ (v : ℝ) (hv : 0 < v),
      ∫ u in (0 : ℝ)..1, Y.toFun (D : ZMod 2) ⟨(u : ℂ) + v * I, by simpa using hv⟩ *
          cexp (-(2 * π * I * ((D : ℂ) * u / 4))) =
        b * Real.exp (-(π * (D : ℝ) * v / 2))) :
    ∫ τ in ModularGroup.fdo,
        (poincarePos lam hlam heven D hDpos hDmod 0 τ * conj (Y.toFun 0 τ) +
          poincarePos lam hlam heven D hDpos hDmod 1 τ * conj (Y.toFun 1 τ)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) =
      2 * conj b * (kappaPos lam D : ℂ) := by
  have hunf : ∫ τ in strip, uFPos lam D Y τ =
      (∫ τ in ModularGroup.fdo,
        (poincarePos lam hlam heven D hDpos hDmod 0 τ * conj (Y.toFun 0 τ) +
          poincarePos lam hlam heven D hDpos hDmod 1 τ * conj (Y.toFun 1 τ)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) / 2 := by
    rw [integral_strip_eq_fdo_tsum (continuous_uFPos lam D Y).measurable (uFPos_vadd hDmod Y)
      (lintegral_strip_uFPos_ne_top hlam hDpos Y), ← integral_div]
    exact setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦
      tsum_uFPos hlam heven hDpos hDmod Y z
  have hstrip : ∫ τ in strip, uFPos lam D Y τ = conj b * (kappaPos lam D : ℂ) := by
    rw [integral_strip_iterated _ (integrableOn_uFPos hlam hDpos Y)]
    have hin : ∀ y ∈ Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
        TauTrack.Haberland.planeIntegrand (uFPos lam D Y) (x, y) =
        ((y ^ (((lam : ℝ) - 1 / 2) - 1) * Real.exp (-(π * (D : ℝ) * y)) : ℝ) : ℂ) * conj b := by
      intro y hy
      have hy' : (0 : ℝ) < y := hy
      have hIco : ∫ x in Ico (0 : ℝ) 1, uFPos lam D Y (pt x hy') =
          ((y ^ ((lam : ℝ) + 1 / 2) * Real.exp (-(π * (D : ℝ) * y)) : ℝ) : ℂ) * conj b := by
        have hFy : ∫ x in (0 : ℝ)..1, Y.toFun (D : ZMod 2) (pt x hy') *
            cexp (-(2 * π * I * ((D : ℂ) * (x : ℂ) / 4))) =
            b * Real.exp (-(π * (D : ℝ) * y / 2)) := hF y hy'
        rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ uFPos_pt lam D Y x hy'),
          integral_const_mul, integral_conj, integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one, hFy, map_mul, Complex.conj_ofReal]
        have e : Real.exp (-(π * (D : ℝ) * y)) =
            Real.exp (-(π * (D : ℝ) * y / 2)) * Real.exp (-(π * (D : ℝ) * y / 2)) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ planeIntegrand_pt _ x hy'),
        integral_const_mul, hIco, ← mul_assoc]
      congr 1
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      have hs : y ^ ((lam : ℝ) + 1 / 2) = y ^ 2 * y ^ (((lam : ℝ) - 1 / 2) - 1) := by
        rw [show (lam : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) + (((lam : ℝ) - 1 / 2) - 1) by push_cast; ring,
          Real.rpow_add hy', Real.rpow_natCast]
      rw [hs]
      field_simp
    have hlamR : (4 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
    have hpos : 0 < π * (D : ℝ) := by positivity
    rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_mul_const, integral_complex_ofReal,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hpos, ← kappaPos_eq_rpow_mul hDpos]
    ring
  rw [hstrip, eq_div_iff two_ne_zero] at hunf
  rw [← hunf]
  ring

/-- Variant of `integral_fdo_poincarePos_pair` taking the Fourier integral over `Set.Ioo 0 1`. -/
theorem integral_fdo_poincarePos_pair_Ioo {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) (Y : PosPlusPair lam) (b : ℂ)
    (hF : ∀ (v : ℝ) (hv : 0 < v),
      ∫ u in Set.Ioo (0 : ℝ) 1, Y.toFun (D : ZMod 2) ⟨(u : ℂ) + v * I, by simpa using hv⟩ *
          cexp (-(2 * π * I * ((D : ℂ) * u / 4))) =
        b * Real.exp (-(π * (D : ℝ) * v / 2))) :
    ∫ τ in ModularGroup.fdo,
        (poincarePos lam hlam heven D hDpos hDmod 0 τ * conj (Y.toFun 0 τ) +
          poincarePos lam hlam heven D hDpos hDmod 1 τ * conj (Y.toFun 1 τ)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) =
      2 * conj b * (kappaPos lam D : ℂ) := by
  refine integral_fdo_poincarePos_pair hlam heven hDpos hDmod Y b fun v hv ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact hF v hv

/-- Unbundled general unfolding theorem directly from `mslash`-invariance, continuity,
exponential cusp decay, and Fourier integral. -/
theorem plusInnerPos_poincarePos_pair {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) (Y : ZMod 2 → ℍ → ℂ)
    (hM : ∀ g : Mp2Z, mslash (2 * lam + 1) (posRep 1) g (fun τ μ ↦ Y μ τ) = fun τ μ ↦ Y μ τ)
    (hC : ∀ μ : ZMod 2, Continuous (Y μ))
    {C c a y₀ : ℝ} (hc : 0 < c)
    (hdecay : ∀ (μ : ZMod 2) (τ : ℍ), y₀ ≤ τ.im →
      ‖Y μ τ‖ ≤ C * τ.im ^ a * Real.exp (-(c * τ.im)))
    (b : ℂ)
    (hF : ∀ (v : ℝ) (hv : 0 < v),
      ∫ u in (0 : ℝ)..1, Y (D : ZMod 2) ⟨(u : ℂ) + v * I, by simpa using hv⟩ *
          cexp (-(2 * π * I * ((D : ℂ) * u / 4))) =
        b * Real.exp (-(π * (D : ℝ) * v / 2))) :
    ∫ τ in ModularGroup.fdo,
        (poincarePos lam hlam heven D hDpos hDmod 0 τ * conj (Y 0 τ) +
          poincarePos lam hlam heven D hDpos hDmod 1 τ * conj (Y 1 τ)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) =
      2 * conj b * (kappaPos lam D : ℂ) :=
  integral_fdo_poincarePos_pair hlam heven hDpos hDmod
    (PosPlusPair.ofMslashAndDecay Y hM hC hc hdecay) b fun v hv ↦ hF v hv

/-- **Reproducing property on `PosPlusCuspForm lam`**:
`plusInnerPos (poincarePos lam ... D ...) H = 2 * conj (H.coeff D) * kappaPos lam D`. -/
theorem plusInnerPos_poincarePos {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam) {D : ℕ}
    (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) (H : PosPlusCuspForm lam) :
    plusInnerPos (poincarePos lam hlam heven D hDpos hDmod) H =
      2 * conj (H.coeff D) * (kappaPos lam D : ℂ) := by
  refine integral_fdo_poincarePos_pair hlam heven hDpos hDmod (PosPlusPair.ofForm H) (H.coeff D)
    fun v hv ↦ ?_
  have hmod : D % 4 = (D : ZMod 2).val := (zmod2_cast_of_mod_four hDmod).symm
  exact H.integral_comp_fourier (D : ZMod 2) hDpos hmod hv

/-! ## Section 6: One-dimensional specialization for `λ = 6, 8, 10` -/

private theorem poincarePos_eq_smul_of_dim_one {lam : ℕ} (hlam : 4 ≤ lam) (heven : Even lam)
    {D : ℕ} (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) (h₀ : PosPlusCuspForm lam)
    (hpet : 0 < plusPetPos h₀) (hdim : ∀ F : PosPlusCuspForm lam, F = F.coeff 1 • h₀) :
    poincarePos lam hlam heven D hDpos hDmod =
      (2 * conj (h₀.coeff D) * (kappaPos lam D : ℂ) / (plusPetPos h₀ : ℂ)) • h₀ := by
  set P := poincarePos lam hlam heven D hDpos hDmod
  have hP := hdim P
  have hI := plusInnerPos_poincarePos hlam heven hDpos hDmod h₀
  have hI' : plusInnerPos P h₀ = P.coeff 1 * (plusPetPos h₀ : ℂ) := by
    conv_lhs => rw [hP]
    rw [plusInnerPos_smul_left, plusInnerPos_self]
  have hP0 : (plusPetPos h₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpet.ne'
  have hc : P.coeff 1 = 2 * conj (h₀.coeff D) * (kappaPos lam D : ℂ) / (plusPetPos h₀ : ℂ) := by
    rw [eq_div_iff hP0, ← hI', hI]
  rw [← hc]
  exact hP

/-- **1D proportionality at `λ = 6` (`S⁺_{13/2} = ℂ · hSix`)**:
`P_{6, D} = (2 · hSix.coeff D · κ_{6, D} / ⟨hSix, hSix⟩) • hSix`. -/
theorem poincarePos_eq_smul_hSix {D : ℕ} (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) :
    poincarePos 6 (by norm_num) ⟨3, rfl⟩ D hDpos hDmod =
      (2 * hSix.coeff D * (kappaPos 6 D : ℂ) / (plusPetPos hSix : ℂ)) • hSix := by
  have h := poincarePos_eq_smul_of_dim_one (by norm_num) ⟨3, rfl⟩ hDpos hDmod hSix
    plusPetPos_hSix_pos eq_smul_hSix
  have hreal : conj (hSix.coeff D) = hSix.coeff D :=
    Complex.conj_eq_iff_im.mpr (im_coeff_hSix D)
  rwa [hreal] at h

/-- **1D proportionality at `λ = 8` (`S⁺_{17/2} = ℂ · hEight`)**:
`P_{8, D} = (2 · hEight.coeff D · κ_{8, D} / ⟨hEight, hEight⟩) • hEight`. -/
theorem poincarePos_eq_smul_hEight {D : ℕ} (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) :
    poincarePos 8 (by norm_num) ⟨4, rfl⟩ D hDpos hDmod =
      (2 * hEight.coeff D * (kappaPos 8 D : ℂ) / (plusPetPos hEight : ℂ)) • hEight := by
  have h := poincarePos_eq_smul_of_dim_one (by norm_num) ⟨4, rfl⟩ hDpos hDmod hEight
    plusPetPos_hEight_pos eq_smul_hEight
  have hreal : conj (hEight.coeff D) = hEight.coeff D :=
    Complex.conj_eq_iff_im.mpr (im_coeff_hEight D)
  rwa [hreal] at h

/-- **1D proportionality at `λ = 10` (`S⁺_{21/2} = ℂ · hTenPos`)**:
`P_{10, D} = (2 · hTenPos.coeff D · κ_{10, D} / ⟨hTenPos, hTenPos⟩) • hTenPos`. -/
theorem poincarePos_eq_smul_hTenPos {D : ℕ} (hDpos : 0 < D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) :
    poincarePos 10 (by norm_num) ⟨5, rfl⟩ D hDpos hDmod =
      (2 * hTenPos.coeff D * (kappaPos 10 D : ℂ) / (plusPetPos hTenPos : ℂ)) • hTenPos := by
  have h := poincarePos_eq_smul_of_dim_one (by norm_num) ⟨5, rfl⟩ hDpos hDmod hTenPos
    plusPetPos_hTenPos_pos eq_smul_hTenPos
  have hreal : conj (hTenPos.coeff D) = hTenPos.coeff D :=
    Complex.conj_eq_iff_im.mpr (im_coeff_hTenPos D)
  rwa [hreal] at h

end TauTrack.ShimuraKohnen.PoincarePos
