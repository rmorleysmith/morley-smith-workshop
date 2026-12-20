module

public import TauTrack.Braiding.RankOneCondense
public import TauTrack.Braiding.SemionMonodromy
public import TauTrack.ShimuraKohnen.PeterssonNorms
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Computability.TuringMachine.Config
import all Mathlib.Topology.Algebra.InfiniteSum.Defs
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauTrack.Braiding.HeatTenTwelve
import all TauTrack.Braiding.LatticeTheta
import all TauTrack.Braiding.Metaplectic
import all TauTrack.Braiding.RankOneCondense
import all TauTrack.Braiding.RankOnePlus
import all TauTrack.Braiding.SerreHeat
import all TauTrack.S54.Gauss32
import all TauTrack.S56.RamanujanSigma
import all TauTrack.ShimuraKohnen.PeterssonNorms
import all TauTrack.ShimuraKohnen.PlusCuspBound
import all TauTrack.ShimuraKohnen.TwistCentral
import all TauTrack.Siegel.LevelOneSeries
import all TauTrack.Siegel.PhiFourteen
import all TauTrack.Siegel.PhiTenForm
import all TauTrack.Siegel.PhiTwelveForm
import all TauTrack.Siegel.PlusSpaceComponents
import all TauTrack.Siegel.PlusSpaceLevelImage
import all TauTrack.Siegel.PlusSpaceLevelRank
import TauCeti.Analysis.Contour.PolarPart.Decomposition

/-!
# Even-`λ` Kohnen plus spaces `S⁺_{λ + 1/2}` (`posRep 1`) and the 1D spaces `λ = 6, 8, 10`

This file develops the positive-discriminant Kohnen plus space `S⁺_{λ + 1/2}` of holomorphic
vector-valued cusp forms for the Weil representation `posRep 1` of `⟨2⟩` (coefficients supported
on `N ≡ 0, 1 (mod 4)` with `c(0) = 0`), establishes its Petersson inner product and Hecke
coefficient bound, constructs the explicit integral generators for `λ = 6, 8, 10`, and proves
that each of those three spaces is one-dimensional via pairing with `φ_{10,1}` and `φ_{12,1}`.

* **The space `PosPlusCuspForm lam`.** Fourier coefficients `coeff : ℕ → ℂ` supported on
  `N ≡ 0, 1 (mod 4)` with `coeff 0 = 0`, absolute `q`-summability, and the `S`-law matching
  `mslash (2 * lam + 1) (posRep 1)` (`PosPlusCuspForm.mslash_vec`). Forms a `ℂ`-vector space
  with extensionality on `coeff`, Fourier expansions (`hasSum_hMu0`, `hasSum_hMu1`), cusp decay
  (`exists_norm_comp_le_exp`), Petersson norm and sesquilinear inner product (`plusPetPos`,
  `plusInnerPos`, `plusPetPos_pos_of_ne_zero`), and Hecke's polynomial coefficient bound
  (`exists_norm_coeff_le`, `exists_poly_bound_coeff`).
* **Level-one cusp spaces `S₁₂, S₁₆, S₁₈, S₂₀, S₂₂`.** Explicit normalized generators
  `deltaForm : CuspForm 𝒮ℒ 12`, `deltaE4Form : CuspForm 𝒮ℒ 16`,
  `deltaE4SqForm : CuspForm 𝒮ℒ 20`, with `finrank = 1`, `a₁ = 1`, reality of all Fourier
  coefficients, and `petOne > 0`.
* **Explicit generators for `λ = 6, 8, 10`.** Built from the weight-`1/2` theta vector
  `θ = thetaVec 1 0` and its weight-`5/2` Serre derivative `θ' = 24 · ϑ_{1/2} θ`:
  - `hSix : PosPlusCuspForm 6` (`(1/12) (E₆ θ + E₄ θ')`, matching `Δ ∈ S₁₂`),
  - `hEight : PosPlusCuspForm 8` (`(1/12) (E₄² θ + E₆ θ')`, matching `ΔE₄ ∈ S₁₆`),
  - `hTenPos : PosPlusCuspForm 10` (`E₄ · hSix`, matching `ΔE₄² ∈ S₂₀`),
  each with `coeff 1 = 1`, `plusPetPos > 0`, and integer (hence real) Fourier coefficients
  (`exists_int_coeff_*`, `im_coeff_*`).
* **Dimension-one theorems (`eq_smul_hSix`, `eq_smul_hEight`, `eq_smul_hTenPos`).** Pairing any
  `F : PosPlusCuspForm lam` with the `dualRep 1` theta components `compTen` (weight `19/2`) and
  `compTwelve` (weight `23/2`) via `RankOneCondense.mslash_pair` yields level-one cusp forms of
  weights `lam + 10` and `lam + 12` with `q¹`-coefficient `F.coeff 1`. For `lam ∈ {6, 8, 10}`,
  both weights lie in `{16, 18, 20, 22}` (all 1D), and the determinant
  `h¹⁰₁ h¹²₀ − h¹⁰₀ h¹²₁ = 12 η⁴²` (`SemionMonodromy.nW_eq`) is nonvanishing on `ℍ`, forcing
  `F = F.coeff 1 • h_lam`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory ModularForm EisensteinSeries ArithmeticFunction
open UpperHalfPlane hiding I σ
open scoped Real ComplexConjugate MatrixGroups ModularForm ArithmeticFunction.sigma

namespace TauTrack.ShimuraKohnen.PosPlusSpace

open TauTrack.Braiding.WeilOwn
open TauTrack.Braiding.Metaplectic TauTrack.Braiding.HalfIntegralBridge
open TauTrack.Braiding.RankOnePlus TauTrack.Braiding.RankOneCondense
open TauTrack.Braiding.SerreHeat TauTrack.Braiding.HeatIndex
open TauTrack.Braiding.HeatTenTwelve TauTrack.Braiding.HeatFourteen
open TauTrack.Braiding.HeatSixteen TauTrack.Braiding.SemionMonodromy
open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauTrack.ShimuraKohnen
open TauCeti FiniteQuadraticModule

/-! ## Section 1: Explicit formulas for `posRep 1` and `HasDerivAt halfPow` -/

private theorem zmod2_cases (μ : ZMod 2) : μ = 0 ∨ μ = 1 := by
  match μ with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private theorem phase4N_one_zero : phase4N 1 0 = 1 := by
  simp [phase4N]

private theorem phase4N_one_one : phase4N 1 1 = I := by
  unfold phase4N
  rw [show 2 * (π : ℂ) * I * ((1 : ℤ) : ℂ) / (4 * ((1 : ℕ) : ℂ)) = π / 2 * I by
    push_cast; ring, Complex.exp_pi_div_two_mul_I]

/-- Explicit action of `posRep 1 t` on `ZMod 2 → ℂ`: `diag(1, i)`. -/
theorem posRep_one_t_apply (v : ZMod 2 → ℂ) (μ : ZMod 2) :
    (posRep 1 t : Module.End ℂ (posModule 1 → ℂ)) v μ =
      (if μ = 0 then 1 else I) * v μ := by
  rw [posRep_t_apply (N := 1)]
  rcases zmod2_cases μ with rfl | rfl
  · simp [phase4N_one_zero]
  · have hv : ((1 : ZMod 2).val : ℤ) = 1 := rfl
    simp [hv, phase4N_one_one]

private theorem exp_neg_two_pi_I_div_eight_mul_inv_sqrt_two :
    (cexp (2 * π * I / 8))⁻¹ * (√(2 * (1 : ℕ) : ℝ) : ℂ)⁻¹ = (1 - I) / 2 := by
  have h1 : cexp (2 * π * I / 8) = ((√2 : ℂ) / 2) * (1 + I) := by
    rw [show 2 * (π : ℂ) * I / 8 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  have h2 : (√(2 * (1 : ℕ) : ℝ) : ℂ) = (√2 : ℂ) := by simp
  have hs0 : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hsq : (√2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have h1I : (1 + I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [h1, h2]
  field_simp [hs0, h1I]
  ring_nf
  rw [hsq, Complex.I_sq]
  ring

/-- Explicit action of `posRep 1 s` on `ZMod 2 → ℂ`:
`((1 - i)/2) · (v 0 + (-1)^μ v 1)`. -/
theorem posRep_one_s_apply (v : ZMod 2 → ℂ) (μ : ZMod 2) :
    (posRep 1 s : Module.End ℂ (posModule 1 → ℂ)) v μ =
      ((1 - I) / 2) * (v 0 + (if μ = 0 then 1 else -1) * v 1) := by
  rw [weilRep_s, weilSMp, LinearMap.smul_apply, Pi.smul_apply, phase_posModule, smul_eq_mul,
    weilS_def, LinearMap.smul_apply, Pi.smul_apply, weilFourier_apply_eq_sum, smul_eq_mul,
    card_posModule, ← mul_assoc]
  have hfac : (cexp (2 * π * I / 8))⁻¹ * ((√((2 * 1 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ =
      (1 - I) / 2 := by
    simpa using exp_neg_two_pi_I_div_eight_mul_inv_sqrt_two
  rw [hfac]
  congr 1
  have hsum :
      ∑ ν : ZMod 2, expCircle (-(posModule 1).toFiniteBilinearModule.pairing μ ν) * v ν =
      expCircle (-(posModule 1).toFiniteBilinearModule.pairing μ 0) * v 0 +
      expCircle (-(posModule 1).toFiniteBilinearModule.pairing μ 1) * v 1 := by
    change ∑ ν : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    rfl
  change ∑ ν : ZMod 2, expCircle (-(posModule 1).toFiniteBilinearModule.pairing μ ν) * v ν = _
  rw [hsum]
  have hp : ∀ a b : ZMod 2,
      expCircle (-(posModule 1).toFiniteBilinearModule.pairing a b) =
        cexp (-(2 * π * I * (((a.val * b.val : ℕ) : ℂ) / 2))) := by
    intro a b
    rw [FiniteBilinearModule.zmodStandard_pairing_val, ← AddCircle.coe_neg, expCircle_coe]
    congr 1
    push_cast
    ring
  rw [hp μ 0, hp μ 1]
  rcases zmod2_cases μ with rfl | rfl
  · simp
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, ZMod.val_zero, ZMod.val_one,
      mul_zero, Nat.cast_zero, zero_div, mul_one, Nat.cast_one, neg_zero, Complex.exp_zero,
      one_mul]
    rw [show -(2 * (π : ℂ) * I * (1 / 2)) = -(π * I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    ring

/-- The principal square root `halfPow τ = τ^{1/2}` has derivative
`(1/2)/τ · halfPow τ` on `ℍ`. -/
theorem hasDerivAt_halfPow {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt halfPow ((1 / 2 : ℂ) / τ * halfPow τ) τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hslit : τ ∈ Complex.slitPlane := Or.inr hτ.ne'
  have h := (hasDerivAt_id τ).cpow_const (c := (1 / 2 : ℂ)) hslit
  convert h using 1
  · funext x; rfl
  · simp only [id_eq, mul_one]
    rw [Complex.cpow_sub _ _ hτ0, Complex.cpow_one]
    unfold halfPow
    ring

private theorem halfPow_pow_two_mul_add_one (lam : ℕ) (τ : ℂ) :
    halfPow τ ^ (2 * lam + 1) = τ ^ lam * halfPow τ := by
  rw [pow_succ, pow_mul, halfPow_sq]

/-! ## Section 2: The structure `PosPlusCuspForm lam` and its analytic properties -/

/-- Lift a `ℕ`-indexed coefficient sequence to `ℤ` (zero on `N ≤ 0`). -/
def posCoeffZ (c : ℕ → ℂ) (N : ℤ) : ℂ :=
  if 0 < N then c N.toNat else 0

/-- Cut a `ℕ`-indexed sequence to `N > 0` and `N ≡ μ (mod 4)` (`μ ∈ ZMod 2`). -/
def posRes (c : ℕ → ℂ) (μ : ZMod 2) (N : ℤ) : ℂ :=
  if 0 < N ∧ N % 4 = (μ.val : ℤ) then c N.toNat else 0

/-- The `μ`-th component `q`-series `Σ_{N > 0, N ≡ μ (4)} c(N) e(Nτ/4)`. -/
noncomputable def posComp (c : ℕ → ℂ) (μ : ZMod 2) (τ : ℂ) : ℂ :=
  qser (posRes c μ) (τ / 4)

private theorem posRes_nonpos (c : ℕ → ℂ) (μ : ZMod 2) : ∀ N ≤ 0, posRes c μ N = 0 :=
  fun N hN ↦ by simp [posRes, not_lt.mpr hN]

private theorem posRes_ne_zero {c : ℕ → ℂ} {μ : ZMod 2} {N : ℤ} (h : posRes c μ N ≠ 0) :
    0 < N ∧ N % 4 = (μ.val : ℤ) := by
  unfold posRes at h
  split_ifs at h with hN
  · exact hN
  · exact absurd rfl h

private theorem qsummable_posRes {c : ℕ → ℂ}
    (hc : ∀ y : ℝ, 0 < y → Summable fun N : ℕ ↦ ‖c N‖ * Real.exp (-(2 * π * N * y)))
    (μ : ZMod 2) : QSummable (posRes c μ) := by
  intro y hy
  have hZ : Summable fun N : ℤ ↦
      if 0 ≤ N then ‖c N.toNat‖ * Real.exp (-(2 * π * (N : ℝ) * y)) else 0 := by
    refine (Nat.cast_injective (R := ℤ)).summable_iff (f := fun N : ℤ ↦
      if 0 ≤ N then ‖c N.toNat‖ * Real.exp (-(2 * π * (N : ℝ) * y)) else 0) ?_ |>.mp ?_
    · intro N hN
      have hneg : N < 0 := by
        by_contra h
        push Not at h
        exact hN ⟨N.toNat, Int.toNat_of_nonneg h⟩
      simp [not_le.mpr hneg]
    · refine (hc y hy).congr fun N ↦ ?_
      simp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun N ↦ ?_) hZ
  unfold posRes
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (le_of_lt h1.1)
  · simp; positivity
  · simp

private theorem posRes_zero_apply (μ : ZMod 2) : posRes 0 μ = 0 := by
  funext N; unfold posRes; split_ifs <;> rfl

private theorem posRes_add (c₁ c₂ : ℕ → ℂ) (μ : ZMod 2) (N : ℤ) :
    posRes (c₁ + c₂) μ N = posRes c₁ μ N + posRes c₂ μ N := by
  unfold posRes; split_ifs <;> simp

private theorem posRes_neg (c : ℕ → ℂ) (μ : ZMod 2) (N : ℤ) :
    posRes (-c) μ N = -posRes c μ N := by
  unfold posRes; split_ifs <;> simp

private theorem posRes_smul (a : ℂ) (c : ℕ → ℂ) (μ : ZMod 2) (N : ℤ) :
    posRes (a • c) μ N = a * posRes c μ N := by
  unfold posRes; split_ifs <;> simp

private theorem posComp_zero (μ : ZMod 2) (τ : ℂ) : posComp 0 μ τ = 0 := by
  simp [posComp, posRes_zero_apply, qser]

private theorem posComp_add {c₁ c₂ : ℕ → ℂ}
    (h₁ : ∀ y : ℝ, 0 < y → Summable fun N : ℕ ↦ ‖c₁ N‖ * Real.exp (-(2 * π * N * y)))
    (h₂ : ∀ y : ℝ, 0 < y → Summable fun N : ℕ ↦ ‖c₂ N‖ * Real.exp (-(2 * π * N * y)))
    (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    posComp (c₁ + c₂) μ τ = posComp c₁ μ τ + posComp c₂ μ τ := by
  have hx : 0 < (τ / 4).im := by rw [Complex.div_ofNat_im]; positivity
  have hs1 := summable_qser (qsummable_posRes h₁ μ) (posRes_nonpos c₁ μ) hx
  have hs2 := summable_qser (qsummable_posRes h₂ μ) (posRes_nonpos c₂ μ) hx
  unfold posComp qser
  rw [← hs1.tsum_add hs2]
  exact tsum_congr fun N ↦ by rw [posRes_add, add_mul]

private theorem posComp_neg (c : ℕ → ℂ) (μ : ZMod 2) (τ : ℂ) :
    posComp (-c) μ τ = -posComp c μ τ := by
  unfold posComp qser
  rw [← tsum_neg]
  exact tsum_congr fun N ↦ by rw [posRes_neg, neg_mul]

private theorem posComp_smul (a : ℂ) (c : ℕ → ℂ) (μ : ZMod 2) (τ : ℂ) :
    posComp (a • c) μ τ = a * posComp c μ τ := by
  unfold posComp qser
  rw [← tsum_mul_left]
  exact tsum_congr fun N ↦ by rw [posRes_smul, mul_assoc]

/-- **The positive-discriminant Kohnen plus space `S⁺_{λ + 1/2}`** (`posRep 1`):
a holomorphic vector-valued cusp form `F = (F₀, F₁)` of weight `λ + 1/2` for `posRep 1`,
represented by its Fourier coefficients `c(N)` supported on `N ≡ 0, 1 (mod 4)` with `c(0) = 0`. -/
structure PosPlusCuspForm (lam : ℕ) where
  /-- Fourier coefficients `c(N)` (`N : ℕ`), with `c(0) = 0` and `c(N) = 0` off `N ≡ 0, 1 (4)`. -/
  coeff : ℕ → ℂ
  coeff_zero : coeff 0 = 0
  coeff_plus : ∀ N : ℕ, coeff N ≠ 0 → N % 4 = 0 ∨ N % 4 = 1
  qsummable : ∀ y : ℝ, 0 < y → Summable fun N : ℕ ↦ ‖coeff N‖ * Real.exp (-(2 * π * N * y))
  sLaw : ∀ τ : ℂ, 0 < τ.im → ∀ μ : ZMod 2,
    posComp coeff μ (-1 / τ) =
      halfPow τ ^ (2 * lam + 1) * ((1 - I) / 2) *
        (posComp coeff 0 τ + (if μ = 0 then 1 else -1) * posComp coeff 1 τ)

namespace PosPlusCuspForm

variable {lam : ℕ}

@[ext]
theorem ext {F G : PosPlusCuspForm lam} (h : F.coeff = G.coeff) : F = G := by
  cases F; cases G; congr

/-- The `μ`-th component `F_μ(τ) = Σ_{N ≡ μ (4)} c(N) e(Nτ/4)` on `ℂ`. -/
noncomputable def comp (F : PosPlusCuspForm lam) (μ : ZMod 2) (τ : ℂ) : ℂ :=
  posComp F.coeff μ τ

/-- The `0`-th component `F₀(τ) = Σ_{m ≥ 1} c(4m) e(mτ)` on `ℂ`. -/
noncomputable def hMu0 (F : PosPlusCuspForm lam) (τ : ℂ) : ℂ := F.comp 0 τ

/-- The `1`-st component `F₁(τ) = Σ_{m ≥ 0} c(4m + 1) e((m + 1/4)τ)` on `ℂ`. -/
noncomputable def hMu1 (F : PosPlusCuspForm lam) (τ : ℂ) : ℂ := F.comp 1 τ

/-- View `F` as a vector-valued function `ℍ → (posModule 1 → ℂ)`. -/
noncomputable def vec (F : PosPlusCuspForm lam) : ℍ → (posModule 1 → ℂ) :=
  fun τ μ ↦ F.comp μ τ

noncomputable instance : CoeFun (PosPlusCuspForm lam) (fun _ ↦ ZMod 2 → ℍ → ℂ) :=
  ⟨fun F μ τ ↦ F.comp μ τ⟩

@[simp] theorem coe_apply (F : PosPlusCuspForm lam) (μ : ZMod 2) (τ : ℍ) :
    F μ τ = F.comp μ τ := rfl

@[simp] theorem vec_apply (F : PosPlusCuspForm lam) (τ : ℍ) (μ : ZMod 2) :
    F.vec τ μ = F μ τ := rfl

@[simp] theorem hMu0_coe (F : PosPlusCuspForm lam) (τ : ℍ) : F.hMu0 τ = F 0 τ := rfl

@[simp] theorem hMu1_coe (F : PosPlusCuspForm lam) (τ : ℍ) : F.hMu1 τ = F 1 τ := rfl

/-- Zero form in `PosPlusCuspForm lam`. -/
noncomputable instance : Zero (PosPlusCuspForm lam) where
  zero :=
    { coeff := 0
      coeff_zero := rfl
      coeff_plus := fun _ h ↦ absurd rfl h
      qsummable := fun _ _ ↦ by simp
      sLaw := fun τ _ μ ↦ by simp [posComp_zero] }

/-- Addition in `PosPlusCuspForm lam`. -/
noncomputable instance : Add (PosPlusCuspForm lam) where
  add F G :=
    { coeff := F.coeff + G.coeff
      coeff_zero := by simp [F.coeff_zero, G.coeff_zero]
      coeff_plus := fun N h ↦ by
        by_contra hmod
        push Not at hmod
        have hF : F.coeff N = 0 := by
          by_contra hc; rcases F.coeff_plus N hc with h0 | h1 <;> omega
        have hG : G.coeff N = 0 := by
          by_contra hc; rcases G.coeff_plus N hc with h0 | h1 <;> omega
        exact h (by simp [hF, hG])
      qsummable := fun y hy ↦
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun N ↦ by
            have := norm_add_le (F.coeff N) (G.coeff N)
            simpa [add_mul] using mul_le_mul_of_nonneg_right this (Real.exp_pos _).le)
          ((F.qsummable y hy).add (G.qsummable y hy))
      sLaw := fun τ hτ μ ↦ by
        rw [posComp_add F.qsummable G.qsummable μ (im_neg_inv_pos hτ),
          posComp_add F.qsummable G.qsummable 0 hτ,
          posComp_add F.qsummable G.qsummable 1 hτ,
          F.sLaw τ hτ μ, G.sLaw τ hτ μ]
        ring }

/-- Negation in `PosPlusCuspForm lam`. -/
noncomputable instance : Neg (PosPlusCuspForm lam) where
  neg F :=
    { coeff := -F.coeff
      coeff_zero := by simp [F.coeff_zero]
      coeff_plus := fun N h ↦ F.coeff_plus N (by simpa using h)
      qsummable := fun y hy ↦ (F.qsummable y hy).congr fun N ↦ by simp
      sLaw := fun τ hτ μ ↦ by
        rw [posComp_neg, posComp_neg, posComp_neg, F.sLaw τ hτ μ]
        ring }

/-- Subtraction in `PosPlusCuspForm lam`. -/
noncomputable instance : Sub (PosPlusCuspForm lam) where
  sub F G := F + (-G)

/-- Scalar multiplication by `ℂ` in `PosPlusCuspForm lam`. -/
noncomputable instance : SMul ℂ (PosPlusCuspForm lam) where
  smul a F :=
    { coeff := a • F.coeff
      coeff_zero := by simp [F.coeff_zero]
      coeff_plus := fun N h ↦ F.coeff_plus N (fun hc ↦ h (by simp [hc]))
      qsummable := fun y hy ↦
        ((F.qsummable y hy).mul_left ‖a‖).congr fun N ↦ by simp [mul_assoc]
      sLaw := fun τ hτ μ ↦ by
        rw [posComp_smul, posComp_smul, posComp_smul, F.sLaw τ hτ μ]
        ring }

@[simp] theorem zero_coeff (N : ℕ) : (0 : PosPlusCuspForm lam).coeff N = 0 := rfl

@[simp] theorem add_coeff (F G : PosPlusCuspForm lam) (N : ℕ) :
    (F + G).coeff N = F.coeff N + G.coeff N := rfl

@[simp] theorem neg_coeff (F : PosPlusCuspForm lam) (N : ℕ) :
    (-F).coeff N = -F.coeff N := rfl

@[simp] theorem sub_coeff (F G : PosPlusCuspForm lam) (N : ℕ) :
    (F - G).coeff N = F.coeff N - G.coeff N := (sub_eq_add_neg _ _).symm

@[simp] theorem smul_coeff (a : ℂ) (F : PosPlusCuspForm lam) (N : ℕ) :
    (a • F).coeff N = a * F.coeff N := rfl

noncomputable instance : AddCommGroup (PosPlusCuspForm lam) where
  add_assoc F G H := by ext N; simp [add_assoc]
  zero_add F := by ext N; simp
  add_zero F := by ext N; simp
  add_comm F G := by ext N; simp [add_comm]
  neg_add_cancel F := by ext N; simp
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Module ℂ (PosPlusCuspForm lam) where
  one_smul F := by ext N; simp
  mul_smul a b F := by ext N; simp [mul_assoc]
  smul_zero a := by ext N; simp
  smul_add a F G := by ext N; simp [mul_add]
  add_smul a b F := by ext N; simp [add_mul]
  zero_smul F := by ext N; simp

@[simp] theorem zero_comp (μ : ZMod 2) (τ : ℂ) : (0 : PosPlusCuspForm lam).comp μ τ = 0 :=
  posComp_zero μ τ

@[simp] theorem add_comp (F G : PosPlusCuspForm lam) (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    (F + G).comp μ τ = F.comp μ τ + G.comp μ τ :=
  posComp_add F.qsummable G.qsummable μ hτ

@[simp] theorem neg_comp (F : PosPlusCuspForm lam) (μ : ZMod 2) (τ : ℂ) :
    (-F).comp μ τ = -F.comp μ τ :=
  posComp_neg F.coeff μ τ

@[simp] theorem sub_comp (F G : PosPlusCuspForm lam) (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    (F - G).comp μ τ = F.comp μ τ - G.comp μ τ := by
  change (F + -G).comp μ τ = _
  rw [add_comp F (-G) μ hτ, neg_comp, sub_eq_add_neg]

@[simp] theorem smul_comp (a : ℂ) (F : PosPlusCuspForm lam) (μ : ZMod 2) (τ : ℂ) :
    (a • F).comp μ τ = a * F.comp μ τ :=
  posComp_smul a F.coeff μ τ

/-! ### Fourier expansions, holomorphy, `T`-law, and `Mp₂(ℤ)`-invariance -/

private theorem hasSum_posComp_zero {c : ℕ → ℂ} (hc0 : c 0 = 0)
    (hqs : ∀ y : ℝ, 0 < y → Summable fun N : ℕ ↦ ‖c N‖ * Real.exp (-(2 * π * N * y)))
    {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ c (4 * m) * cexp (2 * π * I * m * τ)) (posComp c 0 τ) := by
  have hx : 0 < (τ / 4).im := by rw [Complex.div_ofNat_im]; positivity
  have h := hasSum_qser (qsummable_posRes hqs 0) (posRes_nonpos c 0) hx
  have hinj : Function.Injective (fun m : ℕ ↦ (4 * m : ℤ)) := fun a b hab ↦ by
    simp only at hab; omega
  have hsupp : ∀ N ∉ Set.range (fun m : ℕ ↦ (4 * m : ℤ)),
      posRes c 0 N * cexp (2 * π * I * (N * (τ / 4))) = 0 := by
    intro N hN
    suffices posRes c 0 N = 0 by rw [this, zero_mul]
    by_contra hc
    obtain ⟨hpos, hmod⟩ := posRes_ne_zero hc
    apply hN
    refine ⟨(N / 4).toNat, ?_⟩
    simp only [ZMod.val_zero, Nat.cast_zero] at hmod
    simp only
    omega
  have h' := (hinj.hasSum_iff hsupp).mpr h
  refine h'.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, posRes, ZMod.val_zero, Nat.cast_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hc0]
  · have hcond : 0 < (4 * (m : ℤ)) ∧ (4 * (m : ℤ)) % 4 = 0 := ⟨by omega, by omega⟩
    simp only [hcond, and_self, ↓reduceIte]
    have htn : (4 * (m : ℤ)).toNat = 4 * m := by omega
    rw [htn]
    congr 2
    push_cast
    ring

private theorem hasSum_posComp_one {c : ℕ → ℂ}
    (hqs : ∀ y : ℝ, 0 < y → Summable fun N : ℕ ↦ ‖c N‖ * Real.exp (-(2 * π * N * y)))
    {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ c (4 * m + 1) * cexp (2 * π * I * (m + 1 / 4) * τ))
      (posComp c 1 τ) := by
  have hx : 0 < (τ / 4).im := by rw [Complex.div_ofNat_im]; positivity
  have h := hasSum_qser (qsummable_posRes hqs 1) (posRes_nonpos c 1) hx
  have hinj : Function.Injective (fun m : ℕ ↦ (4 * m + 1 : ℤ)) := fun a b hab ↦ by
    simp only at hab; omega
  have hsupp : ∀ N ∉ Set.range (fun m : ℕ ↦ (4 * m + 1 : ℤ)),
      posRes c 1 N * cexp (2 * π * I * (N * (τ / 4))) = 0 := by
    intro N hN
    suffices posRes c 1 N = 0 by rw [this, zero_mul]
    by_contra hc
    obtain ⟨hpos, hmod⟩ := posRes_ne_zero hc
    apply hN
    refine ⟨(N / 4).toNat, ?_⟩
    simp only [ZMod.val_one, Nat.cast_one] at hmod
    simp only
    omega
  have h' := (hinj.hasSum_iff hsupp).mpr h
  refine h'.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, posRes, ZMod.val_one, Nat.cast_one]
  have hcond : 0 < (4 * (m : ℤ) + 1) ∧ (4 * (m : ℤ) + 1) % 4 = 1 := ⟨by omega, by omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  have htn : (4 * (m : ℤ) + 1).toNat = 4 * m + 1 := by omega
  rw [htn]
  congr 2
  push_cast
  ring

/-- Fourier expansion of the `0`-th component: `F₀(τ) = Σ_m c(4m) e(mτ)`. -/
theorem hasSum_hMu0_complex (F : PosPlusCuspForm lam) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ F.coeff (4 * m) * cexp (2 * π * I * m * τ)) (F.hMu0 τ) :=
  hasSum_posComp_zero F.coeff_zero F.qsummable hτ

/-- Fourier expansion of `F 0 τ` on `ℍ`. -/
theorem hasSum_hMu0 (F : PosPlusCuspForm lam) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ F.coeff (4 * m) * cexp (2 * π * I * m * τ)) (F 0 τ) :=
  F.hasSum_hMu0_complex τ.im_pos

/-- Fourier expansion of the `1`-st component: `F₁(τ) = Σ_m c(4m + 1) e((m + 1/4)τ)`. -/
theorem hasSum_hMu1_complex (F : PosPlusCuspForm lam) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ F.coeff (4 * m + 1) * cexp (2 * π * I * (m + 1 / 4) * τ)) (F.hMu1 τ) :=
  hasSum_posComp_one F.qsummable hτ

/-- Fourier expansion of `F 1 τ` on `ℍ`. -/
theorem hasSum_hMu1 (F : PosPlusCuspForm lam) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ F.coeff (4 * m + 1) * cexp (2 * π * I * (m + 1 / 4) * τ)) (F 1 τ) :=
  F.hasSum_hMu1_complex τ.im_pos

/-- Holomorphy of `F.comp μ` on the upper half-plane. -/
theorem differentiableOn_comp (F : PosPlusCuspForm lam) (μ : ZMod 2) :
    DifferentiableOn ℂ (F.comp μ) {τ : ℂ | 0 < τ.im} := by
  have hd := differentiableOn_qser (qsummable_posRes F.qsummable μ) (posRes_nonpos F.coeff μ)
  have hdiv : DifferentiableOn ℂ (fun τ : ℂ ↦ τ / 4) {τ : ℂ | 0 < τ.im} :=
    (differentiable_id.div_const 4).differentiableOn
  refine hd.comp hdiv fun τ hτ ↦ ?_
  change 0 < (τ / 4).im
  rw [Complex.div_ofNat_im]
  exact div_pos hτ four_pos

theorem differentiableAt_comp (F : PosPlusCuspForm lam) (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (F.comp μ) τ :=
  (F.differentiableOn_comp μ τ hτ).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ)

theorem continuous_comp (F : PosPlusCuspForm lam) (μ : ZMod 2) :
    Continuous fun τ : ℍ ↦ F μ τ :=
  (F.differentiableOn_comp μ).continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    fun τ ↦ τ.im_pos

/-- `T`-law on `comp μ`: `F_μ(τ + 1) = (if μ = 0 then 1 else i) F_μ(τ)`. -/
theorem comp_T (F : PosPlusCuspForm lam) (μ : ZMod 2) (τ : ℂ) :
    F.comp μ (τ + 1) = (if μ = 0 then 1 else I) * F.comp μ τ := by
  have h1 : (τ + 1) / 4 = τ / 4 + ((1 : ℕ) : ℂ) / 4 := by push_cast; ring
  unfold comp posComp
  rw [h1]
  have hq := qser_add_quarter (b := posRes F.coeff μ) (ρ := μ.val)
    (fun N hN ↦ (posRes_ne_zero hN).2) 1 (τ / 4)
  rw [hq]
  rcases zmod2_cases μ with rfl | rfl
  · simp
  · have hv : (1 : ZMod 2).val = 1 := rfl
    simp [hv]

/-- `T`-law on `F₀`: `F₀(τ + 1) = F₀(τ)`. -/
theorem hMu0_T (F : PosPlusCuspForm lam) (τ : ℂ) : F.hMu0 (τ + 1) = F.hMu0 τ := by
  simpa [hMu0] using F.comp_T 0 τ

/-- `T`-law on `F₁`: `F₁(τ + 1) = i F₁(τ)`. -/
theorem hMu1_T (F : PosPlusCuspForm lam) (τ : ℂ) : F.hMu1 (τ + 1) = I * F.hMu1 τ := by
  simpa [hMu1] using F.comp_T 1 τ

/-- `S`-law on `F₀`. -/
theorem hMu0_S (F : PosPlusCuspForm lam) {τ : ℂ} (hτ : 0 < τ.im) :
    F.hMu0 (-1 / τ) =
      halfPow τ ^ (2 * lam + 1) * ((1 - I) / 2) * (F.hMu0 τ + F.hMu1 τ) := by
  simpa [hMu0, hMu1, comp] using F.sLaw τ hτ 0

/-- `S`-law on `F₁`. -/
theorem hMu1_S (F : PosPlusCuspForm lam) {τ : ℂ} (hτ : 0 < τ.im) :
    F.hMu1 (-1 / τ) =
      halfPow τ ^ (2 * lam + 1) * ((1 - I) / 2) * (F.hMu0 τ - F.hMu1 τ) := by
  have h := F.sLaw τ hτ 1
  simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at h
  unfold hMu0 hMu1 comp
  rw [h]
  ring

/-- **Full `Mp₂(ℤ)`-invariance**: `F.vec` is invariant under `mslash (2 * lam + 1) (posRep 1)`. -/
theorem mslash_vec (F : PosPlusCuspForm lam) (g : Mp2Z) :
    mslash (2 * lam + 1) (posRep 1) g F.vec = F.vec := by
  refine mslash_eq_self_of_s_t ?_ ?_ g
  · funext τ
    rw [mslash_apply, mAut_s, toSL_s]
    have h0 : halfPow τ ^ (2 * lam + 1) ≠ 0 := pow_ne_zero _ (halfPow_ne_zero τ.im_pos)
    have hS : F.vec (ModularGroup.S • τ) =
        halfPow τ ^ (2 * lam + 1) •
          (posRep 1 s : Module.End ℂ (posModule 1 → ℂ)) (F.vec τ) := by
      funext μ
      rw [Pi.smul_apply, smul_eq_mul, posRep_one_s_apply]
      change F.comp μ ((ModularGroup.S • τ : ℍ) : ℂ) = _
      rw [TauTrack.Braiding.Metaplectic.coe_S_smul, show -(τ : ℂ)⁻¹ = -1 / (τ : ℂ) by ring]
      simpa [comp, vec, mul_assoc] using F.sLaw τ τ.im_pos μ
    rw [hS, map_smul]
    generalize posRep 1 s = u
    rw [units_inv_apply_apply u, smul_smul, inv_mul_cancel₀ h0, one_smul]
  · funext τ
    rw [mslash_t_apply]
    have hT : F.vec (ModularGroup.T • τ) =
        (posRep 1 t : Module.End ℂ (posModule 1 → ℂ)) (F.vec τ) := by
      funext μ
      rw [posRep_one_t_apply]
      change F.comp μ ((ModularGroup.T • τ : ℍ) : ℂ) = _
      rw [coe_T_smul]
      exact F.comp_T μ τ
    rw [hT]
    generalize posRep 1 t = u
    exact units_inv_apply_apply u (F.vec τ)

/-- If both components vanish on `ℍ`, then `F = 0`. -/
theorem eq_zero_of_comp_eq_zero (F : PosPlusCuspForm lam)
    (h0 : ∀ τ : ℍ, F 0 τ = 0) (h1 : ∀ τ : ℍ, F 1 τ = 0) : F = 0 := by
  have hc : ∀ μ : ZMod 2, ∀ N : ℤ, posRes F.coeff μ N = 0 := by
    intro μ N
    refine qser_coeff_eq_zero_of_eq_zero (qsummable_posRes F.qsummable μ)
      (posRes_nonpos F.coeff μ) (fun w hw ↦ ?_) N
    have h4 : 0 < (4 * w).im := by simp [hw]
    have e : (4 * w) / 4 = w := by ring
    rcases zmod2_cases μ with rfl | rfl
    · simpa [comp, posComp, e] using h0 ⟨4 * w, h4⟩
    · simpa [comp, posComp, e] using h1 ⟨4 * w, h4⟩
  ext N
  rw [zero_coeff]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact F.coeff_zero
  · by_contra hne
    rcases F.coeff_plus N hne with hmod | hmod
    · have h := hc 0 (N : ℤ)
      simp only [posRes, ZMod.val_zero, Nat.cast_zero, Int.natCast_pos, Int.toNat_natCast] at h
      have hcond : 0 < N ∧ (N : ℤ) % 4 = 0 := ⟨hN, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at h
      exact hne h
    · have h := hc 1 (N : ℤ)
      simp only [posRes, ZMod.val_one, Nat.cast_one, Int.natCast_pos, Int.toNat_natCast] at h
      have hcond : 0 < N ∧ (N : ℤ) % 4 = 1 := ⟨hN, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at h
      exact hne h

/-! ### Exponential cusp decay, Petersson norm & inner product, and Hecke bound -/

/-- **Exponential cusp decay**: at any height `Im τ ≥ y₀ > 0`,
`‖F.comp μ τ‖ ≤ C · exp (−π Im τ / 2)`. -/
theorem exists_norm_comp_le_exp (F : PosPlusCuspForm lam) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, y₀ ≤ τ.im → ∀ μ : ZMod 2,
      ‖F.comp μ τ‖ ≤ C * Real.exp (-(π / 2 * τ.im)) := by
  set S0 := ∑' n : ℤ, ‖posRes F.coeff 0 n‖ * Real.exp (-(2 * π * n * (y₀ / 4)))
  set S1 := ∑' n : ℤ, ‖posRes F.coeff 1 n‖ * Real.exp (-(2 * π * n * (y₀ / 4)))
  have hS0 : 0 ≤ S0 := tsum_nonneg fun n ↦ by positivity
  have hS1 : 0 ≤ S1 := tsum_nonneg fun n ↦ by positivity
  refine ⟨Real.exp (π / 2 * y₀) * (S0 + S1), by positivity, fun τ hτ μ ↦ ?_⟩
  have hsum := qsummable_posRes F.qsummable μ (y₀ / 4) (by positivity)
  have hbd : ∀ n : ℤ, ‖posRes F.coeff μ n * cexp (2 * π * I * (n * (τ / 4)))‖ ≤
      (Real.exp (π / 2 * y₀) * Real.exp (-(π / 2 * τ.im))) *
        (‖posRes F.coeff μ n‖ * Real.exp (-(2 * π * n * (y₀ / 4)))) := by
    intro n
    rw [norm_mul, norm_cexp_qn, Complex.div_ofNat_im]
    rcases le_or_gt n 0 with hn | hn
    · rw [posRes_nonpos F.coeff μ n hn]; simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp : -(2 * π * (n : ℝ) * (τ.im / 4)) ≤
          π / 2 * y₀ + -(π / 2 * τ.im) + -(2 * π * (n : ℝ) * (y₀ / 4)) := by
        have := mul_nonneg (mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr hτ)) Real.pi_pos.le
        nlinarith
      calc ‖posRes F.coeff μ n‖ * Real.exp (-(2 * π * (n : ℝ) * (τ.im / 4)))
          ≤ ‖posRes F.coeff μ n‖ *
              Real.exp (π / 2 * y₀ + -(π / 2 * τ.im) + -(2 * π * (n : ℝ) * (y₀ / 4))) := by
            gcongr
        _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  have hle : ‖F.comp μ τ‖ ≤ Real.exp (π / 2 * y₀) * Real.exp (-(π / 2 * τ.im)) *
      ∑' n : ℤ, ‖posRes F.coeff μ n‖ * Real.exp (-(2 * π * n * (y₀ / 4))) := by
    unfold comp posComp qser
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded (hsum.mul_left _).hasSum hbd
  have hS : ∑' n : ℤ, ‖posRes F.coeff μ n‖ * Real.exp (-(2 * π * n * (y₀ / 4))) ≤ S0 + S1 := by
    rcases zmod2_cases μ with rfl | rfl <;> linarith
  calc ‖F.comp μ τ‖
      ≤ Real.exp (π / 2 * y₀) * Real.exp (-(π / 2 * τ.im)) * (S0 + S1) :=
        hle.trans (mul_le_mul_of_nonneg_left hS (by positivity))
    _ = Real.exp (π / 2 * y₀) * (S0 + S1) * Real.exp (-(π / 2 * τ.im)) := by ring

end PosPlusCuspForm

/-- The `SL₂(ℤ)`-invariant Petersson density `(|F₀|² + |F₁|²) v^{λ + 1/2}`. -/
noncomputable def petNormPos {lam : ℕ} (F : PosPlusCuspForm lam) (τ : ℍ) : ℝ :=
  (‖F 0 τ‖ ^ 2 + ‖F 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2)

theorem petNormPos_nonneg {lam : ℕ} (F : PosPlusCuspForm lam) (τ : ℍ) :
    0 ≤ petNormPos F τ := by
  have := τ.im_pos
  unfold petNormPos
  positivity

private theorem petNormPos_T {lam : ℕ} (F : PosPlusCuspForm lam) (τ : ℍ) :
    petNormPos F (ModularGroup.T • τ) = petNormPos F τ := by
  unfold petNormPos
  have h0 : F 0 (ModularGroup.T • τ) = F 0 τ := by
    change F.hMu0 ((ModularGroup.T • τ : ℍ) : ℂ) = F.hMu0 τ
    rw [coe_T_smul, F.hMu0_T]
  have h1 : F 1 (ModularGroup.T • τ) = I * F 1 τ := by
    change F.hMu1 ((ModularGroup.T • τ : ℍ) : ℂ) = I * F.hMu1 τ
    rw [coe_T_smul, F.hMu1_T]
  have him : (ModularGroup.T • τ).im = τ.im := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]
  rw [h0, h1, him, norm_mul, Complex.norm_I, one_mul]

private theorem petNormPos_S {lam : ℕ} (F : PosPlusCuspForm lam) (τ : ℍ) :
    petNormPos F (ModularGroup.S • τ) = petNormPos F τ := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have hτ0 : (τ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hτ
  set N := ‖(τ : ℂ)‖ with hN
  have hNpos : 0 < N := norm_pos_iff.mpr hτ0
  have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [TauTrack.Braiding.Metaplectic.coe_S_smul]; ring
  have hi : (ModularGroup.S • τ).im = τ.im / N ^ 2 := by
    rw [← UpperHalfPlane.coe_im, hc, hN, ← Complex.normSq_eq_norm_sq, neg_div, one_div, neg_im,
      inv_im, neg_div, neg_neg, UpperHalfPlane.coe_im]
  have hs : ‖halfPow (τ : ℂ)‖ ^ 2 = N := by
    rw [← norm_pow, halfPow_sq]
  have hz : ‖halfPow (τ : ℂ) ^ (2 * lam + 1)‖ ^ 2 = N ^ (2 * lam + 1) := by
    rw [norm_pow, sq, ← mul_pow, ← sq, hs]
  have hI : ‖(1 - I) / 2‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have hr : (τ.im / N ^ 2) ^ ((lam : ℝ) + 1 / 2) =
      τ.im ^ ((lam : ℝ) + 1 / 2) / N ^ (2 * lam + 1) := by
    rw [Real.div_rpow τ.im_pos.le (sq_nonneg N), ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show ((2 : ℕ) : ℝ) * ((lam : ℝ) + 1 / 2) = ((2 * lam + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hNn : 0 < N ^ (2 * lam + 1) := pow_pos hNpos _
  have hpar : ‖F 0 τ + F 1 τ‖ ^ 2 + ‖F 0 τ - F 1 τ‖ ^ 2 =
      2 * (‖F 0 τ‖ ^ 2 + ‖F 1 τ‖ ^ 2) := by
    rw [sq, sq, sq, sq]
    linarith [parallelogram_law_with_norm ℝ (F 0 τ) (F 1 τ)]
  have h0 : F 0 (ModularGroup.S • τ) =
      halfPow (τ : ℂ) ^ (2 * lam + 1) * ((1 - I) / 2) * (F 0 τ + F 1 τ) := by
    change F.hMu0 ((ModularGroup.S • τ : ℍ) : ℂ) = _
    rw [hc, F.hMu0_S hτ]
    rfl
  have h1 : F 1 (ModularGroup.S • τ) =
      halfPow (τ : ℂ) ^ (2 * lam + 1) * ((1 - I) / 2) * (F 0 τ - F 1 τ) := by
    change F.hMu1 ((ModularGroup.S • τ : ℍ) : ℂ) = _
    rw [hc, F.hMu1_S hτ]
    rfl
  unfold petNormPos
  rw [h0, h1, hi, hr, norm_mul, norm_mul, norm_mul, norm_mul,
    mul_pow, mul_pow, mul_pow, mul_pow, hz, hI]
  field_simp
  linear_combination hpar

/-- **`SL₂(ℤ)`-invariance of `petNormPos`**. -/
theorem petNormPos_smul {lam : ℕ} (F : PosPlusCuspForm lam) (g : SL(2, ℤ)) (τ : ℍ) :
    petNormPos F (g • τ) = petNormPos F τ := by
  have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤
      invariantSubgroup (petNormPos F) := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact petNormPos_S F
    · exact petNormPos_T F
  rw [SpecialLinearGroup.SL2Z_generators] at hle
  exact hle (Subgroup.mem_top g) τ

theorem continuous_petNormPos {lam : ℕ} (F : PosPlusCuspForm lam) :
    Continuous (petNormPos F) :=
  (((F.continuous_comp 0).norm.pow 2).add ((F.continuous_comp 1).norm.pow 2)).mul
    (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ .inl τ.im_ne_zero)

private theorem petNormPos_isBigO {lam : ℕ} (F : PosPlusCuspForm lam) :
    petNormPos F =O[UpperHalfPlane.atImInfty] fun τ ↦ τ.im ^ (0 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := F.exists_norm_comp_le_exp one_pos
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((lam : ℝ) + 1 / 2) π Real.pi_pos
  have hev : ∀ᶠ v in atTop, v ^ ((lam : ℝ) + 1 / 2) * Real.exp (-π * v) ∈ Set.Iic 1 ∧ 1 ≤ v :=
    (ht.eventually (Iic_mem_nhds one_pos)).and (eventually_ge_atTop 1)
  refine Asymptotics.IsBigO.of_bound (2 * C ^ 2) ?_
  filter_upwards [hev.comap UpperHalfPlane.im] with τ hτ
  obtain ⟨h1, hge⟩ := hτ
  have h1 : τ.im ^ ((lam : ℝ) + 1 / 2) * Real.exp (-π * τ.im) ≤ 1 := h1
  rw [Real.rpow_zero, norm_one, mul_one, Real.norm_of_nonneg (petNormPos_nonneg F τ)]
  have e0 : ‖F 0 τ‖ ≤ C * Real.exp (-(π / 2 * τ.im)) := hC τ hge 0
  have e1 : ‖F 1 τ‖ ≤ C * Real.exp (-(π / 2 * τ.im)) := hC τ hge 1
  have e0' : ‖F 0 τ‖ ^ 2 ≤ (C * Real.exp (-(π / 2 * τ.im))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) e0 2
  have e1' : ‖F 1 τ‖ ^ 2 ≤ (C * Real.exp (-(π / 2 * τ.im))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) e1 2
  have hsq : Real.exp (-(π / 2 * τ.im)) ^ 2 = Real.exp (-π * τ.im) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hr : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg τ.im_pos.le _
  unfold petNormPos
  calc (‖F 0 τ‖ ^ 2 + ‖F 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2)
      ≤ ((C * Real.exp (-(π / 2 * τ.im))) ^ 2 + (C * Real.exp (-(π / 2 * τ.im))) ^ 2) *
          τ.im ^ ((lam : ℝ) + 1 / 2) :=
        mul_le_mul_of_nonneg_right (add_le_add e0' e1') hr
    _ = 2 * C ^ 2 * (τ.im ^ ((lam : ℝ) + 1 / 2) * Real.exp (-π * τ.im)) := by
        rw [mul_pow, hsq]; ring
    _ ≤ 2 * C ^ 2 := mul_le_of_le_one_right (by positivity) h1

/-- **Boundedness of `petNormPos`** on the entire upper half-plane. -/
theorem exists_bound_petNormPos {lam : ℕ} (F : PosPlusCuspForm lam) :
    ∃ M : ℝ, ∀ τ : ℍ, petNormPos F τ ≤ M := by
  obtain ⟨M, hM⟩ := ModularGroup.exists_bound_of_invariant_of_isBigO (continuous_petNormPos F)
    le_rfl (petNormPos_isBigO F) (petNormPos_smul F)
  refine ⟨M, fun τ ↦ ?_⟩
  have := hM τ
  rwa [Real.rpow_zero, mul_one, Real.norm_of_nonneg (petNormPos_nonneg F τ)] at this

/-- Integrability of `petNormPos F` over `𝒟ᵒ`. -/
theorem integrableOn_petNormPos {lam : ℕ} (F : PosPlusCuspForm lam) :
    IntegrableOn (petNormPos F) ModularGroup.fdo volume := by
  obtain ⟨M, hM⟩ := exists_bound_petNormPos F
  have hsub : ModularGroup.fdo ⊆ ModularGroup.fd := fun τ h ↦ by
    rw [ModularGroup.fdo_eq_interior_fd] at h; exact interior_subset h
  refine Measure.integrableOn_of_bounded (M := M)
    ((measure_mono hsub).trans_lt ModularGroup.volume_fd_lt_top).ne
    (continuous_petNormPos F).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun τ ↦ ?_
  rw [Real.norm_of_nonneg (petNormPos_nonneg F τ)]
  exact hM τ

/-- **Petersson norm** on `PosPlusCuspForm lam`:
`⟨F, F⟩ = ∫_{𝒟ᵒ} (‖F 0 τ‖² + ‖F 1 τ‖²) (Im τ)^{λ + 1/2} dμ`. -/
noncomputable def plusPetPos {lam : ℕ} (F : PosPlusCuspForm lam) : ℝ :=
  ∫ τ in ModularGroup.fdo, petNormPos F τ

/-- **Sesquilinear Petersson inner product** on `PosPlusCuspForm lam`:
`⟨F, G⟩ = ∫_{𝒟ᵒ} (F₀ Ḡ₀ + F₁ Ḡ₁) (Im τ)^{λ + 1/2} dμ`. -/
noncomputable def plusInnerPos {lam : ℕ} (F G : PosPlusCuspForm lam) : ℂ :=
  ∫ τ in ModularGroup.fdo,
    (F 0 τ * conj (G 0 τ) + F 1 τ * conj (G 1 τ)) * ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem integrableOn_plusInnerPos {lam : ℕ} (F G : PosPlusCuspForm lam) :
    IntegrableOn (fun τ : ℍ ↦
      (F 0 τ * conj (G 0 τ) + F 1 τ * conj (G 1 τ)) * ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
      ModularGroup.fdo volume := by
  obtain ⟨MF, hMF⟩ := exists_bound_petNormPos F
  obtain ⟨MG, hMG⟩ := exists_bound_petNormPos G
  have hsub : ModularGroup.fdo ⊆ ModularGroup.fd := fun τ h ↦ by
    rw [ModularGroup.fdo_eq_interior_fd] at h; exact interior_subset h
  have hcont : Continuous fun τ : ℍ ↦
      (F 0 τ * conj (G 0 τ) + F 1 τ * conj (G 1 τ)) * ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) :=
    (((F.continuous_comp 0).mul (Complex.continuous_conj.comp (G.continuous_comp 0))).add
      ((F.continuous_comp 1).mul (Complex.continuous_conj.comp (G.continuous_comp 1)))).mul
      (Complex.continuous_ofReal.comp
        (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ .inl τ.im_ne_zero))
  refine Measure.integrableOn_of_bounded (M := (MF + MG) / 2)
    ((measure_mono hsub).trans_lt ModularGroup.volume_fd_lt_top).ne
    hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun τ ↦ ?_
  have hr : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg τ.im_pos.le _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  have hcs : ‖F 0 τ * conj (G 0 τ) + F 1 τ * conj (G 1 τ)‖ ≤
      ((‖F 0 τ‖ ^ 2 + ‖F 1 τ‖ ^ 2) + (‖G 0 τ‖ ^ 2 + ‖G 1 τ‖ ^ 2)) / 2 := by
    have h1 := norm_add_le (F 0 τ * conj (G 0 τ)) (F 1 τ * conj (G 1 τ))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj] at h1
    nlinarith [sq_nonneg (‖F 0 τ‖ - ‖G 0 τ‖), sq_nonneg (‖F 1 τ‖ - ‖G 1 τ‖)]
  have hF := hMF τ
  have hG := hMG τ
  unfold petNormPos at hF hG
  calc ‖F 0 τ * conj (G 0 τ) + F 1 τ * conj (G 1 τ)‖ * τ.im ^ ((lam : ℝ) + 1 / 2)
      ≤ (((‖F 0 τ‖ ^ 2 + ‖F 1 τ‖ ^ 2) + (‖G 0 τ‖ ^ 2 + ‖G 1 τ‖ ^ 2)) / 2) *
          τ.im ^ ((lam : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_right hcs hr
    _ = ((‖F 0 τ‖ ^ 2 + ‖F 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2) +
          (‖G 0 τ‖ ^ 2 + ‖G 1 τ‖ ^ 2) * τ.im ^ ((lam : ℝ) + 1 / 2)) / 2 := by ring
    _ ≤ (MF + MG) / 2 := by linarith

theorem plusInnerPos_self {lam : ℕ} (F : PosPlusCuspForm lam) :
    plusInnerPos F F = (plusPetPos F : ℂ) := by
  unfold plusInnerPos plusPetPos
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
  unfold petNormPos
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem plusInnerPos_smul_left {lam : ℕ} (c : ℂ) (F G : PosPlusCuspForm lam) :
    plusInnerPos (c • F) G = c * plusInnerPos F G := by
  unfold plusInnerPos
  rw [← integral_const_mul]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
  simp only [PosPlusCuspForm.smul_comp]
  ring

theorem plusInnerPos_add_left {lam : ℕ} (F₁ F₂ G : PosPlusCuspForm lam) :
    plusInnerPos (F₁ + F₂) G = plusInnerPos F₁ G + plusInnerPos F₂ G := by
  unfold plusInnerPos
  rw [← integral_add (integrableOn_plusInnerPos F₁ G) (integrableOn_plusInnerPos F₂ G)]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
  simp only [PosPlusCuspForm.add_comp _ _ _ τ.im_pos]
  ring

theorem plusInnerPos_conj_symm {lam : ℕ} (F G : PosPlusCuspForm lam) :
    conj (plusInnerPos F G) = plusInnerPos G F := by
  unfold plusInnerPos
  rw [← integral_conj]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
  simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem plusPetPos_nonneg {lam : ℕ} (F : PosPlusCuspForm lam) : 0 ≤ plusPetPos F :=
  setIntegral_nonneg ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ petNormPos_nonneg F τ

private theorem comp_eq_zero_of_vanish_fdo {lam : ℕ} (F : PosPlusCuspForm lam) (μ : ZMod 2)
    (hz : ∀ τ : ℍ, τ ∈ ModularGroup.fdo → F μ τ = 0) (τ : ℍ) : F μ τ = 0 := by
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have han := (F.differentiableOn_comp μ).analyticOnNhd hU
  have hpre : IsPreconnected {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  have hmem : (2 * I : ℂ) ∈ {w : ℂ | 0 < w.im} := by show 0 < (2 * I : ℂ).im; simp
  have hev : F.comp μ =ᶠ[𝓝 (2 * I : ℂ)] 0 := by
    filter_upwards
      [Metric.ball_mem_nhds (2 * I : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hi : 0 < w.im := by
      have := (abs_lt.mp ((Complex.abs_im_le_norm (w - 2 * I)).trans_lt hw)).1
      simp only [sub_im, mul_im, re_ofNat, im_ofNat, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, add_zero] at this
      linarith
    exact hz ⟨w, hi⟩ (mem_fdo_of_norm_sub_lt hw hi)
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hmem hev τ.im_pos

/-- **Positivity of the Petersson norm**: `0 < plusPetPos F` for every nonzero `F`. -/
theorem plusPetPos_pos_of_ne_zero {lam : ℕ} {F : PosPlusCuspForm lam} (hF : F ≠ 0) :
    0 < plusPetPos F := by
  refine (plusPetPos_nonneg F).lt_of_ne fun h ↦ hF ?_
  have hae : petNormPos F =ᵐ[volume.restrict ModularGroup.fdo] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (petNormPos_nonneg F))
      (integrableOn_petNormPos F)).mp h.symm
  have hon := Measure.eqOn_of_ae_eq hae (continuous_petNormPos F).continuousOn continuousOn_const
    (by rw [ModularGroup.isOpen_fdo.interior_eq]; exact subset_closure)
  have hvan : ∀ τ ∈ ModularGroup.fdo, F 0 τ = 0 ∧ F 1 τ = 0 := fun τ hτ ↦ by
    have h0 : petNormPos F τ = 0 := hon hτ
    unfold petNormPos at h0
    have hv : 0 < τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_pos_of_pos τ.im_pos _
    have hs : ‖F 0 τ‖ ^ 2 + ‖F 1 τ‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right hv.ne'
    have h0' : ‖F 0 τ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖F 0 τ‖, sq_nonneg ‖F 1 τ‖]
    have h1' : ‖F 1 τ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖F 0 τ‖, sq_nonneg ‖F 1 τ‖]
    exact ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0'),
      norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1')⟩
  exact F.eq_zero_of_comp_eq_zero
    (comp_eq_zero_of_vanish_fdo F 0 fun τ hτ ↦ (hvan τ hτ).1)
    (comp_eq_zero_of_vanish_fdo F 1 fun τ hτ ↦ (hvan τ hτ).2)

private theorem integral_exp_int_local (k : ℤ) :
    ∫ x in (0 : ℝ)..1, cexp (2 * π * I * k * x) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * π * I * (k : ℂ)) ≠ 0 := by
      simp [hk, Real.pi_ne_zero, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * (k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, show 2 * (π : ℂ) * I * (k : ℂ) = (k : ℂ) * (2 * π * I) by
        ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]
    simp

/-- Fourier coefficient extraction along a horizontal segment `x ∈ [0, 1]` at height `y > 0`. -/
theorem PosPlusCuspForm.integral_comp_fourier {lam : ℕ} (F : PosPlusCuspForm lam)
    (μ : ZMod 2) {N : ℕ} (hN : 0 < N) (hmod : N % 4 = μ.val) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, F.comp μ ((x : ℂ) + y * I) *
        cexp (-(2 * π * I * ((N : ℂ) * x / 4))) =
      F.coeff N * Real.exp (-(π * (N : ℝ) * y / 2)) := by
  set b := posRes F.coeff μ
  have hb := qsummable_posRes F.qsummable μ
  have hb0 := posRes_nonpos F.coeff μ
  have hval : ∀ M : ℤ, ∫ x in (0 : ℝ)..1,
      b M * cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
        cexp (-(2 * π * I * ((N : ℂ) * x / 4))) =
      if M = (N : ℤ) then b (N : ℤ) * Real.exp (-(π * (N : ℝ) * y / 2)) else 0 := by
    intro M
    by_cases hbM : b M = 0
    · simp only [hbM, zero_mul, intervalIntegral.integral_zero]
      split_ifs with h
      · subst h; rw [hbM, zero_mul]
      · rfl
    have hMmod := (posRes_ne_zero hbM).2
    have hdvd : (4 : ℤ) ∣ M - (N : ℤ) := by omega
    obtain ⟨k, hk⟩ := hdvd
    have hMC : (M : ℂ) = N + 4 * k := by
      have : M = (N : ℤ) + 4 * k := by omega
      exact_mod_cast this
    have hF : ∀ x : ℝ, b M * cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
        cexp (-(2 * π * I * ((N : ℂ) * x / 4))) =
        (b M * cexp (2 * π * I * (M * (y * I / 4)))) * cexp (2 * π * I * k * x) := by
      intro x
      rw [mul_assoc (b M), ← Complex.exp_add, mul_assoc (b M), ← Complex.exp_add, hMC]
      congr 2; ring
    simp_rw [hF]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_local]
    by_cases hk0 : k = 0
    · subst hk0
      have hMN : M = (N : ℤ) := by omega
      subst hMN
      simp only [↓reduceIte, mul_one]
      congr 1
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      linear_combination (π * (N : ℂ) * y / 2) * I_sq
    · have hMN : M ≠ (N : ℤ) := fun h ↦ hk0 (by omega)
      simp only [hk0, hMN, ↓reduceIte, mul_zero]
  have hsum : Summable fun M : ℤ ↦ ‖b M‖ * Real.exp (-(2 * π * M * (y / 4))) :=
    hb (y / 4) (by positivity)
  have hnorm : ∀ (M : ℤ) (x : ℝ), ‖b M * cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
      cexp (-(2 * π * I * ((N : ℂ) * x / 4)))‖ = ‖b M‖ * Real.exp (-(2 * π * M * (y / 4))) := by
    intro M x
    rw [norm_mul, norm_mul, norm_cexp_qn]
    have h1 : ‖cexp (-(2 * π * I * ((N : ℂ) * x / 4)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [h1, mul_one]
    congr 2
    simp
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (M : ℤ) (x : ℝ) ↦ b M * cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
      cexp (-(2 * π * I * ((N : ℂ) * x / 4))))
    (f := fun x : ℝ ↦ qser b (((x : ℂ) + y * I) / 4) * cexp (-(2 * π * I * ((N : ℂ) * x / 4))))
    (a := 0) (b := 1) (μ := volume) (fun M _ ↦ ‖b M‖ * Real.exp (-(2 * π * M * (y / 4))))
    (fun M ↦ (by fun_prop : Continuous fun x : ℝ ↦
      b M * cexp (2 * π * I * (M * (((x : ℂ) + y * I) / 4))) *
        cexp (-(2 * π * I * ((N : ℂ) * x / 4)))).aestronglyMeasurable)
    (fun M ↦ Eventually.of_forall fun x _ ↦ (hnorm M x).le)
    (Eventually.of_forall fun _ _ ↦ hsum)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ ↦ by
      have hx : 0 < (((x : ℂ) + y * I) / 4).im := by
        rw [Complex.div_ofNat_im]; simp [hy]
      exact (hasSum_qser hb hb0 hx).mul_right _)
  simp only [hval] at h
  have hbN : b (N : ℤ) = F.coeff N := by
    simp only [b, posRes, Int.natCast_pos, Int.toNat_natCast]
    have hcond : 0 < N ∧ (N : ℤ) % 4 = (μ.val : ℤ) := ⟨hN, by omega⟩
    simp only [hcond, and_self, ↓reduceIte]
  rw [← hbN]
  exact h.unique (hasSum_ite_eq (N : ℤ) _)

/-- **Hecke's coefficient bound**: `‖F.coeff N‖ ≤ C · N^{λ/2 + 1/4}` for all `N : ℕ`. -/
theorem PosPlusCuspForm.exists_norm_coeff_le {lam : ℕ} (F : PosPlusCuspForm lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖F.coeff N‖ ≤ C * (N : ℝ) ^ ((lam : ℝ) / 2 + 1 / 4) := by
  obtain ⟨M, hM⟩ := exists_bound_petNormPos F
  have hM0 : 0 ≤ M := (petNormPos_nonneg F UpperHalfPlane.I).trans (hM UpperHalfPlane.I)
  refine ⟨Real.sqrt M * Real.exp (π / 2), by positivity, fun N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [F.coeff_zero, norm_zero]; positivity
  by_cases hc : F.coeff N = 0
  · rw [hc, norm_zero]; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set y : ℝ := 1 / (N : ℝ) with hydef
  have hy : 0 < y := div_pos one_pos hNpos
  obtain ⟨μ, hmod⟩ : ∃ μ : ZMod 2, N % 4 = μ.val := by
    rcases F.coeff_plus N hc with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hint := F.integral_comp_fourier μ hN hmod hy
  have hbd : ∀ x : ℝ, ‖F.comp μ ((x : ℂ) + y * I) * cexp (-(2 * π * I * ((N : ℂ) * x / 4)))‖ ≤
      Real.sqrt M * (N : ℝ) ^ ((lam : ℝ) / 2 + 1 / 4) := by
    intro x
    have him : 0 < ((x : ℂ) + y * I).im := by simp [hy]
    let τ : ℍ := ⟨(x : ℂ) + y * I, him⟩
    have hτim : τ.im = y := by show ((x : ℂ) + y * I).im = y; simp
    have h1 : ‖cexp (-(2 * π * I * ((N : ℂ) * x / 4)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, h1, mul_one]
    have hP := hM τ
    unfold petNormPos at hP
    rw [hτim] at hP
    have hsq : ‖F.comp μ ((x : ℂ) + y * I)‖ ^ 2 ≤
        M * y ^ (-((lam : ℝ) + 1 / 2)) := by
      have hcomp : ‖F.comp μ ((x : ℂ) + y * I)‖ ^ 2 ≤ ‖F 0 τ‖ ^ 2 + ‖F 1 τ‖ ^ 2 := by
        rcases zmod2_cases μ with rfl | rfl
        · linarith [sq_nonneg ‖F 1 τ‖]
        · linarith [sq_nonneg ‖F 0 τ‖]
      have hyr : 0 < y ^ ((lam : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hy _
      rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ hyr]
      exact (mul_le_mul_of_nonneg_right hcomp hyr.le).trans hP
    have hsq2 : ‖F.comp μ ((x : ℂ) + y * I)‖ ≤
        Real.sqrt (M * y ^ (-((lam : ℝ) + 1 / 2))) :=
      Real.le_sqrt_of_sq_le hsq
    refine hsq2.trans_eq ?_
    rw [Real.sqrt_mul hM0]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy.le, hydef, one_div,
      Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le]
    congr 1
    ring
  have hnorm : ‖F.coeff N‖ * Real.exp (-(π / 2)) ≤
      Real.sqrt M * (N : ℝ) ^ ((lam : ℝ) / 2 + 1 / 4) := by
    have hNmul : π * (N : ℝ) * y / 2 = π / 2 := by rw [hydef]; field_simp
    have hL : ‖∫ x in (0 : ℝ)..1, F.comp μ ((x : ℂ) + y * I) *
        cexp (-(2 * π * I * ((N : ℂ) * x / 4)))‖ = ‖F.coeff N‖ * Real.exp (-(π / 2)) := by
      rw [hint, hNmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← hL]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := Real.sqrt M * (N : ℝ) ^ ((lam : ℝ) / 2 + 1 / 4))
      (fun x _ ↦ hbd x)
    simpa using hI
  calc ‖F.coeff N‖
      = ‖F.coeff N‖ * Real.exp (-(π / 2)) * Real.exp (π / 2) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.sqrt M * (N : ℝ) ^ ((lam : ℝ) / 2 + 1 / 4) * Real.exp (π / 2) :=
        mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le
    _ = Real.sqrt M * Real.exp (π / 2) * (N : ℝ) ^ ((lam : ℝ) / 2 + 1 / 4) := by ring

/-- Natural-exponent polynomial bound `‖F.coeff N‖ ≤ C · N^A` on Fourier coefficients. -/
theorem PosPlusCuspForm.exists_poly_bound_coeff {lam : ℕ} (F : PosPlusCuspForm lam) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ N : ℕ, ‖F.coeff N‖ ≤ C * (N : ℝ) ^ A := by
  obtain ⟨C, hC0, hC⟩ := F.exists_norm_coeff_le
  refine ⟨C, lam + 1, hC0, fun N ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [F.coeff_zero, norm_zero]; positivity
  refine (hC N).trans ?_
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : (lam : ℝ) / 2 + 1 / 4 ≤ ((lam + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hp := Real.rpow_le_rpow_of_exponent_le h1 hexp
  rw [Real.rpow_natCast] at hp
  exact mul_le_mul_of_nonneg_left hp hC0

/-! ## Section 3: One-dimensional level-one cusp spaces `S₁₂, S₁₆, S₁₈, S₂₀, S₂₂` -/

/-- `Δ ∈ S₁₂(SL(2, ℤ))`. -/
noncomputable abbrev deltaForm : CuspForm 𝒮ℒ 12 := CuspForm.discriminant

/-- `ΔE₄ ∈ S₁₆(SL(2, ℤ))`. -/
noncomputable def deltaE4Form : CuspForm 𝒮ℒ 16 :=
  CuspForm.discriminantEquiv.symm (ModularForm.mcast (by norm_num) E₄)

/-- `ΔE₄² ∈ S₂₀(SL(2, ℤ))`. -/
noncomputable def deltaE4SqForm : CuspForm 𝒮ℒ 20 :=
  CuspForm.discriminantEquiv.symm (ModularForm.mcast (by norm_num) (E₄.mul E₄))

theorem deltaForm_apply (z : ℍ) : deltaForm z = ModularForm.discriminant z := rfl

theorem deltaE4Form_apply (z : ℍ) :
    deltaE4Form z = ModularForm.discriminant z * E₄ z := by
  have h := CuspForm.discriminantEquiv_apply deltaE4Form z
  have heq : CuspForm.discriminantEquiv deltaE4Form = ModularForm.mcast (by norm_num) E₄ :=
    LinearEquiv.apply_symm_apply _ _
  rw [heq] at h
  have h1 : (ModularForm.mcast (by norm_num) E₄ : ModularForm 𝒮ℒ (16 - 12)) z = E₄ z := rfl
  rw [h1, eq_div_iff (discriminant_ne_zero z)] at h
  rw [← h]
  ring

theorem deltaE4SqForm_apply (z : ℍ) :
    deltaE4SqForm z = ModularForm.discriminant z * E₄ z ^ 2 := by
  have h := CuspForm.discriminantEquiv_apply deltaE4SqForm z
  have heq : CuspForm.discriminantEquiv deltaE4SqForm =
      ModularForm.mcast (by norm_num) (E₄.mul E₄) := LinearEquiv.apply_symm_apply _ _
  rw [heq] at h
  have h1 : (ModularForm.mcast (by norm_num) (E₄.mul E₄) : ModularForm 𝒮ℒ (20 - 12)) z =
      E₄ z * E₄ z := rfl
  rw [h1, eq_div_iff (discriminant_ne_zero z)] at h
  rw [← h]
  ring

private theorem qExpansion_deltaE4Form :
    qExpansion 1 deltaE4Form = qExpansion 1 CuspForm.discriminant * qExpansion 1 E₄ := by
  have hfun : (deltaE4Form : ℍ → ℂ) = ⇑CuspForm.discriminant * ⇑E₄ :=
    funext fun z ↦ by rw [deltaE4Form_apply]; rfl
  rw [hfun, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL]

private theorem qExpansion_deltaE4SqForm :
    qExpansion 1 deltaE4SqForm =
      qExpansion 1 CuspForm.discriminant * (qExpansion 1 E₄ * qExpansion 1 E₄) := by
  have hfun : (deltaE4SqForm : ℍ → ℂ) = ⇑CuspForm.discriminant * ⇑(E₄.mul E₄) :=
    funext fun z ↦ by
      rw [deltaE4SqForm_apply, Pi.mul_apply, ModularForm.coe_mul, Pi.mul_apply,
        CuspForm.coe_discriminant, sq]
  rw [hfun, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, ModularForm.coe_mul,
    ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL]

theorem coeff_deltaForm_one : (qExpansion 1 deltaForm).coeff 1 = 1 :=
  discriminant_qExpansion_coeff_one

theorem coeff_deltaE4Form_one : (qExpansion 1 deltaE4Form).coeff 1 = 1 := by
  obtain ⟨d0, d1, -, -⟩ := coeffs_discriminant
  obtain ⟨e0, -, -, -, -, -, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  rw [qExpansion_deltaE4Form, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_map, Finset.sum_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Function.Embedding.refl_apply,
    Nat.succ_eq_add_one, zero_add]
  rw [d0, d1, e0]
  norm_num

theorem coeff_deltaE4SqForm_one : (qExpansion 1 deltaE4SqForm).coeff 1 = 1 := by
  obtain ⟨d0, d1, -, -⟩ := coeffs_discriminant
  obtain ⟨e0, -, -, -, -, -, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  have h0 : (qExpansion 1 E₄ * qExpansion 1 E₄).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      e0, mul_one]
  rw [qExpansion_deltaE4SqForm, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_map, Finset.sum_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Function.Embedding.refl_apply,
    Nat.succ_eq_add_one, zero_add]
  rw [d0, d1, h0]
  norm_num

theorem im_coeff_deltaForm (j : ℕ) : ((qExpansion 1 deltaForm).coeff j).im = 0 := by
  rw [deltaForm, CuspForm.coe_discriminant,
    TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq,
    TauCeti.ModularForm.qExpansion_E₄_eq, TauCeti.ModularForm.qExpansion_E₆_eq,
    PowerSeries.coeff_smul, ← map_pow, ← map_pow, ← map_sub, PowerSeries.coeff_map, smul_eq_mul]
  simp

theorem im_coeff_deltaE4Form (j : ℕ) : ((qExpansion 1 deltaE4Form).coeff j).im = 0 := by
  rw [qExpansion_deltaE4Form, CuspForm.coe_discriminant,
    TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq,
    TauCeti.ModularForm.qExpansion_E₄_eq, TauCeti.ModularForm.qExpansion_E₆_eq,
    smul_mul_assoc, PowerSeries.coeff_smul, ← map_pow, ← map_pow, ← map_sub, ← map_mul,
    PowerSeries.coeff_map, smul_eq_mul]
  simp

theorem im_coeff_deltaE4SqForm (j : ℕ) : ((qExpansion 1 deltaE4SqForm).coeff j).im = 0 := by
  rw [qExpansion_deltaE4SqForm, CuspForm.coe_discriminant,
    TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq,
    TauCeti.ModularForm.qExpansion_E₄_eq, TauCeti.ModularForm.qExpansion_E₆_eq,
    smul_mul_assoc, PowerSeries.coeff_smul, ← map_pow, ← map_pow, ← map_sub, ← map_mul, ← map_mul,
    PowerSeries.coeff_map, smul_eq_mul]
  simp

private theorem cuspForm_ne_zero_of_coeff_one {k : ℤ} {f : CuspForm 𝒮ℒ k}
    (h1 : (qExpansion 1 f).coeff 1 ≠ 0) : f ≠ 0 := by
  intro h0
  rw [h0] at h1
  simp only [FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, _root_.map_zero] at h1
  exact h1 rfl

theorem deltaForm_ne_zero : deltaForm ≠ 0 :=
  cuspForm_ne_zero_of_coeff_one (by rw [coeff_deltaForm_one]; exact one_ne_zero)

theorem deltaE4Form_ne_zero : deltaE4Form ≠ 0 :=
  cuspForm_ne_zero_of_coeff_one (by rw [coeff_deltaE4Form_one]; exact one_ne_zero)

theorem deltaE4SqForm_ne_zero : deltaE4SqForm ≠ 0 :=
  cuspForm_ne_zero_of_coeff_one (by rw [coeff_deltaE4SqForm_one]; exact one_ne_zero)

theorem petOne_deltaForm_pos : 0 < petOne deltaForm := petOne_pos deltaForm_ne_zero

theorem petOne_deltaE4Form_pos : 0 < petOne deltaE4Form := petOne_pos deltaE4Form_ne_zero

theorem petOne_deltaE4SqForm_pos : 0 < petOne deltaE4SqForm := petOne_pos deltaE4SqForm_ne_zero

private theorem finrank_cuspForm_of_mod_rank {k : ℤ} {w : ℕ} (hkw : k - 12 = (w : ℤ))
    (hr : Module.rank ℂ (ModularForm 𝒮ℒ (w : ℤ)) = 1) :
    Module.finrank ℂ (CuspForm 𝒮ℒ k) = 1 := by
  rw [LinearEquiv.finrank_eq CuspForm.discriminantEquiv, hkw]
  exact Module.rank_eq_one_iff_finrank_eq_one.mp hr

private theorem rank_modularForm_of_dim_one (w : ℕ) (he : Even w)
    (hmod : ¬(w ≡ 2 [MOD 12])) (hdiv : w / 12 = 0) :
    Module.rank ℂ (ModularForm 𝒮ℒ (w : ℤ)) = 1 := by
  have h := ModularForm.dimension_level_one w he
  simp only [hmod, ↓reduceIte, hdiv] at h
  simpa using h

theorem finrank_cuspForm_twelve : Module.finrank ℂ (CuspForm 𝒮ℒ 12) = 1 :=
  finrank_cuspForm_of_mod_rank (w := 0) (by norm_num)
    (rank_modularForm_of_dim_one 0 ⟨0, rfl⟩ (by decide) (by decide))

theorem finrank_cuspForm_sixteen : Module.finrank ℂ (CuspForm 𝒮ℒ 16) = 1 :=
  finrank_cuspForm_of_mod_rank (w := 4) (by norm_num)
    (rank_modularForm_of_dim_one 4 ⟨2, rfl⟩ (by decide) (by decide))

theorem finrank_cuspForm_eighteen : Module.finrank ℂ (CuspForm 𝒮ℒ 18) = 1 :=
  finrank_cuspForm_of_mod_rank (w := 6) (by norm_num)
    (rank_modularForm_of_dim_one 6 ⟨3, rfl⟩ (by decide) (by decide))

theorem finrank_cuspForm_twenty : Module.finrank ℂ (CuspForm 𝒮ℒ 20) = 1 :=
  finrank_cuspForm_of_mod_rank (w := 8) (by norm_num)
    (rank_modularForm_of_dim_one 8 ⟨4, rfl⟩ (by decide) (by decide))

theorem finrank_cuspForm_twentyTwo : Module.finrank ℂ (CuspForm 𝒮ℒ 22) = 1 :=
  finrank_cuspForm_of_mod_rank (w := 10) (by norm_num)
    (rank_modularForm_of_dim_one 10 ⟨5, rfl⟩ (by decide) (by decide))

private theorem cuspForm_eq_smul_of_dim_one {k : ℤ} (f₀ : CuspForm 𝒮ℒ k)
    (hdim : Module.finrank ℂ (CuspForm 𝒮ℒ k) = 1) (h1 : (qExpansion 1 f₀).coeff 1 = 1)
    (f : CuspForm 𝒮ℒ k) : f = (qExpansion 1 f).coeff 1 • f₀ := by
  have hf₀ : f₀ ≠ 0 := cuspForm_ne_zero_of_coeff_one (by rw [h1]; exact one_ne_zero)
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' f₀ hf₀).mp hdim f
  have hc : (qExpansion 1 ⇑(c • f₀)).coeff 1 = c := by
    change (qExpansion 1 (c • ⇑f₀)).coeff 1 = c
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, h1, smul_eq_mul, mul_one]
  rw [hc]

theorem cuspForm_eq_smul_deltaForm (f : CuspForm 𝒮ℒ 12) :
    f = (qExpansion 1 f).coeff 1 • deltaForm :=
  cuspForm_eq_smul_of_dim_one deltaForm finrank_cuspForm_twelve coeff_deltaForm_one f

theorem cuspForm_eq_smul_deltaE4Form (f : CuspForm 𝒮ℒ 16) :
    f = (qExpansion 1 f).coeff 1 • deltaE4Form :=
  cuspForm_eq_smul_of_dim_one deltaE4Form finrank_cuspForm_sixteen coeff_deltaE4Form_one f

theorem cuspForm_eq_smul_deltaE4SqForm (f : CuspForm 𝒮ℒ 20) :
    f = (qExpansion 1 f).coeff 1 • deltaE4SqForm :=
  cuspForm_eq_smul_of_dim_one deltaE4SqForm finrank_cuspForm_twenty coeff_deltaE4SqForm_one f

private theorem cuspForm_eq_zero_of_dim_one_of_coeff_one {k : ℤ} (f₀ : CuspForm 𝒮ℒ k)
    (hdim : Module.finrank ℂ (CuspForm 𝒮ℒ k) = 1) (h1 : (qExpansion 1 f₀).coeff 1 = 1)
    (f : CuspForm 𝒮ℒ k) (hf1 : (qExpansion 1 f).coeff 1 = 0) : f = 0 := by
  rw [cuspForm_eq_smul_of_dim_one f₀ hdim h1 f, hf1, zero_smul]

private noncomputable def deltaE4E6Form : CuspForm 𝒮ℒ 22 :=
  CuspForm.discriminantEquiv.symm (ModularForm.mcast (by norm_num) (E₄.mul E₆))

private theorem coeff_deltaE4E6Form_one : (qExpansion 1 deltaE4E6Form).coeff 1 = 1 := by
  have hfun : (deltaE4E6Form : ℍ → ℂ) = ⇑CuspForm.discriminant * ⇑(E₄.mul E₆) := by
    funext z
    have h := CuspForm.discriminantEquiv_apply deltaE4E6Form z
    have heq : CuspForm.discriminantEquiv deltaE4E6Form =
        ModularForm.mcast (by norm_num) (E₄.mul E₆) := LinearEquiv.apply_symm_apply _ _
    rw [heq] at h
    have h1 : (ModularForm.mcast (by norm_num) (E₄.mul E₆) : ModularForm 𝒮ℒ (22 - 12)) z =
        E₄ z * E₆ z := rfl
    rw [h1, eq_div_iff (discriminant_ne_zero z)] at h
    rw [Pi.mul_apply, ModularForm.coe_mul, Pi.mul_apply, CuspForm.coe_discriminant, ← h]
    ring
  have hq : qExpansion 1 deltaE4E6Form =
      qExpansion 1 CuspForm.discriminant * (qExpansion 1 E₄ * qExpansion 1 E₆) := by
    rw [hfun, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, ModularForm.coe_mul,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL]
  obtain ⟨d0, d1, -, -⟩ := coeffs_discriminant
  obtain ⟨e0, -, -, f0, -, -, -, -⟩ := TauTrack.S55.coeffs_E₄E₆
  have h0 : (qExpansion 1 E₄ * qExpansion 1 E₆).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, e0, f0, mul_one]
  rw [hq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
    Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_map, Finset.sum_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Function.Embedding.refl_apply,
    Nat.succ_eq_add_one, zero_add]
  rw [d0, d1, h0]
  norm_num

/-! ## Section 4: Theta vector `θ`, Serre derivative `θ'`, and generators `hSix, hEight, hTenPos` -/

def convZ (a b : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), a i * b (m - i)

def convC (a b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), a i * b (m - i)

private theorem convZ_cast (a b : ℕ → ℤ) (m : ℕ) :
    (convZ a b m : ℂ) = convC (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ)) m := by
  simp [convZ, convC]

private theorem convZ_eq_powerSeries_coeff (a b : ℕ → ℤ) (m : ℕ) :
    convZ a b m = PowerSeries.coeff m (PowerSeries.mk a * PowerSeries.mk b) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, convZ]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private theorem convZ_assoc (a b c : ℕ → ℤ) (m : ℕ) :
    convZ (convZ a b) c m = convZ a (convZ b c) m := by
  have h1 : PowerSeries.mk (convZ a b) = PowerSeries.mk a * PowerSeries.mk b := by
    ext n; simp [convZ_eq_powerSeries_coeff]
  have h2 : PowerSeries.mk (convZ b c) = PowerSeries.mk b * PowerSeries.mk c := by
    ext n; simp [convZ_eq_powerSeries_coeff]
  rw [convZ_eq_powerSeries_coeff, convZ_eq_powerSeries_coeff, h1, h2, mul_assoc]

/-- Cauchy product of `Σ aᵢ e(iτ)` and `Σ bⱼ e((j + α)τ)`. -/
private theorem hasSum_convC {a b : ℕ → ℂ} {α : ℝ} {τ A B : ℂ}
    (hA : HasSum (fun i : ℕ ↦ a i * cexp (2 * π * I * i * τ)) A)
    (hB : HasSum (fun j : ℕ ↦ b j * cexp (2 * π * I * (j + α) * τ)) B) :
    HasSum (fun m : ℕ ↦ convC a b m * cexp (2 * π * I * (m + α) * τ)) (A * B) := by
  have hAn := (summable_norm_iff (E := ℂ)).mpr hA.summable
  have hBn := (summable_norm_iff (E := ℂ)).mpr hB.summable
  have hPs : Summable fun p : ℕ × ℕ ↦
      a p.1 * cexp (2 * π * I * p.1 * τ) * (b p.2 * cexp (2 * π * I * (p.2 + α) * τ)) :=
    (Summable.mul_norm hAn hBn).of_norm
  have hf := (hA.mul hB hPs).tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 + p.2)
  refine hf.congr_fun fun m ↦ ?_
  have hset : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {m} =
      (((Finset.range (m + 1)).image (fun i ↦ (i, m - i)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext ⟨i, j⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image, Finset.coe_range,
      Set.mem_image, Set.mem_Iio, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨i, by omega, rfl, by omega⟩
    · rintro ⟨k, hk, rfl, rfl⟩; omega
  rw [hset, Finset.tsum_subtype' _ fun p : ℕ × ℕ ↦
      a p.1 * cexp (2 * π * I * p.1 * τ) * (b p.2 * cexp (2 * π * I * (p.2 + α) * τ)),
    Finset.sum_image (fun x _ y _ h ↦ (Prod.mk.inj h).1), convC, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : ((m - i : ℕ) : ℂ) = (m : ℂ) - (i : ℂ) := Nat.cast_sub him
  dsimp only
  symm
  calc a i * cexp (2 * π * I * i * τ) *
          (b (m - i) * cexp (2 * π * I * (((m - i : ℕ) : ℂ) + α) * τ))
      = a i * b (m - i) * (cexp (2 * π * I * i * τ) *
          cexp (2 * π * I * (((m - i : ℕ) : ℂ) + α) * τ)) := by ring
    _ = a i * b (m - i) * cexp (2 * π * I * (m + α) * τ) := by
        rw [← Complex.exp_add, hsub]
        congr 2; ring

/-- Termwise derivative of `f(τ) = Σ_{m : ℕ} b m · e((m + α)τ)` on `ℍ` (`α ≥ 0`). -/
private theorem hasDerivAt_qNat {b : ℕ → ℂ} {f : ℂ → ℂ} {α : ℝ} (hα : 0 ≤ α)
    (hf : ∀ τ : ℂ, 0 < τ.im → HasSum (fun m : ℕ ↦ b m * cexp (2 * π * I * (m + α) * τ)) (f τ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt f
      (∑' m : ℕ, b m * (2 * π * I * (m + α)) * cexp (2 * π * I * (m + α) * τ)) τ ∧
    Summable fun m : ℕ ↦ b m * (2 * π * I * (m + α)) * cexp (2 * π * I * (m + α) * τ) := by
  set W : ℕ → ℂ := fun m ↦ 2 * π * I * (m + α) with hWdef
  have hhalf : 0 < ((τ.im / 2 : ℝ) * I : ℂ).im := by simp; linarith
  have hs := summable_norm_iff.mpr (hf _ hhalf).summable
  have key : Summable fun m : ℕ ↦ ‖b m‖ * Real.exp ((W m * τ).re + τ.im / 2 * ‖W m‖) := by
    refine hs.congr fun m ↦ ?_
    rw [norm_mul, Complex.norm_exp]
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) + α := by positivity
    have hW : ‖W m‖ = 2 * π * (m + α) := by
      simp only [hWdef]
      have hcast : ((m : ℂ) + (α : ℂ)) = (((m : ℝ) + α : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, abs_of_nonneg hnonneg]
      ring
    have hre1 : (W m * τ).re = -(2 * π * (m + α) * τ.im) := by
      simp only [hWdef]
      simp [Complex.mul_re, Complex.mul_im]
    have hre2 : (2 * π * I * ((m : ℂ) + (α : ℂ)) * ((τ.im / 2 : ℝ) * I)).re =
        -(2 * π * (m + α) * (τ.im / 2)) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hW, hre1, hre2]
    congr 2; ring
  obtain ⟨hd, hsd⟩ := hasDerivAt_tsum_exp_local (R := τ.im / 2) (by linarith) key
  have hev : f =ᶠ[𝓝 τ] fun t ↦ ∑' m : ℕ, b m * cexp (W m * t) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show τ ∈ {t : ℂ | 0 < t.im} from hτ)] with t ht
    exact (hf t ht).tsum_eq.symm
  exact ⟨hd.congr_of_eventuallyEq hev, hsd⟩

/-! ### Integer coefficients of `E₂`, `E₄`, `E₆`, and `θ = thetaVec 1 0` -/

def e2Z (m : ℕ) : ℤ := if m = 0 then 1 else -24 * (σ 1 m : ℤ)

def e4Z (m : ℕ) : ℤ := if m = 0 then 1 else 240 * (σ 3 m : ℤ)

def e6Z (m : ℕ) : ℤ := if m = 0 then 1 else -504 * (σ 5 m : ℤ)

def theta0Z (m : ℕ) : ℤ := if m = 0 then 1 else if m.sqrt ^ 2 = m then 2 else 0

def theta1Z (m : ℕ) : ℤ := if (4 * m + 1).sqrt ^ 2 = 4 * m + 1 then 2 else 0

private theorem e2Z_cast (m : ℕ) : (e2Z m : ℂ) = S56.cE2 m := by
  unfold e2Z S56.cE2
  split_ifs <;> push_cast <;> rfl

private theorem e4Z_cast (m : ℕ) : (e4Z m : ℂ) = e4Coef m := by
  rw [e4Coef, TauCeti.ModularForm.qExpansion_E₄_eq, PowerSeries.coeff_map]
  have h : PowerSeries.coeff m ((1 : PowerSeries ℤ) + 240 * TauCeti.divisorSumSeries 3) =
      e4Z m := by
    simp only [map_add, PowerSeries.coeff_one, ← map_ofNat PowerSeries.C 240,
      PowerSeries.coeff_C_mul, TauCeti.coeff_divisorSumSeries]
    unfold e4Z
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [ArithmeticFunction.map_zero]
    · simp [hm.ne']
  rw [h]; simp

private theorem e6Z_cast (m : ℕ) : (e6Z m : ℂ) = (qExpansion 1 E₆).coeff m := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map]
  have h : PowerSeries.coeff m ((1 : PowerSeries ℤ) - 504 * TauCeti.divisorSumSeries 5) =
      e6Z m := by
    simp only [map_sub, PowerSeries.coeff_one, ← map_ofNat PowerSeries.C 504,
      PowerSeries.coeff_C_mul, TauCeti.coeff_divisorSumSeries]
    unfold e6Z
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [ArithmeticFunction.map_zero]
    · simp [hm.ne']
  rw [h]; simp

private theorem hasSum_E2c' {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ (e2Z m : ℂ) * cexp (2 * π * I * m * τ)) (E2c τ) := by
  convert hasSum_E2c hτ using 1
  funext m
  rw [e2Z_cast]
  congr 2; ring

private theorem hasSum_e4C' {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ (e4Z m : ℂ) * cexp (2 * π * I * m * τ)) (e4C τ) := by
  convert hasSum_e4C hτ using 1
  funext m
  rw [e4Z_cast]
  congr 2; ring

private theorem hasSum_e6C' {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ (e6Z m : ℂ) * cexp (2 * π * I * m * τ)) (e6C τ) := by
  rw [e6C_of_im_pos hτ]
  convert ModularForm.hasSum_qExpansion E₆ (h := 1) one_pos one_mem_strictPeriods_SL ⟨τ, hτ⟩
    using 2 with m
  rw [e6Z_cast, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 2
  push_cast; ring

private theorem e4C_S {τ : ℂ} (hτ : 0 < τ.im) : e4C (-1 / τ) = τ ^ 4 * e4C τ := by
  have h := e4C_modular 0 (-1) 1 0 (by norm_num) hτ
  simpa using h

private theorem e6C_S {τ : ℂ} (hτ : 0 < τ.im) : e6C (-1 / τ) = τ ^ 6 * e6C τ := by
  set τh : ℍ := ⟨τ, hτ⟩
  have hγ : Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨ModularGroup.S, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn' E₆ hγ τh
  have hS : ((ModularGroup.S • τh : ℍ) : ℂ) = -1 / τ := by
    rw [TauTrack.Braiding.Metaplectic.coe_S_smul]; ring
  rw [e6C_of_im_pos (im_neg_inv_pos hτ), e6C_of_im_pos hτ]
  have hmk : (⟨-1 / τ, im_neg_inv_pos hτ⟩ : ℍ) = ModularGroup.S • τh :=
    UpperHalfPlane.ext hS.symm
  rw [hmk]
  change E₆ ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) • τh) = _
  rw [h]
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, ModularGroup.S, τh]

/-- The theta-null components `θ_μ(τ) = thetaIndex 1 μ.val τ 0` on `ℂ`. -/
noncomputable def thetaC (μ : ZMod 2) (τ : ℂ) : ℂ := thetaIndex 1 μ.val τ 0

private theorem thetaC_S {τ : ℂ} (hτ : 0 < τ.im) (μ : ZMod 2) :
    thetaC μ (-1 / τ) =
      halfPow τ * ((1 - I) / 2) * (thetaC 0 τ + (if μ = 0 then 1 else -1) * thetaC 1 τ) := by
  set τh : ℍ := ⟨τ, hτ⟩
  have h := rep_apply_eq_of_mslash (mslash_thetaVec_zero (N := 1) s) τh
  rw [mAut_s, toSL_s, pow_one] at h
  have hh : halfPow τ ≠ 0 := halfPow_ne_zero hτ
  have h2 : thetaVec 1 0 (ModularGroup.S • τh) =
      halfPow τ • (posRep 1 s : Module.End ℂ (posModule 1 → ℂ)) (thetaVec 1 0 τh) := by
    rw [h, smul_smul, mul_inv_cancel₀ hh, one_smul]
  have hμ := congrFun h2 μ
  rw [Pi.smul_apply, smul_eq_mul, posRep_one_s_apply] at hμ
  have hS : ((ModularGroup.S • τh : ℍ) : ℂ) = -1 / τ := by
    rw [TauTrack.Braiding.Metaplectic.coe_S_smul]; ring
  have hL : thetaVec 1 0 (ModularGroup.S • τh) μ = thetaC μ (-1 / τ) := by
    change thetaIndex 1 μ.val ((ModularGroup.S • τh : ℍ) : ℂ) 0 = _
    rw [hS]; rfl
  rw [hL] at hμ
  change thetaC μ (-1 / τ) = halfPow τ * (((1 - I) / 2) *
    (thetaC 0 τ + (if μ = 0 then 1 else -1) * thetaC 1 τ)) at hμ
  rw [hμ]
  ring

private theorem hasSum_thetaC_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ (theta0Z m : ℂ) * cexp (2 * π * I * m * τ)) (thetaC 0 τ) := by
  have h := hasSum_thetaIndex 1 0 hτ 0
  have hterm : ∀ s : ℤ, thetaIndexTerm 1 (0 + 2 * ((1 : ℕ) : ℤ) * s) τ 0 =
      cexp (2 * π * I * ((s.natAbs ^ 2 : ℕ) : ℂ) * τ) := by
    intro s
    unfold thetaIndexTerm
    have hs : ((s : ℂ) ^ 2) = ((s.natAbs : ℂ) ^ 2) := by
      have hZ : (s : ℤ) ^ 2 = ((s.natAbs : ℤ) ^ 2) := (Int.natAbs_sq s).symm
      have hC := congrArg (Int.cast (R := ℂ)) hZ
      simpa only [Int.cast_pow, Int.cast_natCast] using hC
    congr 1
    push_cast
    rw [← hs]
    ring
  simp_rw [hterm] at h
  have hf := h.tsum_fiberwise (fun s : ℤ ↦ s.natAbs ^ 2)
  refine hf.congr_fun fun m ↦ ?_
  unfold theta0Z
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [↓reduceIte, Int.cast_one, one_mul]
    have hset : (fun s : ℤ ↦ s.natAbs ^ 2) ⁻¹' {0} = ({0} : Finset ℤ) := by
      ext s; simp
    rw [hset, Finset.tsum_subtype' _ fun s : ℤ ↦ cexp (2 * π * I * ((s.natAbs ^ 2 : ℕ) : ℂ) * τ)]
    simp
  · simp only [hm.ne', ↓reduceIte]
    by_cases hsq : m.sqrt ^ 2 = m
    · simp only [hsq, ↓reduceIte]
      have hkpos : 0 < m.sqrt := by
        by_contra h0
        have : m.sqrt = 0 := by omega
        rw [this] at hsq; omega
      have hne : (m.sqrt : ℤ) ≠ -(m.sqrt : ℤ) := by omega
      have hset : (fun s : ℤ ↦ s.natAbs ^ 2) ⁻¹' {m} =
          ({(m.sqrt : ℤ), -(m.sqrt : ℤ)} : Finset ℤ) := by
        ext s
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hs
          have hna : s.natAbs = m.sqrt := by rw [← hs, Nat.sqrt_eq']
          rcases Int.natAbs_eq s with h1 | h1
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · rintro (rfl | rfl)
          · simpa using hsq
          · simpa using hsq
      rw [hset, Finset.tsum_subtype' _ fun s : ℤ ↦
          cexp (2 * π * I * ((s.natAbs ^ 2 : ℕ) : ℂ) * τ),
        Finset.sum_pair hne]
      have hna1 : ((m.sqrt : ℤ).natAbs ^ 2 : ℕ) = m := by simpa using hsq
      have hna2 : ((-(m.sqrt : ℤ)).natAbs ^ 2 : ℕ) = m := by simpa using hsq
      rw [hna1, hna2]
      push_cast; ring
    · simp only [hsq, ↓reduceIte]
      have hemp : (fun s : ℤ ↦ s.natAbs ^ 2) ⁻¹' {m} = (∅ : Finset ℤ) := by
        ext s
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_empty,
          Set.mem_empty_iff_false, iff_false]
        intro hs
        have hna : m.sqrt = s.natAbs := by rw [← hs, Nat.sqrt_eq']
        exact hsq (by rw [hna, hs])
      rw [hemp, Finset.tsum_subtype' _ fun s : ℤ ↦
          cexp (2 * π * I * ((s.natAbs ^ 2 : ℕ) : ℂ) * τ)]
      simp

private theorem hasSum_thetaC_one {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ (theta1Z m : ℂ) * cexp (2 * π * I * (m + 1 / 4) * τ)) (thetaC 1 τ) := by
  have h := hasSum_thetaIndex 1 1 hτ 0
  have hnn : ∀ s : ℤ, 0 ≤ s * (s + 1) := fun s ↦ by
    rcases le_or_gt 0 s with hs | hs
    · positivity
    · have : s + 1 ≤ 0 := by omega
      nlinarith
  have hterm : ∀ s : ℤ, thetaIndexTerm 1 (1 + 2 * ((1 : ℕ) : ℤ) * s) τ 0 =
      cexp (2 * π * I * (((s * (s + 1)).toNat : ℂ) + 1 / 4) * τ) := by
    intro s
    unfold thetaIndexTerm
    have heq : (4 * ((s * (s + 1)).toNat : ℤ) + 1 : ℤ) = (1 + 2 * s) ^ 2 := by
      have := Int.toNat_of_nonneg (hnn s)
      linarith
    have heqC : (4 * ((s * (s + 1)).toNat : ℂ) + 1) = (1 + 2 * (s : ℂ)) ^ 2 := by
      exact_mod_cast heq
    congr 1
    push_cast
    linear_combination (2 * π * I * τ / 4) * (-heqC)
  simp_rw [hterm] at h
  have hf := h.tsum_fiberwise (fun s : ℤ ↦ (s * (s + 1)).toNat)
  refine hf.congr_fun fun m ↦ ?_
  unfold theta1Z
  by_cases hsq : (4 * m + 1).sqrt ^ 2 = 4 * m + 1
  · simp only [hsq, ↓reduceIte]
    set k := (4 * m + 1).sqrt
    have hodd : k % 2 = 1 := by
      by_contra hev
      have h0 : k % 2 = 0 := by omega
      have h4 : (k ^ 2) % 4 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
        rw [ht]; ring_nf; omega
      rw [hsq] at h4; omega
    set a : ℕ := k / 2
    have hk : k = 2 * a + 1 := by omega
    have hne : (a : ℤ) ≠ -(a : ℤ) - 1 := by omega
    have hma : a * (a + 1) = m := by nlinarith [hsq, hk]
    have hset : (fun s : ℤ ↦ (s * (s + 1)).toNat) ⁻¹' {m} =
        ({(a : ℤ), -(a : ℤ) - 1} : Finset ℤ) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hs
        have h1 : s * (s + 1) = (m : ℤ) := by
          have := Int.toNat_of_nonneg (hnn s); omega
        have h2 : (2 * s + 1) ^ 2 = (2 * (a : ℤ) + 1) ^ 2 := by
          have hmaZ : (a : ℤ) * ((a : ℤ) + 1) = (m : ℤ) := by exact_mod_cast hma
          linarith
        have h3 : (2 * s + 1 - (2 * (a : ℤ) + 1)) * (2 * s + 1 + (2 * (a : ℤ) + 1)) = 0 := by
          linarith
        rcases mul_eq_zero.mp h3 with hL | hR
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · rintro (rfl | rfl)
        · have : ((a : ℤ) * ((a : ℤ) + 1)).toNat = a * (a + 1) := by
            exact_mod_cast Int.toNat_natCast (a * (a + 1))
          rw [this, hma]
        · have e : (-(a : ℤ) - 1) * (-(a : ℤ) - 1 + 1) = ((a * (a + 1) : ℕ) : ℤ) := by
            push_cast; ring
          rw [e, Int.toNat_natCast, hma]
    rw [hset, Finset.tsum_subtype' _ fun s : ℤ ↦
        cexp (2 * π * I * (((s * (s + 1)).toNat : ℂ) + 1 / 4) * τ),
      Finset.sum_pair hne]
    have h1 : ((a : ℤ) * ((a : ℤ) + 1)).toNat = m := by
      have : ((a : ℤ) * ((a : ℤ) + 1)) = ((a * (a + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast, hma]
    have h2 : ((-(a : ℤ) - 1) * (-(a : ℤ) - 1 + 1)).toNat = m := by
      have : (-(a : ℤ) - 1) * (-(a : ℤ) - 1 + 1) = ((a * (a + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast, hma]
    rw [h1, h2]
    push_cast; ring
  · simp only [hsq, ↓reduceIte]
    have hemp : (fun s : ℤ ↦ (s * (s + 1)).toNat) ⁻¹' {m} = (∅ : Finset ℤ) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_empty,
        Set.mem_empty_iff_false, iff_false]
      intro hs
      have h1 : s * (s + 1) = (m : ℤ) := by
        have := Int.toNat_of_nonneg (hnn s); omega
      have h2 : (2 * s + 1) ^ 2 = (4 * (m : ℤ) + 1) := by linarith
      have h3 : (2 * s + 1).natAbs ^ 2 = 4 * m + 1 := by
        zify; rw [sq_abs]; exact h2
      have h4 : (4 * m + 1).sqrt = (2 * s + 1).natAbs := by rw [← h3, Nat.sqrt_eq']
      exact hsq (by rw [h4, h3])
    rw [hemp, Finset.tsum_subtype' _ fun s : ℤ ↦
        cexp (2 * π * I * (((s * (s + 1)).toNat : ℂ) + 1 / 4) * τ)]
    simp

private theorem ofReal_quarter : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; rfl

/-- The weight-`5/2` Serre derivative `θ' = 24 · ϑ_{1/2} θ` of `θ = thetaVec 1 0`. -/
noncomputable def thetaDeriv (μ : ZMod 2) (τ : ℂ) : ℂ :=
  24 * serreC (1 / 2) (thetaC μ) τ

def thetaDeriv0Z (m : ℕ) : ℤ :=
  24 * (m : ℤ) * theta0Z m - convZ e2Z theta0Z m

def thetaDeriv1Z (m : ℕ) : ℤ :=
  6 * (4 * (m : ℤ) + 1) * theta1Z m - convZ e2Z theta1Z m

private theorem differentiableAt_thetaC (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (thetaC μ) τ := by
  rcases zmod2_cases μ with rfl | rfl
  · exact (hasDerivAt_qNat (α := 0) le_rfl (fun t ht ↦ by simpa using hasSum_thetaC_zero ht)
      hτ).1.differentiableAt
  · exact (hasDerivAt_qNat (α := 1 / 4) (by norm_num) (fun t ht ↦ by
      simpa only [ofReal_quarter] using hasSum_thetaC_one ht) hτ).1.differentiableAt

private theorem thetaDeriv_S {τ : ℂ} (hτ : 0 < τ.im) (μ : ZMod 2) :
    thetaDeriv μ (-1 / τ) =
      τ ^ 2 * halfPow τ * ((1 - I) / 2) *
        (thetaDeriv 0 τ + (if μ = 0 then 1 else -1) * thetaDeriv 1 τ) := by
  let M : ZMod 2 → ZMod 2 → ℂ := fun a b ↦ ((1 - I) / 2) * (if a = 1 ∧ b = 1 then -1 else 1)
  have hMsum : ∀ (f : ZMod 2 → ℂ) (a : ZMod 2),
      ∑ b : ZMod 2, M a b * f b = ((1 - I) / 2) * (f 0 + (if a = 0 then 1 else -1) * f 1) := by
    intro f a
    change ∑ b : Fin 2, M a b * f b = _
    rw [Fin.sum_univ_two]
    change M a 0 * f 0 + M a 1 * f 1 = _
    rcases zmod2_cases a with rfl | rfl
    · simp [M, show (0 : ZMod 2) ≠ 1 by decide]; ring
    · simp [M, show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide]; ring
  have hS := serreC_S (h := thetaC) (j := halfPow) M (w := 1 / 2)
    (fun a t ht ↦ differentiableAt_thetaC a ht)
    (fun t ht ↦ hasDerivAt_halfPow ht)
    (fun t ht a ↦ by rw [hMsum, thetaC_S ht a]; ring) hτ μ
  rw [hMsum] at hS
  unfold thetaDeriv
  rw [hS]
  ring

private theorem hasSum_thetaDeriv_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ (thetaDeriv0Z m : ℂ) * cexp (2 * π * I * m * τ)) (thetaDeriv 0 τ) := by
  obtain ⟨hd, hsd⟩ := hasDerivAt_qNat (α := 0) le_rfl
    (fun t ht ↦ by simpa using hasSum_thetaC_zero ht) hτ
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : HasSum (fun m : ℕ ↦ ((24 * (m : ℤ) * theta0Z m : ℤ) : ℂ) * cexp (2 * π * I * m * τ))
      (24 * ((2 * π * I)⁻¹ * deriv (thetaC 0) τ)) := by
    rw [hd.deriv]
    convert (hsd.hasSum.mul_left (24 * (2 * π * I)⁻¹)) using 1
    · funext m
      simp only [Complex.ofReal_zero, add_zero]
      push_cast
      field_simp [hπ]
    · ring
  have h2 := hasSum_convC (α := 0) (hasSum_E2c' hτ) (by simpa using hasSum_thetaC_zero hτ)
  convert h1.sub h2 using 1
  · funext m
    rw [thetaDeriv0Z, Int.cast_sub, convZ_cast, sub_mul]
    simp
  · unfold thetaDeriv serreC
    ring

private theorem hasSum_thetaDeriv_one {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ (thetaDeriv1Z m : ℂ) * cexp (2 * π * I * (m + 1 / 4) * τ))
      (thetaDeriv 1 τ) := by
  obtain ⟨hd, hsd⟩ := hasDerivAt_qNat (α := 1 / 4) (by norm_num)
    (fun t ht ↦ by simpa only [ofReal_quarter] using hasSum_thetaC_one ht) hτ
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : HasSum (fun m : ℕ ↦ ((6 * (4 * (m : ℤ) + 1) * theta1Z m : ℤ) : ℂ) *
        cexp (2 * π * I * (m + 1 / 4) * τ))
      (24 * ((2 * π * I)⁻¹ * deriv (thetaC 1) τ)) := by
    rw [hd.deriv]
    convert (hsd.hasSum.mul_left (24 * (2 * π * I)⁻¹)) using 1
    · funext m
      simp only [ofReal_quarter]
      push_cast
      field_simp [hπ]
      ring
    · ring
  have h2 := hasSum_convC (α := 1 / 4) (hasSum_E2c' hτ)
    (by simpa only [ofReal_quarter] using hasSum_thetaC_one hτ)
  convert h1.sub h2 using 1
  · funext m
    rw [thetaDeriv1Z, Int.cast_sub, convZ_cast, sub_mul]
    simp only [ofReal_quarter]
  · unfold thetaDeriv serreC
    ring

/-! ### Generic builder `posPlusOfHasSum` and multiplication by `E₄` -/

noncomputable def posPlusOfHasSum (lam : ℕ) (c : ℕ → ℂ) (hc0 : c 0 = 0)
    (hcplus : ∀ N : ℕ, c N ≠ 0 → N % 4 = 0 ∨ N % 4 = 1) (f : ZMod 2 → ℂ → ℂ)
    (hf0 : ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun m : ℕ ↦ c (4 * m) * cexp (2 * π * I * m * τ)) (f 0 τ))
    (hf1 : ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun m : ℕ ↦ c (4 * m + 1) * cexp (2 * π * I * (m + 1 / 4) * τ)) (f 1 τ))
    (hfS : ∀ τ : ℂ, 0 < τ.im → ∀ μ : ZMod 2,
      f μ (-1 / τ) = halfPow τ ^ (2 * lam + 1) * ((1 - I) / 2) *
        (f 0 τ + (if μ = 0 then 1 else -1) * f 1 τ)) :
    PosPlusCuspForm lam :=
  have hqs : ∀ y : ℝ, 0 < y → Summable fun N : ℕ ↦ ‖c N‖ * Real.exp (-(2 * π * N * y)) := by
    intro y hy
    have h4y : 0 < ((4 * y : ℝ) * I : ℂ).im := by simp; positivity
    have hs0 := summable_norm_iff.mpr (hf0 _ h4y).summable
    have hs1 := summable_norm_iff.mpr (hf1 _ h4y).summable
    have h0' : Summable fun N : ℕ ↦
        if N % 4 = 0 then ‖c N‖ * Real.exp (-(2 * π * N * y)) else 0 := by
      have hinj : Function.Injective (fun m : ℕ ↦ 4 * m) := fun a b hab ↦ by
        simp only at hab; omega
      refine (hinj.summable_iff fun N hN ↦ ?_).mp ?_
      · have hne : N % 4 ≠ 0 := fun h ↦ hN ⟨N / 4, by simp only; omega⟩
        simp [hne]
      · refine hs0.congr fun m ↦ ?_
        simp only [Function.comp_apply, Nat.mul_mod_right, ↓reduceIte, norm_mul, Complex.norm_exp]
        congr 2
        simp [Complex.mul_re, Complex.mul_im]
        ring
    have h1' : Summable fun N : ℕ ↦
        if N % 4 = 1 then ‖c N‖ * Real.exp (-(2 * π * N * y)) else 0 := by
      have hinj : Function.Injective (fun m : ℕ ↦ 4 * m + 1) := fun a b hab ↦ by
        simp only at hab; omega
      refine (hinj.summable_iff fun N hN ↦ ?_).mp ?_
      · have hne : N % 4 ≠ 1 := fun h ↦ hN ⟨N / 4, by simp only; omega⟩
        simp [hne]
      · refine hs1.congr fun m ↦ ?_
        have hmod : (4 * m + 1) % 4 = 1 := by omega
        simp only [Function.comp_apply, hmod, ↓reduceIte, norm_mul, Complex.norm_exp]
        congr 2
        simp [Complex.mul_re, Complex.mul_im]
        ring
    refine (h0'.add h1').congr fun N ↦ ?_
    by_cases hcN : c N = 0
    · simp [hcN]
    · rcases hcplus N hcN with h | h <;> simp [h]
  have hcomp : ∀ τ : ℂ, 0 < τ.im → ∀ μ : ZMod 2, posComp c μ τ = f μ τ := by
    intro τ hτ μ
    rcases zmod2_cases μ with rfl | rfl
    · exact (PosPlusCuspForm.hasSum_posComp_zero hc0 hqs hτ).unique (hf0 τ hτ)
    · exact (PosPlusCuspForm.hasSum_posComp_one hqs hτ).unique (hf1 τ hτ)
  { coeff := c
    coeff_zero := hc0
    coeff_plus := hcplus
    qsummable := hqs
    sLaw := fun τ hτ μ ↦ by
      rw [hcomp (-1 / τ) (im_neg_inv_pos hτ) μ, hcomp τ hτ 0, hcomp τ hτ 1]
      exact hfS τ hτ μ }

private theorem posPlusOfHasSum_comp {lam : ℕ} {c : ℕ → ℂ} {hc0 : c 0 = 0}
    {hcplus : ∀ N : ℕ, c N ≠ 0 → N % 4 = 0 ∨ N % 4 = 1} {f : ZMod 2 → ℂ → ℂ}
    {hf0 : ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun m : ℕ ↦ c (4 * m) * cexp (2 * π * I * m * τ)) (f 0 τ)}
    {hf1 : ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun m : ℕ ↦ c (4 * m + 1) * cexp (2 * π * I * (m + 1 / 4) * τ)) (f 1 τ)}
    {hfS : ∀ τ : ℂ, 0 < τ.im → ∀ μ : ZMod 2,
      f μ (-1 / τ) = halfPow τ ^ (2 * lam + 1) * ((1 - I) / 2) *
        (f 0 τ + (if μ = 0 then 1 else -1) * f 1 τ)}
    (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    (posPlusOfHasSum lam c hc0 hcplus f hf0 hf1 hfS).comp μ τ = f μ τ := by
  set F := posPlusOfHasSum lam c hc0 hcplus f hf0 hf1 hfS
  rcases zmod2_cases μ with rfl | rfl
  · exact (F.hasSum_hMu0_complex hτ).unique (hf0 τ hτ)
  · exact (F.hasSum_hMu1_complex hτ).unique (hf1 τ hτ)

/-- Multiplication by `E₄` raises the weight parameter `lam ↦ lam + 4` on `PosPlusCuspForm`. -/
noncomputable def mulE4 {lam : ℕ} (F : PosPlusCuspForm lam) : PosPlusCuspForm (lam + 4) :=
  posPlusOfHasSum (lam + 4)
    (fun N ↦ if N % 4 = 0 then convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ F.coeff (4 * j)) (N / 4)
      else if N % 4 = 1 then convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ F.coeff (4 * j + 1)) (N / 4)
      else 0)
    (by simp [convC, F.coeff_zero])
    (fun N hN ↦ by
      by_contra h
      push Not at h
      simp [h.1, h.2] at hN)
    (fun μ τ ↦ e4C τ * F.comp μ τ)
    (fun τ hτ ↦ by
      have h := hasSum_convC (α := 0) (hasSum_e4C' hτ) (by simpa using F.hasSum_hMu0_complex hτ)
      refine h.congr_fun fun m ↦ ?_
      simp [Nat.mul_mod_right, Nat.mul_div_right _ four_pos])
    (fun τ hτ ↦ by
      have h := hasSum_convC (α := 1 / 4) (hasSum_e4C' hτ)
        (by simpa only [ofReal_quarter] using F.hasSum_hMu1_complex hτ)
      refine h.congr_fun fun m ↦ ?_
      have hmod : (4 * m + 1) % 4 = 1 := by omega
      have hdiv : (4 * m + 1) / 4 = m := by omega
      simp only [hmod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hdiv, ofReal_quarter])
    (fun τ hτ μ ↦ by
      unfold PosPlusCuspForm.comp
      rw [e4C_S hτ, F.sLaw τ hτ μ]
      have hpow : τ ^ 4 * halfPow τ ^ (2 * lam + 1) = halfPow τ ^ (2 * (lam + 4) + 1) := by
        rw [halfPow_pow_two_mul_add_one, halfPow_pow_two_mul_add_one, pow_add]; ring
      rw [← hpow]
      ring)

theorem mulE4_comp {lam : ℕ} (F : PosPlusCuspForm lam) (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    (mulE4 F).comp μ τ = e4C τ * F.comp μ τ :=
  posPlusOfHasSum_comp μ hτ

/-! ### Divisibility by 12 and explicit integer generators `hSix`, `hEight`, `hTenPos` -/

private def isOneMod12 (a : ℕ → ℤ) : Prop :=
  ∀ m : ℕ, (12 : ℤ) ∣ a m - (if m = 0 then 1 else 0)

private theorem isOneMod12_e2Z : isOneMod12 e2Z := by
  intro m; unfold e2Z
  split_ifs
  · simp
  · exact ⟨-2 * (σ 1 m : ℤ), by ring⟩

private theorem isOneMod12_e4Z : isOneMod12 e4Z := by
  intro m; unfold e4Z
  split_ifs
  · simp
  · exact ⟨20 * (σ 3 m : ℤ), by ring⟩

private theorem isOneMod12_e6Z : isOneMod12 e6Z := by
  intro m; unfold e6Z
  split_ifs
  · simp
  · exact ⟨-42 * (σ 5 m : ℤ), by ring⟩

private theorem isOneMod12_convZ {a b : ℕ → ℤ} (ha : isOneMod12 a) (hb : isOneMod12 b) :
    isOneMod12 (convZ a b) := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [convZ, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ↓reduceIte]
    have ha0 : (12 : ℤ) ∣ a 0 - 1 := by simpa using ha 0
    have hb0 : (12 : ℤ) ∣ b 0 - 1 := by simpa using hb 0
    have e : a 0 * b 0 - 1 = (a 0 - 1) * b 0 + (b 0 - 1) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left ha0 _) hb0
  · simp only [hm.ne', ↓reduceIte, sub_zero, convZ]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hbm : (12 : ℤ) ∣ b m := by simpa [hm.ne'] using hb m
      simpa using dvd_mul_of_dvd_right hbm (a 0)
    · have hai : (12 : ℤ) ∣ a i := by simpa [hi0.ne'] using ha i
      exact dvd_mul_of_dvd_left hai _

private theorem dvd_twelve_sub_of_isOneMod12 {a b : ℕ → ℤ} (ha : isOneMod12 a) (hb : isOneMod12 b)
    (m : ℕ) : (12 : ℤ) ∣ a m - b m := by
  have h := dvd_sub (ha m) (hb m)
  rwa [show (a m - if m = 0 then 1 else 0) - (b m - if m = 0 then 1 else 0) = a m - b m by ring]
    at h

private theorem two_dvd_theta1Z (m : ℕ) : (2 : ℤ) ∣ theta1Z m := by
  unfold theta1Z; split_ifs <;> norm_num

def hSixNum0Z (m : ℕ) : ℤ := convZ e6Z theta0Z m + convZ e4Z thetaDeriv0Z m

def hSixNum1Z (m : ℕ) : ℤ := convZ e6Z theta1Z m + convZ e4Z thetaDeriv1Z m

def hEightNum0Z (m : ℕ) : ℤ :=
  convZ (convZ e4Z e4Z) theta0Z m + convZ e6Z thetaDeriv0Z m

def hEightNum1Z (m : ℕ) : ℤ :=
  convZ (convZ e4Z e4Z) theta1Z m + convZ e6Z thetaDeriv1Z m

private theorem dvd_twelve_num0 {a b : ℕ → ℤ} (ha : isOneMod12 a) (hb : isOneMod12 b) (m : ℕ) :
    (12 : ℤ) ∣ convZ a theta0Z m + convZ b thetaDeriv0Z m := by
  have hsplit : convZ b thetaDeriv0Z m =
      convZ b (fun j ↦ 24 * (j : ℤ) * theta0Z j) m - convZ b (convZ e2Z theta0Z) m := by
    simp only [convZ, thetaDeriv0Z, mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, ← convZ_assoc]
  have h1 : convZ a theta0Z m - convZ (convZ b e2Z) theta0Z m =
      convZ (fun i ↦ a i - convZ b e2Z i) theta0Z m := by
    simp only [convZ, sub_mul, Finset.sum_sub_distrib]
  rw [show convZ a theta0Z m + (convZ b (fun j ↦ 24 * (j : ℤ) * theta0Z j) m -
      convZ (convZ b e2Z) theta0Z m) =
      (convZ a theta0Z m - convZ (convZ b e2Z) theta0Z m) +
      convZ b (fun j ↦ 24 * (j : ℤ) * theta0Z j) m by ring, h1]
  refine dvd_add ?_ ?_
  · refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left
      (dvd_twelve_sub_of_isOneMod12 ha (isOneMod12_convZ hb isOneMod12_e2Z) i) _
  · refine Finset.dvd_sum fun i _ ↦ ?_
    exact ⟨b i * (2 * ((m - i : ℕ) : ℤ) * theta0Z (m - i)), by ring⟩

private theorem dvd_twelve_num1 {a b : ℕ → ℤ} (ha : isOneMod12 a) (hb : isOneMod12 b) (m : ℕ) :
    (12 : ℤ) ∣ convZ a theta1Z m + convZ b thetaDeriv1Z m := by
  have hsplit : convZ b thetaDeriv1Z m =
      convZ b (fun j ↦ 6 * (4 * (j : ℤ) + 1) * theta1Z j) m - convZ b (convZ e2Z theta1Z) m := by
    simp only [convZ, thetaDeriv1Z, mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, ← convZ_assoc]
  have h1 : convZ a theta1Z m - convZ (convZ b e2Z) theta1Z m =
      convZ (fun i ↦ a i - convZ b e2Z i) theta1Z m := by
    simp only [convZ, sub_mul, Finset.sum_sub_distrib]
  rw [show convZ a theta1Z m + (convZ b (fun j ↦ 6 * (4 * (j : ℤ) + 1) * theta1Z j) m -
      convZ (convZ b e2Z) theta1Z m) =
      (convZ a theta1Z m - convZ (convZ b e2Z) theta1Z m) +
      convZ b (fun j ↦ 6 * (4 * (j : ℤ) + 1) * theta1Z j) m by ring, h1]
  refine dvd_add ?_ ?_
  · refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left
      (dvd_twelve_sub_of_isOneMod12 ha (isOneMod12_convZ hb isOneMod12_e2Z) i) _
  · refine Finset.dvd_sum fun i _ ↦ ?_
    obtain ⟨t, ht⟩ := two_dvd_theta1Z (m - i)
    exact ⟨b i * ((4 * ((m - i : ℕ) : ℤ) + 1) * t), by dsimp only; rw [ht]; ring⟩

def hSixZ (N : ℕ) : ℤ :=
  if N % 4 = 0 then hSixNum0Z (N / 4) / 12
  else if N % 4 = 1 then hSixNum1Z (N / 4) / 12
  else 0

def hEightZ (N : ℕ) : ℤ :=
  if N % 4 = 0 then hEightNum0Z (N / 4) / 12
  else if N % 4 = 1 then hEightNum1Z (N / 4) / 12
  else 0

private theorem hSixZ_zero : hSixZ 0 = 0 := by
  simp [hSixZ, hSixNum0Z, convZ, e6Z, e4Z, e2Z, theta0Z, thetaDeriv0Z]

private theorem hEightZ_zero : hEightZ 0 = 0 := by
  simp [hEightZ, hEightNum0Z, convZ, e6Z, e4Z, e2Z, theta0Z, thetaDeriv0Z]

private theorem hSixZ_four_mul_cast (m : ℕ) :
    (hSixZ (4 * m) : ℂ) = (1 / 12 : ℂ) * (hSixNum0Z m : ℂ) := by
  have hd : (12 : ℤ) ∣ hSixNum0Z m := dvd_twelve_num0 isOneMod12_e6Z isOneMod12_e4Z m
  have h12 : (12 : ℤ) * (hSixNum0Z m / 12) = hSixNum0Z m := Int.mul_ediv_cancel' hd
  have h12C : (12 : ℂ) * ((hSixNum0Z m / 12 : ℤ) : ℂ) = (hSixNum0Z m : ℂ) := by
    exact_mod_cast h12
  simp only [hSixZ, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ four_pos]
  linear_combination (1 / 12 : ℂ) * h12C

private theorem hSixZ_four_mul_add_one_cast (m : ℕ) :
    (hSixZ (4 * m + 1) : ℂ) = (1 / 12 : ℂ) * (hSixNum1Z m : ℂ) := by
  have hd : (12 : ℤ) ∣ hSixNum1Z m := dvd_twelve_num1 isOneMod12_e6Z isOneMod12_e4Z m
  have h12 : (12 : ℤ) * (hSixNum1Z m / 12) = hSixNum1Z m := Int.mul_ediv_cancel' hd
  have h12C : (12 : ℂ) * ((hSixNum1Z m / 12 : ℤ) : ℂ) = (hSixNum1Z m : ℂ) := by
    exact_mod_cast h12
  have hmod : (4 * m + 1) % 4 = 1 := by omega
  have hdiv : (4 * m + 1) / 4 = m := by omega
  simp only [hSixZ, hmod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hdiv]
  linear_combination (1 / 12 : ℂ) * h12C

private theorem hEightZ_four_mul_cast (m : ℕ) :
    (hEightZ (4 * m) : ℂ) = (1 / 12 : ℂ) * (hEightNum0Z m : ℂ) := by
  have hd : (12 : ℤ) ∣ hEightNum0Z m :=
    dvd_twelve_num0 (isOneMod12_convZ isOneMod12_e4Z isOneMod12_e4Z) isOneMod12_e6Z m
  have h12 : (12 : ℤ) * (hEightNum0Z m / 12) = hEightNum0Z m := Int.mul_ediv_cancel' hd
  have h12C : (12 : ℂ) * ((hEightNum0Z m / 12 : ℤ) : ℂ) = (hEightNum0Z m : ℂ) := by
    exact_mod_cast h12
  simp only [hEightZ, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ four_pos]
  linear_combination (1 / 12 : ℂ) * h12C

private theorem hEightZ_four_mul_add_one_cast (m : ℕ) :
    (hEightZ (4 * m + 1) : ℂ) = (1 / 12 : ℂ) * (hEightNum1Z m : ℂ) := by
  have hd : (12 : ℤ) ∣ hEightNum1Z m :=
    dvd_twelve_num1 (isOneMod12_convZ isOneMod12_e4Z isOneMod12_e4Z) isOneMod12_e6Z m
  have h12 : (12 : ℤ) * (hEightNum1Z m / 12) = hEightNum1Z m := Int.mul_ediv_cancel' hd
  have h12C : (12 : ℂ) * ((hEightNum1Z m / 12 : ℤ) : ℂ) = (hEightNum1Z m : ℂ) := by
    exact_mod_cast h12
  have hmod : (4 * m + 1) % 4 = 1 := by omega
  have hdiv : (4 * m + 1) / 4 = m := by omega
  simp only [hEightZ, hmod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hdiv]
  linear_combination (1 / 12 : ℂ) * h12C

/-- **Explicit generator `h₆ ∈ S⁺_{13/2}`** (`λ = 6`, matching `Δ ∈ S₁₂`):
`h₆ = (1/12) (E₆ θ + E₄ θ') = q^{1/4} - 56 q + 120 q^{5/4} - 240 q² + 9 q^{9/4} + ⋯`. -/
noncomputable def hSix : PosPlusCuspForm 6 :=
  posPlusOfHasSum 6
    (fun N ↦ (hSixZ N : ℂ))
    (by simp [hSixZ_zero])
    (fun N hN ↦ by
      by_contra h
      push Not at h
      simp [hSixZ, h.1, h.2] at hN)
    (fun μ τ ↦ (1 / 12 : ℂ) * (e6C τ * thetaC μ τ + e4C τ * thetaDeriv μ τ))
    (fun τ hτ ↦ by
      have h1 := hasSum_convC (α := 0) (hasSum_e6C' hτ) (by simpa using hasSum_thetaC_zero hτ)
      have h2 := hasSum_convC (α := 0) (hasSum_e4C' hτ)
        (by simpa using hasSum_thetaDeriv_zero hτ)
      convert (h1.add h2).mul_left (1 / 12 : ℂ) using 1
      funext m
      rw [hSixZ_four_mul_cast, hSixNum0Z, Int.cast_add, convZ_cast, convZ_cast]
      simp [add_mul, mul_assoc])
    (fun τ hτ ↦ by
      have h1 := hasSum_convC (α := 1 / 4) (hasSum_e6C' hτ)
        (by simpa only [ofReal_quarter] using hasSum_thetaC_one hτ)
      have h2 := hasSum_convC (α := 1 / 4) (hasSum_e4C' hτ)
        (by simpa only [ofReal_quarter] using hasSum_thetaDeriv_one hτ)
      convert (h1.add h2).mul_left (1 / 12 : ℂ) using 1
      funext m
      rw [hSixZ_four_mul_add_one_cast, hSixNum1Z, Int.cast_add, convZ_cast, convZ_cast]
      simp only [ofReal_quarter]
      ring)
    (fun τ hτ μ ↦ by
      rw [e6C_S hτ, e4C_S hτ, thetaC_S hτ μ, thetaDeriv_S hτ μ, halfPow_pow_two_mul_add_one]
      ring)

/-- **Explicit generator `h₈ ∈ S⁺_{17/2}`** (`λ = 8`, matching `ΔE₄ ∈ S₁₆`):
`h₈ = (1/12) (E₄² θ + E₆ θ') = q^{1/4} + 88 q - 336 q^{5/4} + 3696 q² + ⋯`. -/
noncomputable def hEight : PosPlusCuspForm 8 :=
  posPlusOfHasSum 8
    (fun N ↦ (hEightZ N : ℂ))
    (by simp [hEightZ_zero])
    (fun N hN ↦ by
      by_contra h
      push Not at h
      simp [hEightZ, h.1, h.2] at hN)
    (fun μ τ ↦ (1 / 12 : ℂ) * (e4C τ ^ 2 * thetaC μ τ + e6C τ * thetaDeriv μ τ))
    (fun τ hτ ↦ by
      have hE4sq : HasSum (fun m : ℕ ↦ (convZ e4Z e4Z m : ℂ) * cexp (2 * π * I * m * τ))
          (e4C τ ^ 2) := by
        have h := hasSum_convC (α := 0) (hasSum_e4C' hτ) (by simpa using hasSum_e4C' hτ)
        rw [← sq] at h
        refine h.congr_fun fun m ↦ ?_
        rw [convZ_cast]; simp
      have h1 := hasSum_convC (α := 0) hE4sq (by simpa using hasSum_thetaC_zero hτ)
      have h2 := hasSum_convC (α := 0) (hasSum_e6C' hτ)
        (by simpa using hasSum_thetaDeriv_zero hτ)
      convert (h1.add h2).mul_left (1 / 12 : ℂ) using 1
      funext m
      rw [hEightZ_four_mul_cast, hEightNum0Z, Int.cast_add, convZ_cast, convZ_cast]
      simp [add_mul, mul_assoc])
    (fun τ hτ ↦ by
      have hE4sq : HasSum (fun m : ℕ ↦ (convZ e4Z e4Z m : ℂ) * cexp (2 * π * I * m * τ))
          (e4C τ ^ 2) := by
        have h := hasSum_convC (α := 0) (hasSum_e4C' hτ) (by simpa using hasSum_e4C' hτ)
        rw [← sq] at h
        refine h.congr_fun fun m ↦ ?_
        rw [convZ_cast]; simp
      have h1 := hasSum_convC (α := 1 / 4) hE4sq
        (by simpa only [ofReal_quarter] using hasSum_thetaC_one hτ)
      have h2 := hasSum_convC (α := 1 / 4) (hasSum_e6C' hτ)
        (by simpa only [ofReal_quarter] using hasSum_thetaDeriv_one hτ)
      convert (h1.add h2).mul_left (1 / 12 : ℂ) using 1
      funext m
      rw [hEightZ_four_mul_add_one_cast, hEightNum1Z, Int.cast_add, convZ_cast, convZ_cast]
      simp only [ofReal_quarter]
      ring)
    (fun τ hτ μ ↦ by
      rw [e4C_S hτ, e6C_S hτ, thetaC_S hτ μ, thetaDeriv_S hτ μ, halfPow_pow_two_mul_add_one]
      ring)

/-- **Explicit generator `h₁₀ ∈ S⁺_{21/2}`** (`λ = 10`, matching `ΔE₄² ∈ S₂₀`):
`h₁₀ = E₄ · h₆ = q^{1/4} - 56 q + 360 q^{5/4} - 13680 q² + ⋯`. -/
noncomputable def hTenPos : PosPlusCuspForm 10 := mulE4 hSix

theorem hSix_comp_eq (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    hSix.comp μ τ = (1 / 12 : ℂ) * (e6C τ * thetaC μ τ + e4C τ * thetaDeriv μ τ) :=
  posPlusOfHasSum_comp μ hτ

theorem hEight_comp_eq (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    hEight.comp μ τ = (1 / 12 : ℂ) * (e4C τ ^ 2 * thetaC μ τ + e6C τ * thetaDeriv μ τ) :=
  posPlusOfHasSum_comp μ hτ

theorem hTenPos_comp_eq (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    hTenPos.comp μ τ = e4C τ * hSix.comp μ τ :=
  mulE4_comp hSix μ hτ

/-! ### Exact initial coefficients, integrality, reality, and nonvanishing -/

private theorem hSixZ_one : hSixZ 1 = 1 := by
  simp [hSixZ, hSixNum1Z, convZ, e6Z, e4Z, e2Z, theta1Z, thetaDeriv1Z]

private theorem hEightZ_one : hEightZ 1 = 1 := by
  simp [hEightZ, hEightNum1Z, convZ, e6Z, e4Z, e2Z, theta1Z, thetaDeriv1Z]

theorem hSix_coeff_one : hSix.coeff 1 = 1 := by
  change (hSixZ 1 : ℂ) = 1
  rw [hSixZ_one]; norm_num

theorem hEight_coeff_one : hEight.coeff 1 = 1 := by
  change (hEightZ 1 : ℂ) = 1
  rw [hEightZ_one]; norm_num

theorem hTenPos_coeff_one : hTenPos.coeff 1 = 1 := by
  change convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ hSix.coeff (4 * j + 1)) 0 = 1
  simp [convC, e4Z, hSix_coeff_one]

/-- Every Fourier coefficient of `hSix` is an integer. -/
theorem exists_int_coeff_hSix (N : ℕ) : ∃ z : ℤ, hSix.coeff N = (z : ℂ) :=
  ⟨hSixZ N, rfl⟩

/-- Every Fourier coefficient of `hEight` is an integer. -/
theorem exists_int_coeff_hEight (N : ℕ) : ∃ z : ℤ, hEight.coeff N = (z : ℂ) :=
  ⟨hEightZ N, rfl⟩

/-- Every Fourier coefficient of `hTenPos` is an integer. -/
theorem exists_int_coeff_hTenPos (N : ℕ) : ∃ z : ℤ, hTenPos.coeff N = (z : ℂ) := by
  change ∃ z : ℤ,
    (if N % 4 = 0 then convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ (hSixZ (4 * j) : ℂ)) (N / 4)
      else if N % 4 = 1 then convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ (hSixZ (4 * j + 1) : ℂ)) (N / 4)
      else 0) = (z : ℂ)
  split_ifs
  · exact ⟨convZ e4Z (fun j ↦ hSixZ (4 * j)) (N / 4), (convZ_cast _ _ _).symm⟩
  · exact ⟨convZ e4Z (fun j ↦ hSixZ (4 * j + 1)) (N / 4), (convZ_cast _ _ _).symm⟩
  · exact ⟨0, by simp⟩

theorem im_coeff_hSix (N : ℕ) : (hSix.coeff N).im = 0 := by
  obtain ⟨z, hz⟩ := exists_int_coeff_hSix N
  rw [hz]; simp

theorem im_coeff_hEight (N : ℕ) : (hEight.coeff N).im = 0 := by
  obtain ⟨z, hz⟩ := exists_int_coeff_hEight N
  rw [hz]; simp

theorem im_coeff_hTenPos (N : ℕ) : (hTenPos.coeff N).im = 0 := by
  obtain ⟨z, hz⟩ := exists_int_coeff_hTenPos N
  rw [hz]; simp

theorem hSix_ne_zero : hSix ≠ 0 := fun h ↦ by
  have := hSix_coeff_one; rw [h] at this; norm_num at this

theorem hEight_ne_zero : hEight ≠ 0 := fun h ↦ by
  have := hEight_coeff_one; rw [h] at this; norm_num at this

theorem hTenPos_ne_zero : hTenPos ≠ 0 := fun h ↦ by
  have := hTenPos_coeff_one; rw [h] at this; norm_num at this

theorem plusPetPos_hSix_pos : 0 < plusPetPos hSix :=
  plusPetPos_pos_of_ne_zero hSix_ne_zero

theorem plusPetPos_hEight_pos : 0 < plusPetPos hEight :=
  plusPetPos_pos_of_ne_zero hEight_ne_zero

theorem plusPetPos_hTenPos_pos : 0 < plusPetPos hTenPos :=
  plusPetPos_pos_of_ne_zero hTenPos_ne_zero

/-! ### Explicit small Fourier coefficients of `hSix`, `hEight`, `hTenPos` -/

private theorem sigma_one_values :
    σ 1 1 = 1 ∧ σ 1 2 = 3 ∧ σ 1 3 = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ArithmeticFunction.sigma_apply] <;> decide

private theorem sigma_three_values :
    σ 3 1 = 1 ∧ σ 3 2 = 9 ∧ σ 3 3 = 28 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ArithmeticFunction.sigma_apply] <;> decide

private theorem sigma_five_values :
    σ 5 1 = 1 ∧ σ 5 2 = 33 ∧ σ 5 3 = 244 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ArithmeticFunction.sigma_apply] <;> decide

private theorem e2Z_low : e2Z 0 = 1 ∧ e2Z 1 = -24 ∧ e2Z 2 = -72 ∧ e2Z 3 = -96 := by
  obtain ⟨s1, s2, s3⟩ := sigma_one_values
  simp [e2Z, s1, s2, s3]

private theorem e4Z_low : e4Z 0 = 1 ∧ e4Z 1 = 240 ∧ e4Z 2 = 2160 ∧ e4Z 3 = 6720 := by
  obtain ⟨s1, s2, s3⟩ := sigma_three_values
  simp [e4Z, s1, s2, s3]

private theorem e6Z_low : e6Z 0 = 1 ∧ e6Z 1 = -504 ∧ e6Z 2 = -16632 ∧ e6Z 3 = -122976 := by
  obtain ⟨s1, s2, s3⟩ := sigma_five_values
  simp [e6Z, s1, s2, s3]

private theorem nat_sqrt_eq_of_bounds {n k : ℕ} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    n.sqrt = k :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr h2)) (Nat.le_sqrt.mpr h1)

private theorem theta0Z_low : theta0Z 0 = 1 ∧ theta0Z 1 = 2 ∧ theta0Z 2 = 0 ∧ theta0Z 3 = 0 := by
  have h2 : Nat.sqrt 2 = 1 := nat_sqrt_eq_of_bounds (by omega) (by omega)
  have h3 : Nat.sqrt 3 = 1 := nat_sqrt_eq_of_bounds (by omega) (by omega)
  simp [theta0Z, h2, h3]

private theorem theta1Z_low : theta1Z 0 = 2 ∧ theta1Z 1 = 0 ∧ theta1Z 2 = 2 ∧ theta1Z 3 = 0 := by
  have h5 : Nat.sqrt 5 = 2 := nat_sqrt_eq_of_bounds (by omega) (by omega)
  have h9 : Nat.sqrt 9 = 3 := nat_sqrt_eq_of_bounds (by omega) (by omega)
  have h13 : Nat.sqrt 13 = 3 := nat_sqrt_eq_of_bounds (by omega) (by omega)
  simp [theta1Z, h5, h9, h13]

theorem hSix_coeff_four : hSix.coeff 4 = -56 := by
  obtain ⟨a0, a1, -, -⟩ := e2Z_low
  obtain ⟨b0, b1, -, -⟩ := e4Z_low
  obtain ⟨c0, c1, -, -⟩ := e6Z_low
  obtain ⟨t0, t1, -, -⟩ := theta0Z_low
  change (hSixZ 4 : ℂ) = -56
  have hZ : hSixZ 4 = -56 := by
    simp [hSixZ, hSixNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, b0, b1, c0, c1,
      t0, t1]
  rw [hZ]; norm_num

theorem hSix_coeff_five : hSix.coeff 5 = 120 := by
  obtain ⟨a0, a1, -, -⟩ := e2Z_low
  obtain ⟨b0, b1, -, -⟩ := e4Z_low
  obtain ⟨c0, c1, -, -⟩ := e6Z_low
  obtain ⟨t0, t1, -, -⟩ := theta1Z_low
  change (hSixZ 5 : ℂ) = 120
  have hZ : hSixZ 5 = 120 := by
    simp [hSixZ, hSixNum1Z, convZ, thetaDeriv1Z, Finset.sum_range_succ, a0, a1, b0, b1, c0, c1,
      t0, t1]
  rw [hZ]; norm_num

theorem hSix_coeff_eight : hSix.coeff 8 = -240 := by
  obtain ⟨a0, a1, a2, -⟩ := e2Z_low
  obtain ⟨b0, b1, b2, -⟩ := e4Z_low
  obtain ⟨c0, c1, c2, -⟩ := e6Z_low
  obtain ⟨t0, t1, t2, -⟩ := theta0Z_low
  change (hSixZ 8 : ℂ) = -240
  have hZ : hSixZ 8 = -240 := by
    simp [hSixZ, hSixNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, a2, b0, b1, b2,
      c0, c1, c2, t0, t1, t2]
  rw [hZ]; norm_num

theorem hSix_coeff_nine : hSix.coeff 9 = 9 := by
  obtain ⟨a0, a1, a2, -⟩ := e2Z_low
  obtain ⟨b0, b1, b2, -⟩ := e4Z_low
  obtain ⟨c0, c1, c2, -⟩ := e6Z_low
  obtain ⟨t0, t1, t2, -⟩ := theta1Z_low
  change (hSixZ 9 : ℂ) = 9
  have hZ : hSixZ 9 = 9 := by
    simp [hSixZ, hSixNum1Z, convZ, thetaDeriv1Z, Finset.sum_range_succ, a0, a1, a2, b0, b1, b2,
      c0, c1, c2, t0, t1, t2]
  rw [hZ]; norm_num

theorem hSix_coeff_twelve : hSix.coeff 12 = 1440 := by
  obtain ⟨a0, a1, a2, a3⟩ := e2Z_low
  obtain ⟨b0, b1, b2, b3⟩ := e4Z_low
  obtain ⟨c0, c1, c2, c3⟩ := e6Z_low
  obtain ⟨t0, t1, t2, t3⟩ := theta0Z_low
  change (hSixZ 12 : ℂ) = 1440
  have hZ : hSixZ 12 = 1440 := by
    simp [hSixZ, hSixNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, a2, a3,
      b0, b1, b2, b3, c0, c1, c2, c3, t0, t1, t2, t3]
  rw [hZ]; norm_num

theorem hSix_coeff_thirteen : hSix.coeff 13 = -1320 := by
  obtain ⟨a0, a1, a2, a3⟩ := e2Z_low
  obtain ⟨b0, b1, b2, b3⟩ := e4Z_low
  obtain ⟨c0, c1, c2, c3⟩ := e6Z_low
  obtain ⟨t0, t1, t2, t3⟩ := theta1Z_low
  change (hSixZ 13 : ℂ) = -1320
  have hZ : hSixZ 13 = -1320 := by
    simp [hSixZ, hSixNum1Z, convZ, thetaDeriv1Z, Finset.sum_range_succ, a0, a1, a2, a3,
      b0, b1, b2, b3, c0, c1, c2, c3, t0, t1, t2, t3]
  rw [hZ]; norm_num

theorem hEight_coeff_four : hEight.coeff 4 = 88 := by
  obtain ⟨a0, a1, -, -⟩ := e2Z_low
  obtain ⟨b0, b1, -, -⟩ := e4Z_low
  obtain ⟨c0, c1, -, -⟩ := e6Z_low
  obtain ⟨t0, t1, -, -⟩ := theta0Z_low
  change (hEightZ 4 : ℂ) = 88
  have hZ : hEightZ 4 = 88 := by
    simp [hEightZ, hEightNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, b0, b1, c0, c1,
      t0, t1]
  rw [hZ]; norm_num

theorem hEight_coeff_five : hEight.coeff 5 = -336 := by
  obtain ⟨a0, a1, -, -⟩ := e2Z_low
  obtain ⟨b0, b1, -, -⟩ := e4Z_low
  obtain ⟨c0, c1, -, -⟩ := e6Z_low
  obtain ⟨t0, t1, -, -⟩ := theta1Z_low
  change (hEightZ 5 : ℂ) = -336
  have hZ : hEightZ 5 = -336 := by
    simp [hEightZ, hEightNum1Z, convZ, thetaDeriv1Z, Finset.sum_range_succ, a0, a1, b0, b1, c0, c1,
      t0, t1]
  rw [hZ]; norm_num

theorem hEight_coeff_eight : hEight.coeff 8 = 3696 := by
  obtain ⟨a0, a1, a2, -⟩ := e2Z_low
  obtain ⟨b0, b1, b2, -⟩ := e4Z_low
  obtain ⟨c0, c1, c2, -⟩ := e6Z_low
  obtain ⟨t0, t1, t2, -⟩ := theta0Z_low
  change (hEightZ 8 : ℂ) = 3696
  have hZ : hEightZ 8 = 3696 := by
    simp [hEightZ, hEightNum0Z, convZ, thetaDeriv0Z, Finset.sum_range_succ, a0, a1, a2, b0, b1, b2,
      c0, c1, c2, t0, t1, t2]
  rw [hZ]; norm_num

theorem hTenPos_coeff_four : hTenPos.coeff 4 = -56 := by
  obtain ⟨b0, b1, -, -⟩ := e4Z_low
  change convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ hSix.coeff (4 * j)) 1 = -56
  simp only [convC, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
    zero_add, mul_zero, mul_one, b0, b1, hSix.coeff_zero, hSix_coeff_four]
  norm_num

theorem hTenPos_coeff_five : hTenPos.coeff 5 = 360 := by
  obtain ⟨b0, b1, -, -⟩ := e4Z_low
  change convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ hSix.coeff (4 * j + 1)) 1 = 360
  simp only [convC, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
    zero_add, mul_zero, mul_one, b0, b1]
  norm_num [hSix_coeff_one, hSix_coeff_five]

theorem hTenPos_coeff_eight : hTenPos.coeff 8 = -13680 := by
  obtain ⟨b0, b1, b2, -⟩ := e4Z_low
  change convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ hSix.coeff (4 * j)) 2 = -13680
  simp only [convC, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
    zero_add, mul_zero, b0, b1, b2]
  norm_num [hSix.coeff_zero, hSix_coeff_four, hSix_coeff_eight]

/-! ## Section 5: Pairing with `compTen` and `compTwelve`, and the `dim = 1` theorems -/

private noncomputable def pairFun {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1)
    (τ : ℂ) : ℂ :=
  F.hMu0 τ * G.comp 0 τ + F.hMu1 τ * G.comp 1 τ

noncomputable def rawPairCoeff {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1)
    (m : ℤ) : ℂ :=
  (∑ i ∈ Finset.range (m.toNat + 1), posRes F.coeff 0 i * G.b 0 (m - ((1 : ℕ) : ℤ) * i)) +
    ∑ i ∈ Finset.range (m.toNat + 1), posRes F.coeff 1 i * G.b 1 (m - ((1 : ℕ) : ℤ) * i)

noncomputable def pairCoeff {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1)
    (n : ℤ) : ℂ :=
  rawPairCoeff F G (4 * n)

private theorem rawPairCoeff_eq_zero_of_not_dvd {lam : ℕ} (F : PosPlusCuspForm lam)
    (G : CompData 1) {m : ℤ} (hm : m % 4 ≠ 0) : rawPairCoeff F G m = 0 := by
  unfold rawPairCoeff
  have h0 : ∑ i ∈ Finset.range (m.toNat + 1),
      posRes F.coeff 0 i * G.b 0 (m - ((1 : ℕ) : ℤ) * i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hF : posRes F.coeff 0 i = 0
    · simp [hF]
    · have hi := (posRes_ne_zero hF).2
      simp only [ZMod.val_zero, Nat.cast_zero] at hi
      have hG : G.b 0 (m - ((1 : ℕ) : ℤ) * i) = 0 :=
        G.support 0 _ (by simp only [ZMod.val_zero, Nat.cast_zero, Nat.cast_one, mul_one]; omega)
      rw [hG, mul_zero]
  have h1 : ∑ i ∈ Finset.range (m.toNat + 1),
      posRes F.coeff 1 i * G.b 1 (m - ((1 : ℕ) : ℤ) * i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hF : posRes F.coeff 1 i = 0
    · simp [hF]
    · have hi := (posRes_ne_zero hF).2
      have hv : ((1 : ZMod 2).val : ℤ) = 1 := rfl
      rw [hv] at hi
      have hG : G.b 1 (m - ((1 : ℕ) : ℤ) * i) = 0 :=
        G.support 1 _ (by rw [hv]; simp only [Nat.cast_one, mul_one]; omega)
      rw [hG, mul_zero]
  rw [h0, h1, add_zero]

theorem pairCoeff_nonpos {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1) :
    ∀ n ≤ 0, pairCoeff F G n = 0 := by
  intro n hn
  unfold pairCoeff rawPairCoeff
  have htn : (4 * n).toNat = 0 := by omega
  rw [htn, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton]
  simp [G.nonpos 0 (4 * n) (by omega), G.nonpos 1 (4 * n) (by omega)]

private theorem hasSum_pairFun {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1)
    {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ pairCoeff F G n * cexp (2 * π * I * (n * τ))) (pairFun F G τ) := by
  have hx : 0 < (τ / 4).im := by rw [Complex.div_ofNat_im]; positivity
  have h0 := hasSum_qmul (L := 1) one_pos (G.nonpos 0)
    (hasSum_qser_nat (qsummable_posRes F.qsummable 0) (posRes_nonpos F.coeff 0) hx)
    (hasSum_qser (G.qsummable 0) (G.nonpos 0) hx)
  have h1 := hasSum_qmul (L := 1) one_pos (G.nonpos 1)
    (hasSum_qser_nat (qsummable_posRes F.qsummable 1) (posRes_nonpos F.coeff 1) hx)
    (hasSum_qser (G.qsummable 1) (G.nonpos 1) hx)
  have hraw : HasSum (fun m : ℤ ↦ rawPairCoeff F G m * cexp (2 * π * I * (m * (τ / 4))))
      (pairFun F G τ) := by
    have eG : ∀ μ : ZMod 2, G.comp μ τ = qser (G.b μ) (τ / 4) := fun μ ↦ by
      simp [CompData.comp]
    rw [pairFun, eG 0, eG 1]
    convert h0.add h1 using 1
    · funext m
      rw [rawPairCoeff, add_mul]
    · rfl
  have hinj : Function.Injective (fun n : ℤ ↦ 4 * n) := fun a b hab ↦ by
    simp only at hab; omega
  have hsupp : ∀ m ∉ Set.range (fun n : ℤ ↦ 4 * n),
      rawPairCoeff F G m * cexp (2 * π * I * (m * (τ / 4))) = 0 := by
    intro m hm
    have hmod : m % 4 ≠ 0 := fun h ↦ hm ⟨m / 4, by simp only; omega⟩
    rw [rawPairCoeff_eq_zero_of_not_dvd F G hmod, zero_mul]
  have h' := (hinj.hasSum_iff hsupp).mpr hraw
  refine h'.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, pairCoeff]
  congr 2
  push_cast; ring

private theorem pairFun_S {lam : ℕ} (F : PosPlusCuspForm lam) {G : CompData 1} {k : ℕ}
    (hG : G.SLaw ((k : ℤ) + 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    pairFun F G (-1 / τ) = τ ^ ((lam + k + 1 : ℕ) : ℤ) * pairFun F G τ := by
  have hGm : ∀ g, mslash (2 * k + 1) (dualRep 1) g (vec 1 G.comp) = vec 1 G.comp :=
    (compData_sLaw_iff_mslash G k).mp hG
  have hp := mslash_pair (A := posModule 1) isNondegenerate_posModule
    (a := 2 * lam + 1) (b := 2 * k + 1) (f := F.vec) (h := vec 1 G.comp) s
    (F.mslash_vec s) (hGm s)
  have hτ' := congrFun hp ⟨τ, hτ⟩
  rw [mslash_one_apply, mAut_s, toSL_s] at hτ'
  have hsum : ∀ z : ℍ, ∑ μ : posModule 1, F.vec z μ * vec 1 G.comp z μ = pairFun F G z := by
    intro z
    change ∑ μ : Fin 2, F.vec z μ * vec 1 G.comp z μ = _
    rw [Fin.sum_univ_two]
    rfl
  rw [hsum, hsum] at hτ'
  have hS : ((ModularGroup.S • (⟨τ, hτ⟩ : ℍ) : ℍ) : ℂ) = -1 / τ := by
    rw [TauTrack.Braiding.Metaplectic.coe_S_smul]; ring
  rw [hS] at hτ'
  have hpow : halfPow τ ^ ((2 * lam + 1) + (2 * k + 1)) = τ ^ ((lam + k + 1 : ℕ) : ℤ) := by
    rw [show (2 * lam + 1) + (2 * k + 1) = 2 * (lam + k + 1) by ring, pow_mul, halfPow_sq,
      zpow_natCast]
  have hne : τ ^ ((lam + k + 1 : ℕ) : ℤ) ≠ 0 := by
    have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    exact zpow_ne_zero _ hτ0
  rw [hpow] at hτ'
  exact (inv_mul_eq_iff_eq_mul₀ hne).mp hτ'

theorem qsummable_pairCoeff {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1) :
    QSummable (pairCoeff F G) := by
  intro y hy
  have h := summable_norm_iff.mpr (hasSum_pairFun F G (τ := y * I) (by simp [hy])).summable
  refine h.congr fun n ↦ ?_
  rw [norm_mul, norm_cexp_qn]; simp

/-- Pairing `F : PosPlusCuspForm lam` with a `dualRep 1` family `G : CompData 1` of Jacobi weight
`k + 1` produces a level-one cusp form of weight `lam + k + 1`. -/
noncomputable def pairDual {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1) (k : ℕ)
    (hG : G.SLaw ((k : ℤ) + 1)) : CuspForm 𝒮ℒ ((lam + k + 1 : ℕ) : ℤ) :=
  cuspFormOfQSeries _ (pairCoeff F G) (qsummable_pairCoeff F G) (pairCoeff_nonpos F G)
    fun τ hτ ↦ by
      have hq : ∀ z : ℂ, 0 < z.im → qser (pairCoeff F G) z = pairFun F G z := fun z hz ↦
        (hasSum_qser (qsummable_pairCoeff F G) (pairCoeff_nonpos F G) hz).unique
          (hasSum_pairFun F G hz)
      rw [hq (-1 / τ) (im_neg_inv_pos hτ), hq τ hτ]
      exact pairFun_S F hG hτ

theorem pairDual_apply {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1) (k : ℕ)
    (hG : G.SLaw ((k : ℤ) + 1)) (τ : ℍ) :
    pairDual F G k hG τ = F 0 τ * G.comp 0 τ + F 1 τ * G.comp 1 τ := by
  rw [pairDual, cuspFormOfQSeries_apply]
  exact (hasSum_qser (qsummable_pairCoeff F G) (pairCoeff_nonpos F G) τ.im_pos).unique
    (hasSum_pairFun F G τ.im_pos)

theorem qExpansion_coeff_pairDual {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1) (k : ℕ)
    (hG : G.SLaw ((k : ℤ) + 1)) (m : ℕ) :
    (qExpansion 1 (pairDual F G k hG)).coeff m = pairCoeff F G m := by
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ pairCoeff F G n • Function.Periodic.qParam 1 τ ^ n)
        (pairDual F G k hG τ) := by
    intro τ
    rw [pairDual_apply]
    have h := hasSum_pairFun F G τ.im_pos
    have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := Nat.cast_injective
    have hsupp : ∀ x ∉ Set.range (fun n : ℕ ↦ (n : ℤ)),
        pairCoeff F G x * cexp (2 * π * I * (x * τ)) = 0 := by
      intro x hx
      have hx0 : x ≤ 0 := by
        by_contra hpos; exact hx ⟨x.toNat, by simp only; omega⟩
      rw [pairCoeff_nonpos F G x hx0, zero_mul]
    have h' := (hinj.hasSum_iff hsupp).mpr h
    refine h'.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, Function.Periodic.qParam]
    rw [← Complex.exp_natCast_mul]
    congr 2
    push_cast; ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hsum m).symm

private theorem pairCoeff_one {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1) :
    pairCoeff F G 1 = F.coeff 1 * G.b 1 3 := by
  have htn : (4 * (1 : ℤ)).toNat = 4 := rfl
  unfold pairCoeff rawPairCoeff
  rw [htn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one, one_mul,
    zero_add]
  have hG0 : G.b 0 0 = 0 := G.nonpos 0 0 le_rfl
  have h1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
  simp [posRes, hG0, h1]

private theorem sLaw_compTen : compTen.SLaw (((9 : ℕ) : ℤ) + 1) :=
  CompData.sLaw_ofJacobi phiTenForm hasSum_jc_phiC0 cusp_phiC0 ⟨5, by norm_num⟩

private theorem sLaw_compTwelve : compTwelve.SLaw (((11 : ℕ) : ℤ) + 1) :=
  CompData.sLaw_ofJacobi phiTwelveForm hasSum_jc_phiTwelveC0 cusp_phiTwelveC0 ⟨6, by norm_num⟩

private theorem compTen_b_one_three : compTen.b 1 3 = 1 := by
  have hv : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  rw [b_compTen_disc, hv]
  simp [phiC0_three]

private theorem compTwelve_b_one_three : compTwelve.b 1 3 = 1 := by
  have hv : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  rw [b_compTwelve_disc, hv]
  simp [phiTwelveC0_three]

/-- If both pairings with `φ_{10,1}` and `φ_{12,1}` vanish, then `F = 0`, because
`h¹⁰₁ h¹²₀ − h¹⁰₀ h¹²₁ = 12 η⁴² ≠ 0` everywhere on `ℍ`. -/
private theorem eq_zero_of_pairings_eq_zero {lam : ℕ} (F : PosPlusCuspForm lam)
    (h10 : pairDual F compTen 9 sLaw_compTen = 0)
    (h12 : pairDual F compTwelve 11 sLaw_compTwelve = 0) : F = 0 := by
  have hvan : ∀ τ : ℍ, F 0 τ = 0 ∧ F 1 τ = 0 := by
    intro τ
    have e10 : F 0 τ * compTen.comp 0 τ + F 1 τ * compTen.comp 1 τ = 0 := by
      rw [← pairDual_apply F compTen 9 sLaw_compTen τ, h10]; rfl
    have e12 : F 0 τ * compTwelve.comp 0 τ + F 1 τ * compTwelve.comp 1 τ = 0 := by
      rw [← pairDual_apply F compTwelve 11 sLaw_compTwelve τ, h12]; rfl
    have hdet : compTen.comp 1 τ * compTwelve.comp 0 τ -
        compTen.comp 0 τ * compTwelve.comp 1 τ = 12 * η τ ^ 42 := nW_eq τ.im_pos
    have hne : (12 * η τ ^ 42 : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 42 (ModularForm.eta_ne_zero τ.im_pos))
    have hF0 : F 0 τ * (12 * η τ ^ 42) = 0 := by
      linear_combination compTen.comp 1 τ * e12 - compTwelve.comp 1 τ * e10 - F 0 τ * hdet
    have hF1 : F 1 τ * (12 * η τ ^ 42) = 0 := by
      linear_combination compTwelve.comp 0 τ * e10 - compTen.comp 0 τ * e12 - F 1 τ * hdet
    exact ⟨(mul_eq_zero.mp hF0).resolve_right hne, (mul_eq_zero.mp hF1).resolve_right hne⟩
  exact F.eq_zero_of_comp_eq_zero (fun τ ↦ (hvan τ).1) (fun τ ↦ (hvan τ).2)

private theorem eq_zero_of_coeff_one_eq_zero {lam : ℕ}
    (f₁ : CuspForm 𝒮ℒ ((lam + 9 + 1 : ℕ) : ℤ))
    (hdim₁ : Module.finrank ℂ (CuspForm 𝒮ℒ ((lam + 9 + 1 : ℕ) : ℤ)) = 1)
    (hf₁ : (qExpansion 1 f₁).coeff 1 = 1)
    (f₂ : CuspForm 𝒮ℒ ((lam + 11 + 1 : ℕ) : ℤ))
    (hdim₂ : Module.finrank ℂ (CuspForm 𝒮ℒ ((lam + 11 + 1 : ℕ) : ℤ)) = 1)
    (hf₂ : (qExpansion 1 f₂).coeff 1 = 1)
    (F : PosPlusCuspForm lam) (hF1 : F.coeff 1 = 0) : F = 0 := by
  refine eq_zero_of_pairings_eq_zero F ?_ ?_
  · refine cuspForm_eq_zero_of_dim_one_of_coeff_one f₁ hdim₁ hf₁ _ ?_
    rw [qExpansion_coeff_pairDual, Nat.cast_one, pairCoeff_one, compTen_b_one_three, hF1, zero_mul]
  · refine cuspForm_eq_zero_of_dim_one_of_coeff_one f₂ hdim₂ hf₂ _ ?_
    rw [qExpansion_coeff_pairDual, Nat.cast_one, pairCoeff_one, compTwelve_b_one_three, hF1,
      zero_mul]

private theorem coeff_deltaE6_one : (qExpansion 1 deltaE6).coeff 1 = 1 := by
  rw [coeff_deltaE6, dE6_one]

/-- **Dimension 1 at `λ = 6` (`S⁺_{13/2} = ℂ · h₆`)**: every form is `F.coeff 1 • hSix`. -/
theorem eq_smul_hSix (F : PosPlusCuspForm 6) : F = F.coeff 1 • hSix := by
  have hsub : F - F.coeff 1 • hSix = 0 :=
    eq_zero_of_coeff_one_eq_zero deltaE4Form finrank_cuspForm_sixteen coeff_deltaE4Form_one
      deltaE6 finrank_cuspForm_eighteen coeff_deltaE6_one (F - F.coeff 1 • hSix)
      (by simp [hSix_coeff_one])
  exact sub_eq_zero.mp hsub

/-- **Dimension 1 at `λ = 8` (`S⁺_{17/2} = ℂ · h₈`)**: every form is `F.coeff 1 • hEight`. -/
theorem eq_smul_hEight (F : PosPlusCuspForm 8) : F = F.coeff 1 • hEight := by
  have hsub : F - F.coeff 1 • hEight = 0 :=
    eq_zero_of_coeff_one_eq_zero deltaE6 finrank_cuspForm_eighteen coeff_deltaE6_one
      deltaE4SqForm finrank_cuspForm_twenty coeff_deltaE4SqForm_one (F - F.coeff 1 • hEight)
      (by simp [hEight_coeff_one])
  exact sub_eq_zero.mp hsub

/-- **Dimension 1 at `λ = 10` (`S⁺_{21/2} = ℂ · h₁₀`)**: every form is `F.coeff 1 • hTenPos`. -/
theorem eq_smul_hTenPos (F : PosPlusCuspForm 10) : F = F.coeff 1 • hTenPos := by
  have hsub : F - F.coeff 1 • hTenPos = 0 :=
    eq_zero_of_coeff_one_eq_zero deltaE4SqForm finrank_cuspForm_twenty coeff_deltaE4SqForm_one
      deltaE4E6Form finrank_cuspForm_twentyTwo coeff_deltaE4E6Form_one (F - F.coeff 1 • hTenPos)
      (by simp [hTenPos_coeff_one])
  exact sub_eq_zero.mp hsub

theorem finrank_posPlusCuspForm_six : Module.finrank ℂ (PosPlusCuspForm 6) = 1 :=
  (finrank_eq_one_iff_of_ne_zero' hSix hSix_ne_zero).mpr fun F ↦ ⟨F.coeff 1, (eq_smul_hSix F).symm⟩

theorem finrank_posPlusCuspForm_eight : Module.finrank ℂ (PosPlusCuspForm 8) = 1 :=
  (finrank_eq_one_iff_of_ne_zero' hEight hEight_ne_zero).mpr fun F ↦
    ⟨F.coeff 1, (eq_smul_hEight F).symm⟩

theorem finrank_posPlusCuspForm_ten : Module.finrank ℂ (PosPlusCuspForm 10) = 1 :=
  (finrank_eq_one_iff_of_ne_zero' hTenPos hTenPos_ne_zero).mpr fun F ↦
    ⟨F.coeff 1, (eq_smul_hTenPos F).symm⟩

/-! ## Section 6: Multiplication by `E₆` and the two-coefficient criterion at `λ = 12`

Added on 14 December 2026 for `KohnenZagierWeight24.lean`.  Nothing above this line is changed. -/

/-- Multiplication by `E₆` raises the weight parameter `lam ↦ lam + 6` on `PosPlusCuspForm`. -/
noncomputable def mulE6 {lam : ℕ} (F : PosPlusCuspForm lam) : PosPlusCuspForm (lam + 6) :=
  posPlusOfHasSum (lam + 6)
    (fun N ↦ if N % 4 = 0 then convC (fun i ↦ (e6Z i : ℂ)) (fun j ↦ F.coeff (4 * j)) (N / 4)
      else if N % 4 = 1 then convC (fun i ↦ (e6Z i : ℂ)) (fun j ↦ F.coeff (4 * j + 1)) (N / 4)
      else 0)
    (by simp [convC, F.coeff_zero])
    (fun N hN ↦ by
      by_contra h
      push Not at h
      simp [h.1, h.2] at hN)
    (fun μ τ ↦ e6C τ * F.comp μ τ)
    (fun τ hτ ↦ by
      have h := hasSum_convC (α := 0) (hasSum_e6C' hτ) (by simpa using F.hasSum_hMu0_complex hτ)
      refine h.congr_fun fun m ↦ ?_
      simp [Nat.mul_mod_right, Nat.mul_div_right _ four_pos])
    (fun τ hτ ↦ by
      have h := hasSum_convC (α := 1 / 4) (hasSum_e6C' hτ)
        (by simpa only [ofReal_quarter] using F.hasSum_hMu1_complex hτ)
      refine h.congr_fun fun m ↦ ?_
      have hmod : (4 * m + 1) % 4 = 1 := by omega
      have hdiv : (4 * m + 1) / 4 = m := by omega
      simp only [hmod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hdiv, ofReal_quarter])
    (fun τ hτ μ ↦ by
      unfold PosPlusCuspForm.comp
      rw [e6C_S hτ, F.sLaw τ hτ μ]
      have hpow : τ ^ 6 * halfPow τ ^ (2 * lam + 1) = halfPow τ ^ (2 * (lam + 6) + 1) := by
        rw [halfPow_pow_two_mul_add_one, halfPow_pow_two_mul_add_one, pow_add]; ring
      rw [← hpow]
      ring)

theorem mulE6_comp {lam : ℕ} (F : PosPlusCuspForm lam) (μ : ZMod 2) {τ : ℂ} (hτ : 0 < τ.im) :
    (mulE6 F).comp μ τ = e6C τ * F.comp μ τ :=
  posPlusOfHasSum_comp μ hτ

theorem mulE4_coeff_one {lam : ℕ} (F : PosPlusCuspForm lam) : (mulE4 F).coeff 1 = F.coeff 1 := by
  change convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ F.coeff (4 * j + 1)) 0 = F.coeff 1
  simp [convC, e4Z]

theorem mulE4_coeff_four {lam : ℕ} (F : PosPlusCuspForm lam) : (mulE4 F).coeff 4 = F.coeff 4 := by
  obtain ⟨b0, b1, -, -⟩ := e4Z_low
  change convC (fun i ↦ (e4Z i : ℂ)) (fun j ↦ F.coeff (4 * j)) 1 = F.coeff 4
  simp only [convC, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
    zero_add, mul_zero, mul_one, b0, b1, F.coeff_zero]
  norm_num

theorem mulE6_coeff_one {lam : ℕ} (F : PosPlusCuspForm lam) : (mulE6 F).coeff 1 = F.coeff 1 := by
  change convC (fun i ↦ (e6Z i : ℂ)) (fun j ↦ F.coeff (4 * j + 1)) 0 = F.coeff 1
  simp [convC, e6Z]

theorem mulE6_coeff_four {lam : ℕ} (F : PosPlusCuspForm lam) : (mulE6 F).coeff 4 = F.coeff 4 := by
  obtain ⟨c0, c1, -, -⟩ := e6Z_low
  change convC (fun i ↦ (e6Z i : ℂ)) (fun j ↦ F.coeff (4 * j)) 1 = F.coeff 4
  simp only [convC, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
    zero_add, mul_zero, mul_one, c0, c1, F.coeff_zero]
  norm_num

/-- **Sturm bound with two coefficients**: a level-one cusp form of weight `k < 36` whose first
two Fourier coefficients vanish is zero. -/
theorem cuspForm_eq_zero_of_coeff_one_two {k : ℤ} (hk : k.toNat / 12 ≤ 2) (f : CuspForm 𝒮ℒ k)
    (h1 : (qExpansion 1 f).coeff 1 = 0) (h2 : (qExpansion 1 f).coeff 2 = 0) : f = 0 := by
  refine CuspForm.toModularFormₗ_injective ?_
  rw [_root_.map_zero]
  refine ModularForm.sturm_bound_levelOne ?_
  refine lt_of_le_of_lt (b := ((2 : ℕ) : ℕ∞)) (by exact_mod_cast hk) ?_
  refine lt_of_lt_of_le (by norm_num) (PowerSeries.nat_le_order (n := 3) _ fun i hi ↦ ?_)
  rw [show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f)]
  interval_cases i
  · exact CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
  · exact h1
  · exact h2

private theorem pairCoeff_two {lam : ℕ} (F : PosPlusCuspForm lam) (G : CompData 1) :
    pairCoeff F G 2 = F.coeff 4 * G.b 0 4 + F.coeff 1 * G.b 1 7 + F.coeff 5 * G.b 1 3 := by
  have htn : (4 * (2 : ℤ)).toNat = 8 := rfl
  unfold pairCoeff rawPairCoeff
  rw [htn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one, one_mul,
    zero_add]
  have hG0 : G.b 0 0 = 0 := G.nonpos 0 0 le_rfl
  have h1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
  simp [posRes, hG0, h1]
  ring

/-- **The two-coefficient criterion at `λ = 12`**: a form of `S⁺_{25/2}` with `c(1) = c(4) = 0` is
zero.  The pairing with `φ_{10,1}` lies in the line `S₂₂`, so it vanishes with `c(1)`; its second
coefficient is then `c(5)`.  The pairing with `φ_{12,1}` lies in `S₂₄`, where two coefficients
decide, and those are combinations of `c(1), c(4), c(5)`. -/
theorem eq_zero_of_coeff_one_four_eq_zero (F : PosPlusCuspForm 12)
    (h1 : F.coeff 1 = 0) (h4 : F.coeff 4 = 0) : F = 0 := by
  have hu : pairDual F compTen 9 sLaw_compTen = 0 := by
    refine cuspForm_eq_zero_of_dim_one_of_coeff_one deltaE4E6Form finrank_cuspForm_twentyTwo
      coeff_deltaE4E6Form_one _ ?_
    rw [qExpansion_coeff_pairDual, Nat.cast_one, pairCoeff_one, compTen_b_one_three, h1, zero_mul]
  have h5 : F.coeff 5 = 0 := by
    have h := qExpansion_coeff_pairDual F compTen 9 sLaw_compTen 2
    rw [hu] at h
    have h0 : (qExpansion 1 ⇑(0 : CuspForm 𝒮ℒ ((12 + 9 + 1 : ℕ) : ℤ))).coeff 2 = 0 := by
      rw [show ⇑(0 : CuspForm 𝒮ℒ ((12 + 9 + 1 : ℕ) : ℤ)) = (0 : ℍ → ℂ) from rfl,
        UpperHalfPlane.qExpansion_zero]
      rfl
    rw [h0, Nat.cast_ofNat, pairCoeff_two, compTen_b_one_three, h1, h4] at h
    simpa using h.symm
  refine eq_zero_of_pairings_eq_zero F hu ?_
  refine cuspForm_eq_zero_of_coeff_one_two (by decide) _ ?_ ?_
  · rw [qExpansion_coeff_pairDual, Nat.cast_one, pairCoeff_one, h1, zero_mul]
  · rw [qExpansion_coeff_pairDual, Nat.cast_ofNat, pairCoeff_two, h1, h4, h5]
    ring

end TauTrack.ShimuraKohnen.PosPlusSpace
