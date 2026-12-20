module

public import TauTrack.Szpiro.X0ElevenCurve
public import TauTrack.Szpiro.CurveLift
public import TauTrack.Szpiro.ModularDegree11
public import TauTrack.Manin.Level11Lattice
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-!
# The modular parametrization of 11a1, with Manin constant `1`

**Theorem** (Fricke; Manin constant `1`). The period lattice of the invariant differential
`dx/(2y + 1)` of 11a1, `y² + y = x³ − x² − 10x − 20`, is `2πi·Λ_f`, where `Λ_f = ℤ·5I₀ + ℤ·w` is
the period group of `f(z) dz`, `f = η(z)²η(11z)²`, over `Γ₀(11)` (`modularParametrization11`).

This discharges `ModularParametrization11` (`Szpiro/ModularDegree11.lean`), so Zagier's formula
at level `11` holds outright: **`Area(ℂ/Λ_{11a1}) = 4π²⟨f, f⟩`** (`covolume_periodLattice_E11C_eq`),
the modular degree read through it is `1` (`zagier_degree_E11C_eq_one`), and
**`L(Sym² f, s) → 2π·Area(11a1)/11`** as `s → 2⁺` (`tendsto_LSeries_symSq11_area_E11C`).

## The argument

* *The Eichler integral* `𝓔(τ) = 2πi ∫_{i∞}^τ f(z) dz` (TauCeti's `eichlerIntegral`, `D𝓔 = f`)
  satisfies `𝓔(στ) = 𝓔(τ) + 2πi ∫_{σ⁻¹ i∞}^{i∞} f` on `Γ₀(11)` (`eich_smul`) and
  `𝓔(στ) → 2πi ∫_{i∞}^{σ i∞} f` at every cusp (`tendsto_eich_smul`).
* *Fricke's functions* (`X0ElevenCurve.lean`): `P = X − 1/3` and `Q = 2Y + 1` satisfy
  `Q² = 4P³ − (124/3)P − 2501/27` and `DP = f·Q`.
* *The elliptic logarithm.* A period pair `Λ_E` of 11a1 has `g₂ = 124/3`, `g₃ = 2501/27`
  (`exists_periodPair_E11C`: `c₄ = 496`, `c₆ = 20008` are unchanged by a change of variables with
  `u = 1`). Since `dP/Q = d𝓔`, `𝓔` is the elliptic logarithm of `(P, Q)`: `𝓔(τ) ∉ Λ_E` and
  `(℘, ℘')(𝓔(τ)) = (P, Q)(τ)` on `ℍ` (`lift_eich`, from `CurveLift.exists_lift`; the constant of
  integration is a period because `P` has a pole at `i∞` while `𝓔 → 0`).
* *`2πiΛ_f ⊆ Λ_E`* (`Lf_le`): `(℘, ℘')` takes the same value at `𝓔(στ)` and `𝓔(τ)`.
* *Index one* (`hdiff_eq_zero`): `h = ℘_{2πiΛ_f} ∘ 𝓔 − ℘_{Λ_E} ∘ 𝓔` is invariant under `Γ₀(11)`,
  holomorphic on `ℍ`, tends to `0` at `∞` (the double poles at `0` cancel) and is bounded at the
  cusp `0` (there `𝓔` converges to a non-period, since `P` is finite at `0`). Every
  `σ ∈ SL(2, ℤ)` lies in `Γ₀(11)` or `Γ₀(11)·S·Tʲ` (`mem_Gamma0_or`), so `h` is a modular form of
  weight `0`, hence constant (Mathlib's `ModularForm.eq_const_of_weight_zero`), hence `0`. Then
  `℘'_{2πiΛ_f} ∘ 𝓔 = Q` as well, `2πiΛ_f` has the invariants `124/3` and `2501/27`
  (`g₂_g₃_Lf`), and TauCeti's `lattice_eq_iff_g₂_eq_and_g₃_eq` gives `2πiΛ_f = Λ_E`.
* *The cusp `0`* (`cusp_zero_torsion`): `𝓔(Sτ) → −2πi·I₀`, and `κ₀ = 2πi·I₀ = ω₁/5` satisfies
  `κ₀ ∉ 2πiΛ_f`, `5κ₀ ∈ 2πiΛ_f`, `℘(κ₀) = 47/3`: the cusp `0` goes to a point of order `5` with
  `x = 16`, one of the rational `5`-torsion points `(16, 60)`, `(16, −61)`.

## Classical links reached

* The Fricke–Klein parametrization `X₀(11) ≅ 11a1` and Weierstrass's uniformization, joined by
  the elliptic logarithm: `τ ↦ 𝓔(τ) mod 2πiΛ_f`, the Abel–Jacobi map of `X₀(11)` based at `i∞`,
  is the elliptic logarithm of Fricke's point `(P, Q)`.
* Manin's constant of 11a1 is `1` (Manin 1972; Edixhoven 1991; Cremona's tables): the Néron
  differential pulls back to exactly `2πi f(z) dz`, with no rational factor.
* Zagier's degree formula `deg φ · Area(E) = 4π²⟨f, f⟩` at `deg φ = 1` (Zagier 1985), and through
  Rankin–Selberg the value `L(Sym² f, 2) = 2π·Area(E)/11`.
* Ogg's theorem that the cuspidal class `(0) − (∞)` of `X₀(11)` has order `5`, mapping to the
  rational `5`-torsion of 11a1.

Witness: `scripts/numerics/szpiro_x0_11_parametrization.py` (exact `q`-series identities; PARI's
`ellztopoint` at `ω₁/5`).

## References

* R. Fricke, *Die elliptischen Funktionen und ihre Anwendungen* II, Teubner, 1922.
* Yu. I. Manin, *Parabolic points and zeta-functions of modular curves*, Izv. Akad. Nauk SSSR 36
  (1972).
* A. P. Ogg, *Rational points on certain elliptic modular curves*, Proc. Sympos. Pure Math. 24
  (1973).
* D. Zagier, *Modular parametrizations of elliptic curves*, Canad. Math. Bull. 28 (1985).
* B. Edixhoven, *On the Manin constants of modular elliptic curves*, Progr. Math. 89 (1991).
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., §2.14 and the tables.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup Complex Filter
  Topology OnePoint ConjAct
open TauTrack.Manin TauTrack.ElevenFive TauTrack.S73.ElevenFour
open scoped MatrixGroups Real Manifold Pointwise PeriodPair

namespace TauTrack.Szpiro.X0Eleven

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## The Eichler integral `𝓔(τ) = 2πi ∫_{i∞}^τ f(z) dz` -/

/-- The Eichler integral of `f = η(z)²η(11z)²`, `𝓔(τ) = 2πi ∫_{i∞}^τ f(z) dz = ∑ (aₙ/n) qⁿ`
(TauCeti's normalization, `D𝓔 = f`). -/
noncomputable abbrev eich : ℍ → ℂ := eichlerIntegral 1 1 eta11Form

theorem mdiff_eich : MDiff eich :=
  mdifferentiable_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex eta11Form one_mem_strictPeriods_Γ₁₁)
    (ModularFormClass.holo eta11Form) (ModularFormClass.bdd_at_infty eta11Form) 1

open Derivative in
theorem D_eich (τ : ℍ) : D eich τ = eta11Form τ := by
  have h := congrFun (TauCeti.CuspFormClass.iterate_normalizedDerivOfComplex_eichlerIntegral
    eta11Form one_pos one_mem_strictPeriods_Γ₁₁ 0) τ
  simpa only [zero_add, Function.iterate_one] using h

theorem tendsto_eich : Tendsto eich atImInfty (𝓝 0) :=
  isZeroAtImInfty_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex eta11Form one_mem_strictPeriods_Γ₁₁)
    (ModularFormClass.holo eta11Form) (ModularFormClass.bdd_at_infty eta11Form) 0

/-- **Eichler's transformation law**: `𝓔(στ) = 𝓔(τ) + 2πi ∫_{σ⁻¹ i∞}^{i∞} f(z) dz` on
`Γ₀(11)`. -/
theorem eich_smul {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 11) (τ : ℍ) :
    eich (σ • τ) = eich τ + 2 * π * I * cuspIntegral eta11Form (mapGL ℚ σ⁻¹ • ∞) ∞ := by
  have := TauCeti.CuspFormClass.eichlerIntegral_slash_apply_of_mem (n := 0) (by norm_num)
    eta11Form one_pos one_mem_strictPeriods_Γ₁₁ (Subgroup.mem_map_of_mem _ hσ) τ
  simp only [zero_add, CharP.cast_eq_zero, neg_zero, pow_one, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_zero, mul_one] at this
  rw [slash_zero_apply] at this
  show eichlerIntegral 1 1 eta11Form (σ • τ) = eichlerIntegral 1 1 eta11Form τ + _
  rw [this]
  ring

/-- **The value of `𝓔` at the cusp `σ i∞`**: `𝓔(στ) → 2πi ∫_{i∞}^{σ i∞} f(z) dz` as `τ → i∞`.
Proof: `𝓔 ∘ σ` is the Eichler integral of the translate `f ∣ σ` (which tends to `0`) plus
`2πi ∫_{σ⁻¹ i∞}^{i∞} (f ∣ σ)(z) dz = 2πi ∫_{i∞}^{σ i∞} f(z) dz` (TauCeti's
`eichlerIntegral_slash_apply` and `cuspIntegral_slash`). -/
theorem tendsto_eich_smul (σ : SL(2, ℤ)) :
    Tendsto (fun τ ↦ eich (σ • τ)) atImInfty (𝓝 (2 * π * I * period11 σ)) := by
  let Γ' := toConjAct (mapGL ℝ σ)⁻¹ • Γ₁₁
  have : Γ'.IsArithmetic := by
    simpa [Γ', ← (Rat.castHom ℝ).algebraMap_toAlgebra, map_inv, map_mapGL]
      using Subgroup.IsArithmetic.conj Γ₁₁ (mapGL ℚ σ)⁻¹
  let f' := _root_.CuspForm.translate eta11Form (mapGL ℝ σ)
  have hf' : ⇑f' = ⇑eta11Form ∣[(2 : ℤ)] σ := by
    rw [CuspForm.coe_translate, ModularForm.SL_slash,
      Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  have hE : ∀ τ : ℍ, eich (σ • τ) = eichlerIntegral Γ'.strictWidthInfty 1 f' τ +
      2 * π * I * cuspIntegral f' (mapGL ℚ σ⁻¹ • ∞) ∞ := by
    intro τ
    have := TauCeti.CuspFormClass.eichlerIntegral_slash_apply (n := 0) (by norm_num) eta11Form
      one_pos one_mem_strictPeriods_Γ₁₁ f' Γ'.strictWidthInfty_pos
      Γ'.strictWidthInfty_mem_strictPeriods σ hf' τ
    simp only [zero_add, CharP.cast_eq_zero, neg_zero, pow_one, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one] at this
    rw [slash_zero_apply] at this
    show eichlerIntegral 1 1 eta11Form (σ • τ) = _
    rw [this]
    ring
  have hc : cuspIntegral f' (mapGL ℚ σ⁻¹ • ∞) ∞ = period11 σ := by
    rw [hf', ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      ← ModularForm.rat_slash_mapGL, cuspIntegral_slash _ (det_mapGL_pos σ), ← mul_smul,
      ← map_mul, mul_inv_cancel, map_one, one_smul, period11]
  have h0 : Tendsto (eichlerIntegral Γ'.strictWidthInfty 1 f') atImInfty (𝓝 0) :=
    isZeroAtImInfty_eichlerIntegral Γ'.strictWidthInfty_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f' Γ'.strictWidthInfty_mem_strictPeriods)
      (ModularFormClass.holo f') (ModularFormClass.bdd_at_infty f') 0
  simp only [hE]
  rw [← hc]
  have h1 := h0.add_const (2 * π * I * cuspIntegral f' (mapGL ℚ σ⁻¹ • ∞) ∞)
  rwa [zero_add] at h1

/-! ## Coset representatives: `SL(2, ℤ) = Γ₀(11) ∪ Γ₀(11)·S·⟨T⟩` -/

/-- Every `σ ∈ SL(2, ℤ)` lies in `Γ₀(11)` or in `Γ₀(11)·S·T^j` for some `j`: the two cusps
`∞` and `0` of `Γ₀(11)`. -/
theorem mem_Gamma0_or (σ : SL(2, ℤ)) :
    σ ∈ Gamma0 11 ∨ ∃ γ ∈ Gamma0 11, ∃ j : ℤ, σ = γ * S * T ^ j := by
  by_cases h : ((σ 1 0 : ℤ) : ZMod 11) = 0
  · exact Or.inl (Gamma0_mem.mpr h)
  right
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  set j : ℤ := ((((σ 1 1 : ℤ) : ZMod 11) * ((σ 1 0 : ℤ) : ZMod 11)⁻¹).val : ℤ) with hj
  refine ⟨σ * T ^ (-j) * S⁻¹, ?_, j, by group⟩
  rw [Gamma0_mem]
  have hjc : ((j : ℤ) : ZMod 11) = ((σ 1 1 : ℤ) : ZMod 11) * ((σ 1 0 : ℤ) : ZMod 11)⁻¹ := by
    rw [hj, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hentry : (σ * T ^ (-j) * S⁻¹) 1 0 = σ 1 0 * j - σ 1 1 := by
    have hS : ((S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_S, Matrix.adjugate_fin_two]
      simp
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hS,
      ModularGroup.coe_T_zpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hentry]
  push_cast
  rw [hjc]
  field_simp
  ring

/-! ## The two lattices -/

/-- A period pair for 11a1 with **`g₂ = 124/3`, `g₃ = 2501/27`**: the period lattice of `E11C`
is `Λ.lattice` for some `Λ` and a change of variables with `u = 1`, which preserves
`c₄ = 12g₂ = 496` and `c₆ = 216g₃ = 20008`. -/
theorem exists_periodPair_E11C :
    ∃ Λ : PeriodPair, Λ.lattice = E11C.periodLattice ∧ Λ.g₂ = 124 / 3 ∧ Λ.g₃ = 2501 / 27 := by
  obtain ⟨Λ, hΛ⟩ := WeierstrassCurve.exists_periodPair_lattice_eq_periodLattice (E := E11C)
  obtain ⟨C, hu, hC⟩ := WeierstrassCurve.periodLattice_eq_iff.mp hΛ.symm
  have h4 := congrArg WeierstrassCurve.c₄ hC
  have h6 := congrArg WeierstrassCurve.c₆ hC
  rw [WeierstrassCurve.variableChange_c₄, hu] at h4
  rw [WeierstrassCurve.variableChange_c₆, hu] at h6
  simp [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, E11C, S48.E11Q, WeierstrassCurve.baseChange] at h4 h6
  refine ⟨Λ, hΛ, ?_, ?_⟩
  · linear_combination h4 / 12
  · linear_combination h6 / 216

/-- **`2πi·Λ_f` as a period pair**: `ω₁ = 2πi·5I₀`, `ω₂ = 2πi·w`. -/
noncomputable def Lf : PeriodPair where
  ω₁ := 2 * π * I * periodBasis 0
  ω₂ := 2 * π * I * periodBasis 1
  indep := by
    have hb : LinearIndependent ℝ ![periodBasis 0, periodBasis 1] := by
      convert periodBasis.linearIndependent using 1
      ext i
      fin_cases i <;> rfl
    rw [LinearIndependent.pair_iff] at hb ⊢
    intro s t hst
    apply hb s t
    have h : (2 * π * I : ℂ) * (s • periodBasis 0 + t • periodBasis 1) = 0 := by
      rw [← hst]
      simp only [Complex.real_smul]
      ring
    exact (mul_eq_zero.mp h).resolve_left two_pi_I_ne_zero

theorem Lf_lattice : Lf.lattice = (2 * π * I : ℂ) • periodLatticeℤ := by
  ext z
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp only [PeriodPair.lattice, Submodule.mem_span_pair, periodLatticeℤ,
    Submodule.mem_span_range_iff_exists_fun, Fin.sum_univ_two]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a • periodBasis 0 + b • periodBasis 1, ⟨![a, b], by simp⟩, ?_⟩
    simp only [Lf, smul_eq_mul, zsmul_eq_mul]
    ring
  · rintro ⟨y, ⟨c, rfl⟩, rfl⟩
    refine ⟨c 0, c 1, ?_⟩
    simp only [Lf, smul_eq_mul, zsmul_eq_mul]
    ring

/-- `2πi` times a period of `f` lies in `2πi·Λ_f`. -/
theorem two_pi_I_mul_mem_Lf {y : ℂ} (hy : y ∈ periodLattice11) :
    2 * π * I * y ∈ Lf.lattice := by
  rw [Lf_lattice]
  have hy' : y ∈ periodLatticeℤ := by
    rw [← Submodule.mem_toAddSubgroup, periodLatticeℤ_toAddSubgroup]
    exact hy
  exact Submodule.smul_mem_pointwise_smul y _ _ hy'

/-- The jump `2πi ∫_{σ⁻¹ i∞}^{i∞} f` of `𝓔` under `σ ∈ Γ₀(11)` lies in `2πi·Λ_f`. -/
theorem jump_mem_Lf {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 11) :
    2 * π * I * cuspIntegral eta11Form (mapGL ℚ σ⁻¹ • ∞) ∞ ∈ Lf.lattice := by
  have h := two_pi_I_mul_mem_Lf (period11_mem (Subgroup.inv_mem _ hσ))
  rw [period11] at h
  rw [cuspIntegral_symm, mul_neg]
  exact neg_mem h

/-! ## The lift `τ ↦ 𝓔(τ)` to `ℂ/Λ_E` -/

theorem deriv_comp_ofComplex (F : ℍ → ℂ) (τ : ℍ) :
    deriv (F ∘ ofComplex) (τ : ℂ) = 2 * π * I * Derivative.normalizedDerivOfComplex F τ := by
  simp only [Derivative.normalizedDerivOfComplex]
  field_simp

theorem deriv_eich_ne_zero {z : ℂ} (hz : 0 < z.im) : deriv (eich ∘ ofComplex) z ≠ 0 := by
  have e2 := deriv_comp_ofComplex eich (ofComplex z)
  rw [show ((ofComplex z : ℍ) : ℂ) = z by rw [ofComplex_apply_of_im_pos hz]] at e2
  rw [e2, D_eich]
  exact mul_ne_zero two_pi_I_ne_zero (eta11Form_ne_zero' _)

theorem exists_Q_ne_zero : ∃ τ, Q τ ≠ 0 := by
  by_contra! h
  have hG : ⇑G8 = 0 := by
    funext τ
    rcases div_eq_zero_iff.mp (h τ) with h1 | h1
    · exact h1
    · exact absurd ((pow_eq_zero_iff (by norm_num)).mp h1) (gF_ne_zero τ)
  have h1 := coeff_G8_le 1 (by norm_num)
  rw [show G8T 1 = -2 by decide, hG, UpperHalfPlane.qExpansion_zero] at h1
  norm_num at h1

section Lift

variable {Λ : PeriodPair} (h₂ : Λ.g₂ = 124 / 3) (h₃ : Λ.g₃ = 2501 / 27)
include h₂ h₃

/-- **The elliptic logarithm of `(P, Q)` is the Eichler integral**: for a lattice `Λ_E` with
`g₂ = 124/3`, `g₃ = 2501/27`, `𝓔(τ) ∉ Λ_E` and `(℘, ℘')(𝓔(τ)) = (P, Q)(τ)` on `ℍ`. -/
theorem lift_eich (τ : ℍ) : eich τ ∉ Λ.lattice ∧ ℘[Λ] (eich τ) = P τ ∧ ℘'[Λ] (eich τ) = Q τ := by
  have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hP := UpperHalfPlane.mdifferentiable_iff.mp mdiff_P
  have hQ := UpperHalfPlane.mdifferentiable_iff.mp mdiff_Q
  have hE := UpperHalfPlane.mdifferentiable_iff.mp mdiff_eich
  have hof : ∀ z : ℂ, 0 < z.im → ((ofComplex z : ℍ) : ℂ) = z := fun z hz ↦ by
    rw [ofComplex_apply_of_im_pos hz]
  have hdP : ∀ z ∈ {z : ℂ | 0 < z.im},
      deriv (P ∘ ofComplex) z = deriv (eich ∘ ofComplex) z * (Q ∘ ofComplex) z := by
    intro z hz
    have e1 := deriv_comp_ofComplex P (ofComplex z)
    have e2 := deriv_comp_ofComplex eich (ofComplex z)
    rw [hof z hz] at e1 e2
    rw [e1, e2, D_P, D_eich, Function.comp_apply]
    have hg : gF (ofComplex z) = eta11Form (ofComplex z) := rfl
    rw [hg]
    ring
  have hdE : ∀ z ∈ {z : ℂ | 0 < z.im}, deriv (eich ∘ ofComplex) z ≠ 0 :=
    fun _ hz ↦ deriv_eich_ne_zero hz
  have hcurve : ∀ z ∈ {z : ℂ | 0 < z.im}, (Q ∘ ofComplex) z ^ 2 =
      4 * (P ∘ ofComplex) z ^ 3 - Λ.g₂ * (P ∘ ofComplex) z - Λ.g₃ := by
    intro z _
    rw [h₂, h₃]
    exact curve_PQ _
  obtain ⟨τ₀, hτ₀⟩ := exists_Q_ne_zero
  have hz₀ : (τ₀ : ℂ) ∈ {z : ℂ | 0 < z.im} := τ₀.im_pos
  have hqc : ContinuousAt (Q ∘ ofComplex) τ₀ :=
    (hQ.differentiableAt (hUo.mem_nhds hz₀)).continuousAt
  obtain ⟨c, hc⟩ := CurveLift.exists_lift Λ hUo hUc hP hE hcurve hdP hdE hz₀ hqc
    (by simpa [ofComplex_apply] using hτ₀)
  have hcτ : ∀ τ : ℍ, eich τ + c ∉ Λ.lattice ∧ ℘[Λ] (eich τ + c) = P τ ∧
      ℘'[Λ] (eich τ + c) = Q τ := by
    intro τ
    simpa [ofComplex_apply] using hc τ τ.im_pos
  -- `c ∈ Λ`: otherwise `℘(𝓔 + c)` would stay bounded at `i∞`, where `P` has a pole
  have hcΛ : c ∈ Λ.lattice := by
    by_contra hcn
    have h0 : Tendsto (fun τ ↦ eich τ + c) atImInfty (𝓝 c) := by
      simpa using tendsto_eich.add_const c
    have h1 := ((Λ.analyticOnNhd_weierstrassP c hcn).continuousAt.tendsto.comp h0).norm
    have h2 : Tendsto (fun τ ↦ ‖P τ‖) atImInfty (𝓝 ‖℘[Λ] c‖) :=
      h1.congr fun τ ↦ by simp [(hcτ τ).2.1]
    exact not_tendsto_atTop_of_tendsto_nhds h2 tendsto_norm_P
  obtain ⟨h1, h2, h3⟩ := hcτ τ
  refine ⟨fun h ↦ h1 (add_mem h hcΛ), ?_, ?_⟩
  · exact (Λ.weierstrassP_add_coe (eich τ) ⟨c, hcΛ⟩).symm.trans h2
  · exact (Λ.derivWeierstrassP_add_coe (eich τ) ⟨c, hcΛ⟩).symm.trans h3

/-- **`2πi·Λ_f ⊆ Λ_E`**: `(℘, ℘')(𝓔(στ)) = (P, Q)(στ) = (P, Q)(τ) = (℘, ℘')(𝓔(τ))`, so the jump
`𝓔(στ) − 𝓔(τ)` of `σ ∈ Γ₀(11)` is a period of `Λ_E`. -/
theorem Lf_le : Lf.lattice ≤ Λ.lattice := by
  have hjump : ∀ σ ∈ Gamma0 11, 2 * π * I * cuspIntegral eta11Form (mapGL ℚ σ⁻¹ • ∞) ∞ ∈
      Λ.lattice := by
    intro σ hσ
    have τ : ℍ := UpperHalfPlane.I
    obtain ⟨a1, a2, a3⟩ := lift_eich h₂ h₃ (σ • τ)
    obtain ⟨b1, b2, b3⟩ := lift_eich h₂ h₃ τ
    have h := CurveLift.sub_mem_lattice_of_eq Λ a1 b1 (by rw [a2, b2, P_smul hσ])
      (by rw [a3, b3, Q_smul hσ])
    rwa [eich_smul hσ, add_sub_cancel_left] at h
  intro z hz
  rw [Lf_lattice] at hz
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hy' : y ∈ periodLattice11 := by
    rw [← periodLatticeℤ_toAddSubgroup]
    exact hy
  obtain ⟨γ, hγ, rfl⟩ := hy'
  have h := neg_mem (hjump γ⁻¹ (Subgroup.inv_mem _ hγ))
  rw [inv_inv, cuspIntegral_symm, mul_neg, neg_neg] at h
  exact h

end Lift

/-! ## Index one: a modular function of weight `0` -/

/-- `℘_Λ − ℘_{Λ'} = ℘_{Λ∖0} − ℘_{Λ'∖0}`: the double poles at `0` cancel. -/
theorem weierstrassP_sub_weierstrassP (L L' : PeriodPair) (z : ℂ) :
    ℘[L] z - ℘[L'] z = L.weierstrassPExcept 0 z - L'.weierstrassPExcept 0 z := by
  have a := L.weierstrassPExcept_def 0 z
  have b := L'.weierstrassPExcept_def 0 z
  simp only [ZeroMemClass.coe_zero] at a b
  rw [a, b]
  ring

theorem weierstrassPExcept_zero_zero (L : PeriodPair) : L.weierstrassPExcept 0 0 = 0 := by
  simp [PeriodPair.weierstrassPExcept]

/-- The cusp `0` of `Γ₀(11)` is the Fricke image of `∞`: `S·τ = W₁₁·(τ/11)`. -/
theorem S_smul_eq_frickeGL_smul (τ : ℍ) : S • τ = frickeGL ℝ 11 • div11 τ := by
  rw [frickeGL_smul_eq_S_smul]
  congr 1
  apply UpperHalfPlane.ext
  simp only [coe_pos_real_smul, Complex.real_smul, coe_div11]
  push_cast
  ring

theorem tendsto_div11 : Tendsto div11 atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have h : Tendsto (fun τ : ℍ ↦ τ.im / 11) (comap UpperHalfPlane.im atTop) atTop :=
    tendsto_comap.atTop_div_const (by norm_num)
  simpa [Function.comp_def, im_div11] using h

/-- **`P` is finite at the cusp `0`**. -/
theorem isBoundedAtImInfty_P_S : IsBoundedAtImInfty (fun τ ↦ P (S • τ)) := by
  have hX : IsBoundedAtImInfty (fun τ ↦ X (S • τ)) := by
    simp only [S_smul_eq_frickeGL_smul]
    exact isBoundedAtImInfty_X_fricke.comp_tendsto tendsto_div11
  have h := hX.add (Filter.const_boundedAtFilter atImInfty (-(1 / 3) : ℂ))
  have e : (fun τ ↦ P (S • τ)) = (fun τ ↦ X (S • τ)) + Function.const ℍ (-(1 / 3) : ℂ) := by
    funext τ
    simp only [P, X, Pi.add_apply, Function.const_apply]
    ring
  rw [e]
  exact h

/-- `h(τ) = ℘_{2πiΛ_f}(𝓔(τ)) − ℘_{Λ_E}(𝓔(τ))`. -/
noncomputable def hdiff (Λ : PeriodPair) (τ : ℍ) : ℂ := ℘[Lf] (eich τ) - ℘[Λ] (eich τ)

/-- `h → 0` at `i∞`: `𝓔 → 0` and `℘_{Λ∖0} − ℘_{Λ'∖0}` is continuous at `0` with value `0`. -/
theorem tendsto_hdiff (Λ : PeriodPair) : Tendsto (hdiff Λ) atImInfty (𝓝 0) := by
  have h1 := ((Lf.analyticAt_weierstrassPExcept 0).continuousAt.tendsto.comp tendsto_eich).sub
    ((Λ.analyticAt_weierstrassPExcept 0).continuousAt.tendsto.comp tendsto_eich)
  rw [weierstrassPExcept_zero_zero, weierstrassPExcept_zero_zero, sub_zero] at h1
  refine h1.congr fun τ ↦ ?_
  simp only [Function.comp_apply, hdiff]
  rw [weierstrassP_sub_weierstrassP]

section Index

variable {Λ : PeriodPair} (h₂ : Λ.g₂ = 124 / 3) (h₃ : Λ.g₃ = 2501 / 27)
include h₂ h₃

theorem eich_notMem_Lf (τ : ℍ) : eich τ ∉ Lf.lattice :=
  fun h ↦ (lift_eich h₂ h₃ τ).1 (Lf_le h₂ h₃ h)

theorem hdiff_smul {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 11) (τ : ℍ) :
    hdiff Λ (σ • τ) = hdiff Λ τ := by
  have hl := jump_mem_Lf hσ
  have e1 : ℘[Lf] (eich τ + 2 * π * I * cuspIntegral eta11Form (mapGL ℚ σ⁻¹ • ∞) ∞) =
      ℘[Lf] (eich τ) := Lf.weierstrassP_add_coe (eich τ) ⟨_, hl⟩
  have e2 : ℘[Λ] (eich τ + 2 * π * I * cuspIntegral eta11Form (mapGL ℚ σ⁻¹ • ∞) ∞) =
      ℘[Λ] (eich τ) := Λ.weierstrassP_add_coe (eich τ) ⟨_, Lf_le h₂ h₃ hl⟩
  rw [hdiff, hdiff, eich_smul hσ, e1, e2]

theorem mdiff_hdiff : MDiff (hdiff Λ) := by
  intro τ
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have h1 : DifferentiableAt ℂ (eich ∘ ofComplex) (τ : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (mdiff_eich τ)
  have hc : (eich ∘ ofComplex) (τ : ℂ) = eich τ := by simp [ofComplex_apply]
  have hL : DifferentiableAt ℂ ℘[Lf] ((eich ∘ ofComplex) (τ : ℂ)) := by
    rw [hc]
    exact Lf.differentiableOn_weierstrassP.differentiableAt
      (Lf.isClosed_lattice.isOpen_compl.mem_nhds (eich_notMem_Lf h₂ h₃ τ))
  have hΛ : DifferentiableAt ℂ ℘[Λ] ((eich ∘ ofComplex) (τ : ℂ)) := by
    rw [hc]
    exact Λ.differentiableOn_weierstrassP.differentiableAt
      (Λ.isClosed_lattice.isOpen_compl.mem_nhds (lift_eich h₂ h₃ τ).1)
  exact (hL.comp (τ : ℂ) h1).sub (hΛ.comp (τ : ℂ) h1)

/-- `h` is bounded at the cusp `0`: there `𝓔(Sτ) → κ` with `κ ∉ Λ_E` (else `P(Sτ) = ℘(𝓔(Sτ))`
would blow up, but `P` is finite at `0`). -/
theorem isBoundedAtImInfty_hdiff_S : IsBoundedAtImInfty (fun τ ↦ hdiff Λ (S • τ)) := by
  have hκ := tendsto_eich_smul S
  set κ := 2 * π * I * period11 S
  have hκΛ : κ ∉ Λ.lattice := by
    intro hκ'
    have h1 : Tendsto (fun τ ↦ eich (S • τ)) atImInfty (𝓝[≠] κ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hκ, Eventually.of_forall fun τ h ↦
        (lift_eich h₂ h₃ (S • τ)).1 (by rw [Set.mem_singleton_iff.mp h]; exact hκ')⟩
    have h2 := tendsto_norm_atTop_iff_cobounded.mpr
      ((CurveLift.tendsto_weierstrassP_cobounded Λ hκ').comp h1)
    obtain ⟨C, hC⟩ := isBoundedAtImInfty_P_S.bound
    obtain ⟨τ, hτ1, hτ2⟩ := (hC.and (h2.eventually_gt_atTop (C * 1))).exists
    simp only [Function.comp_apply, (lift_eich h₂ h₃ _).2.1, Pi.one_apply, norm_one] at hτ1 hτ2
    linarith
  have hκL : κ ∉ Lf.lattice := fun h ↦ hκΛ (Lf_le h₂ h₃ h)
  have h := ((Lf.analyticOnNhd_weierstrassP κ hκL).continuousAt.tendsto.comp hκ).sub
    ((Λ.analyticOnNhd_weierstrassP κ hκΛ).continuousAt.tendsto.comp hκ)
  exact h.isBigO_one ℝ

/-- **`h ≡ 0`**: `h` is a modular function of weight `0` for `Γ₀(11)`, holomorphic on `ℍ`
(`𝓔(τ) ∉ Λ_E ⊇ 2πiΛ_f`), bounded at both cusps `∞` and `0`, so constant (Mathlib's
`ModularForm.eq_const_of_weight_zero`), and the constant is its value `0` at `i∞`. -/
theorem hdiff_eq_zero (τ : ℍ) : hdiff Λ τ = 0 := by
  let Φ : ModularForm Γ₁₁ 0 := {
    toFun := hdiff Λ
    slash_action_eq' := by
      rintro γ ⟨σ, hσ, rfl⟩
      rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
      funext τ
      rw [slash_zero_apply]
      exact hdiff_smul h₂ h₃ hσ τ
    holo' := mdiff_hdiff h₂ h₃
    bdd_at_cusps' := by
      intro c hc
      have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
      obtain ⟨σ, hσ⟩ := isCusp_SL2Z_iff'.mp hc'
      refine (isBoundedAt_iff_exists_SL2Z hc').mpr ⟨σ, hσ.symm, ?_⟩
      rcases mem_Gamma0_or σ with hσ0 | ⟨γ, hγ, j, rfl⟩
      · have e : hdiff Λ ∣[(0 : ℤ)] σ = hdiff Λ :=
          funext fun τ ↦ by rw [slash_zero_apply, hdiff_smul h₂ h₃ hσ0]
        rw [e]
        exact (tendsto_hdiff Λ).isBigO_one ℝ
      · have e : hdiff Λ ∣[(0 : ℤ)] (γ * S * T ^ j) =
            (fun τ ↦ hdiff Λ (S • τ)) ∣[(0 : ℤ)] (T ^ j) := by
          funext τ
          rw [slash_zero_apply, slash_zero_apply, mul_smul, mul_smul, hdiff_smul h₂ h₃ hγ]
        rw [e, ModularForm.SL_slash]
        refine UpperHalfPlane.IsBoundedAtImInfty.slash 0 ?_ (isBoundedAtImInfty_hdiff_S h₂ h₃)
        rw [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
        show algebraMap ℤ ℝ ((T ^ j : SL(2, ℤ)) 1 0) = 0
        rw [ModularGroup.coe_T_zpow]
        simp }
  obtain ⟨C, hC⟩ := ModularForm.eq_const_of_weight_zero Φ
  have hΦ : ∀ τ, hdiff Λ τ = C := fun τ ↦ congrFun hC τ
  have hC0 : C = 0 := by
    have h : Tendsto (hdiff Λ) atImInfty (𝓝 C) := by
      rw [show hdiff Λ = fun _ ↦ C from funext hΦ]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h (tendsto_hdiff Λ)
  rw [hΦ, hC0]

end Index

/-! ## `g₂` and `g₃` of `2πi·Λ_f` -/

section Conclusion

variable {Λ : PeriodPair} (h₂ : Λ.g₂ = 124 / 3) (h₃ : Λ.g₃ = 2501 / 27)
include h₂ h₃

/-- `℘_{2πiΛ_f}(𝓔(τ)) = P(τ)`. -/
theorem weierstrassP_Lf_eich (τ : ℍ) : ℘[Lf] (eich τ) = P τ := by
  have h := hdiff_eq_zero h₂ h₃ τ
  rw [hdiff, sub_eq_zero] at h
  rw [h, (lift_eich h₂ h₃ τ).2.1]

/-- `℘'_{2πiΛ_f}(𝓔(τ)) = Q(τ)`, by differentiating `℘_{2πiΛ_f} ∘ 𝓔 = ℘_{Λ_E} ∘ 𝓔`. -/
theorem derivWeierstrassP_Lf_eich (τ : ℍ) : ℘'[Lf] (eich τ) = Q τ := by
  have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hE := UpperHalfPlane.mdifferentiable_iff.mp mdiff_eich
  have h := CurveLift.derivWeierstrassP_comp_eq Lf (L' := Λ) hUo hE
    (fun _ hz ↦ deriv_eich_ne_zero hz) (fun _ _ ↦ eich_notMem_Lf h₂ h₃ _)
    (fun _ _ ↦ (lift_eich h₂ h₃ _).1)
    (fun _ _ ↦ by simp only [Function.comp_apply, weierstrassP_Lf_eich h₂ h₃,
      (lift_eich h₂ h₃ _).2.1])
    (z := τ) τ.im_pos
  simpa [ofComplex_apply, (lift_eich h₂ h₃ τ).2.2] using h

/-- **`g₂(2πiΛ_f) = 124/3` and `g₃(2πiΛ_f) = 2501/27`**: `Q² = 4P³ − g₂P − g₃` holds for both
lattices along the non-constant function `P`. -/
theorem g₂_g₃_Lf : Lf.g₂ = 124 / 3 ∧ Lf.g₃ = 2501 / 27 := by
  have key : ∀ τ, (Lf.g₂ - 124 / 3) * P τ + (Lf.g₃ - 2501 / 27) = 0 := by
    intro τ
    have e := Lf.derivWeierstrassP_sq (eich τ) (eich_notMem_Lf h₂ h₃ τ)
    rw [weierstrassP_Lf_eich h₂ h₃, derivWeierstrassP_Lf_eich h₂ h₃] at e
    linear_combination e - curve_PQ τ
  obtain ⟨τ₂, hτ₂⟩ := (tendsto_norm_P.eventually_gt_atTop ‖P UpperHalfPlane.I‖).exists
  have hne : P UpperHalfPlane.I - P τ₂ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h] at hτ₂
    exact lt_irrefl _ hτ₂
  have hg₂ : Lf.g₂ = 124 / 3 := by
    have h : (Lf.g₂ - 124 / 3) * (P UpperHalfPlane.I - P τ₂) = 0 := by
      linear_combination key UpperHalfPlane.I - key τ₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)
  refine ⟨hg₂, ?_⟩
  have h := key τ₂
  rw [hg₂, sub_self, zero_mul, zero_add] at h
  exact sub_eq_zero.mp h

end Conclusion

/-! ## The cusp `0`: a rational point of order `5` -/

/-- `P(Sτ) → 16 − 1/3 = 47/3` as `τ → i∞`. -/
theorem tendsto_P_S : Tendsto (fun τ ↦ P (S • τ)) atImInfty (𝓝 (47 / 3)) := by
  have h := (tendsto_X_fricke.comp tendsto_div11).sub_const (1 / 3 : ℂ)
  rw [show (16 : ℂ) - 1 / 3 = 47 / 3 by norm_num] at h
  refine h.congr fun τ ↦ ?_
  simp only [Function.comp_apply, P, X, S_smul_eq_frickeGL_smul]

theorem period11_S : period11 S = -cuspIntegral eta11Form 𝟎 ∞ := by
  rw [period11, mapGL_smul_infty' S, ← cuspIntegral_symm]
  simp [ModularGroup.coe_S]

section CuspZero

variable {Λ : PeriodPair} (h₂ : Λ.g₂ = 124 / 3) (h₃ : Λ.g₃ = 2501 / 27)
include h₂ h₃

/-- **The cusp `0` goes to a point of order `5`.** The elliptic logarithm of the cusp `0` is
`κ₀ = 2πi·I₀ = ω₁/5` up to sign, `I₀ = ∫₀^{i∞} f(z) dz`: `κ₀ ∉ 2πiΛ_f`, `5κ₀ = ω₁ ∈ 2πiΛ_f`, and
`℘(κ₀) = 47/3`, that is `x = ℘ + 1/3 = 16`, the abscissa of the rational `5`-torsion points
`(16, 60)` and `(16, −61)` of 11a1. -/
theorem cusp_zero_torsion :
    2 * π * I * cuspIntegral eta11Form 𝟎 ∞ ∉ Lf.lattice ∧
      ℘[Lf] (2 * π * I * cuspIntegral eta11Form 𝟎 ∞) = 47 / 3 ∧
      5 * (2 * π * I * cuspIntegral eta11Form 𝟎 ∞) ∈ Lf.lattice := by
  set κ₀ := 2 * π * I * cuspIntegral eta11Form 𝟎 ∞ with hκ₀
  have hlim : Tendsto (fun τ ↦ eich (S • τ)) atImInfty (𝓝 (-κ₀)) := by
    have h := tendsto_eich_smul S
    rwa [period11_S, mul_neg] at h
  have hP : ∀ τ, ℘[Lf] (eich (S • τ)) = P (S • τ) := fun τ ↦ weierstrassP_Lf_eich h₂ h₃ _
  have hnot : -κ₀ ∉ Lf.lattice := by
    intro hm
    have h1 : Tendsto (fun τ ↦ eich (S • τ)) atImInfty (𝓝[≠] (-κ₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun τ h ↦
        eich_notMem_Lf h₂ h₃ (S • τ) (by rw [Set.mem_singleton_iff.mp h]; exact hm)⟩
    have h2 := tendsto_norm_atTop_iff_cobounded.mpr
      ((CurveLift.tendsto_weierstrassP_cobounded Lf hm).comp h1)
    have h3 : Tendsto (fun τ ↦ ‖P (S • τ)‖) atImInfty (𝓝 ‖(47 / 3 : ℂ)‖) := tendsto_P_S.norm
    exact not_tendsto_atTop_of_tendsto_nhds h3
      (h2.congr fun τ ↦ by rw [Function.comp_apply, hP])
  have hval : ℘[Lf] (-κ₀) = 47 / 3 := by
    have h1 := (Lf.analyticOnNhd_weierstrassP (-κ₀) hnot).continuousAt.tendsto.comp hlim
    exact tendsto_nhds_unique h1 (tendsto_P_S.congr fun τ ↦ (hP τ).symm)
  refine ⟨fun h ↦ hnot (neg_mem h), by rwa [Lf.weierstrassP_neg] at hval, ?_⟩
  have h5 : 5 * κ₀ = Lf.ω₁ := by
    simp only [hκ₀, Lf, coe_periodBasis, Matrix.cons_val_zero]
    ring
  rw [h5]
  exact Lf.ω₁_mem_lattice

end CuspZero

end TauTrack.Szpiro.X0Eleven

namespace TauTrack.Szpiro

open X0Eleven

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-- **The modular parametrization of 11a1, Manin constant `1`**: the period lattice of the
invariant differential `dx/(2y + 1)` of `y² + y = x³ − x² − 10x − 20` is `2πi·Λ_f`, where
`Λ_f = ℤ·5I₀ + ℤ·w` is the period group of `f(z) dz`, `f = η(z)²η(11z)²`, over `Γ₀(11)`.
This discharges `ModularParametrization11`. -/
theorem modularParametrization11 : ModularParametrization11 := by
  obtain ⟨Λ, hΛ, h₂, h₃⟩ := exists_periodPair_E11C
  obtain ⟨g2, g3⟩ := g₂_g₃_Lf h₂ h₃
  show E11C.periodLattice = (2 * π * I : ℂ) • periodLatticeℤ
  rw [← Lf_lattice, ← hΛ, PeriodPair.lattice_eq_iff_g₂_eq_and_g₃_eq]
  exact ⟨h₂.trans g2.symm, h₃.trans g3.symm⟩

/-- The period lattice of 11a1 is spanned by `2πi·5I₀` and `2πi·w`. -/
theorem periodLattice_E11C_eq_Lf : E11C.periodLattice = Lf.lattice := by
  rw [modularParametrization11, Lf_lattice]

/-- **The cusp `0` goes to a point of order `5`** (Ogg's cuspidal class `(0) − (∞)`): its
elliptic logarithm `κ₀ = 2πi·I₀` is not a period of 11a1, `5κ₀` is, and `℘(κ₀) = 47/3`, so the
image has `x = ℘(κ₀) + 1/3 = 16`: it is `(16, 60)` or `(16, −61)`. -/
theorem cusp_zero_order_five :
    2 * π * I * cuspIntegral eta11Form 𝟎 ∞ ∉ E11C.periodLattice ∧
      5 * (2 * π * I * cuspIntegral eta11Form 𝟎 ∞) ∈ E11C.periodLattice ∧
      ℘[Lf] (2 * π * I * cuspIntegral eta11Form 𝟎 ∞) = 47 / 3 := by
  obtain ⟨Λ, -, h₂, h₃⟩ := exists_periodPair_E11C
  obtain ⟨h1, h2, h3⟩ := cusp_zero_torsion h₂ h₃
  rw [periodLattice_E11C_eq_Lf]
  exact ⟨h1, h3, h2⟩

/-- **Zagier's formula at level 11**: `Area(ℂ/Λ_{11a1}) = 4π²⟨f, f⟩`. -/
theorem covolume_periodLattice_E11C_eq :
    ZLattice.covolume E11C.periodLattice =
      4 * π ^ 2 * (CuspForm.peterssonInnerCosets eta11Form eta11Form).re :=
  covolume_periodLattice_E11C modularParametrization11

/-- **The modular degree of 11a1 is `1`**, read through Zagier's formula. -/
theorem zagier_degree_E11C_eq_one :
    4 * π ^ 2 * (CuspForm.peterssonInnerCosets eta11Form eta11Form).re /
      ZLattice.covolume E11C.periodLattice = 1 :=
  zagier_degree_E11C modularParametrization11

/-- **`L(Sym² f, s) → 2π Area(11a1)/11`** as `s → 2⁺`. -/
theorem tendsto_LSeries_symSq11_area_E11C :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ RankinSelberg.symSq11 n) s) (𝓝[>] 2)
      (𝓝 (((2 * π / 11) * ZLattice.covolume E11C.periodLattice : ℝ) : ℂ)) :=
  tendsto_LSeries_symSq11_area modularParametrization11

/-- The same with `11` the conductor of 11a1 from Tate's algorithm. -/
theorem tendsto_LSeries_symSq11_area_conductor_E11C :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ RankinSelberg.symSq11 n) s) (𝓝[>] 2)
      (𝓝 (((2 * π / Ideal.absNorm (WeierstrassCurve.algorithmicConductor ℤ S48.E11Q)) *
        ZLattice.covolume E11C.periodLattice : ℝ) : ℂ)) :=
  tendsto_LSeries_symSq11_area_conductor modularParametrization11

end TauTrack.Szpiro
