import TauCeti.NumberTheory.ModularForms.DedekindEta.LimitFormula
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Algebra.Module.ZLattice.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Reduced
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant
import TauTrack.S73.ChowlaSelbergHeegner
import TauTrack.Szpiro.ModularDegree11

/-!
# The Faltings height of an elliptic curve and Szpiro's inequality

For an elliptic curve `E/ℚ` with global minimal equation, Néron differential `ω` and `τ ∈ ℍ` with
`j(τ) = j(E)`, the Faltings height is (Silverman, *Heights and elliptic curves*, in *Arithmetic
Geometry*, Storrs 1984 (1986), Prop. 1.1; Deligne, Bourbaki 616 (1984))

  `h(E) = −(1/2) log((i/2) ∫_{E(ℂ)} ω ∧ ω̄) = (1/12) log |Δ_min| − (1/12) log(y⁶ |Δ(τ)|) − log 2π`,

and the stable Faltings height, the height after semistable reduction, replaces `|Δ_min|` by the
denominator of `j(E)`. Frey (1987, 1989) read Szpiro's conjecture `|Δ_min| ≪_ε N^{6 + ε}` as a
bound `h(E) ≤ (1/2 + ε) log N + C`: since `y⁶|Δ(τ)|` is bounded on `ℍ`, the height controls the
discriminant. Deligne showed that the stable height is smallest at `j = 0`.

## Normalisation

`faltingsHeightℂ E = −(1/2) log covol(Λ_ω)`, where `Λ_ω` is TauCeti's `periodLattice`, the
lattice of periods of `ω = dx/(2y + a₁x + a₃)`; `(i/2) ∫ ω ∧ ω̄` is the area `covol(Λ_ω)`. With
`(i/2π) ∫ ω ∧ ω̄` instead, every height below increases by `(1/2) log π`. The archimedean term is
`archimedeanTerm τ = −(1/12) log(y⁶ |Δ(τ)|)`, `Δ = η²⁴`, `y = Im τ`, and
`stableFaltingsHeight E = faltingsHeight E + (1/12)(log den j(E) − log |Δ_E|)`.

## Main results

* `archimedeanTerm_eq_logPeriod`, `archimedeanTerm_smul`: `y⁶|Δ(τ)|` is `(y |η(τ)|⁴)⁶`, a function
  of TauCeti's `logPeriod τ = log(4π y |η(τ)|⁴)`, hence `SL(2, ℤ)`-invariant.
* `archimedeanTerm_I`, `archimedeanTerm_ρ`: the values `−(1/2) log(Γ(1/4)⁴/(16π³))` and
  `−(1/2) log(3 Γ(1/3)⁶/(32π⁴))` (Chowla–Selberg, through `S73/ChowlaSelbergHeegner.lean`).
* `faltingsHeightℂ_eq`: **Silverman's formula** `h = (1/12) log |Δ_E| − (1/12) log(y⁶|Δ(τ)|)
  − log 2π` for every `τ` with `j(τ) = j(E)`. Our link: the covolume of `c(ℤτ + ℤ)` is `|c|² y`
  (`covolume_lattice_smul_periodPair`) and `Δ_E = c⁻¹² (2π)¹² Δ(τ)` (TauCeti's uniformization).
* `stableFaltingsHeight_eq`, `stableFaltingsHeight_eq_of_j_eq`: the stable height is a function
  of `j`; `stableFaltingsHeight_eq_faltingsHeight_of_isCoprime`: it is the Faltings height of a
  semistable minimal equation (`gcd(c₄, Δ) = 1`, so `den j = |Δ|`).
* `exists_bound_im_pow_six_mul_norm_discriminant`, `exists_le_stableFaltingsHeight`: `y⁶|Δ|` is
  bounded on `ℍ`, so the stable height is bounded below on all curves over `ℚ`.
* `algorithmicSzpiroConjecture_of_freyHeightConjecture`: **Frey's height conjecture implies
  Szpiro's conjecture** in TauCeti's form `AlgorithmicSzpiroConjecture`.
* `faltingsHeight_E11Q`, `zagier_degree_faltingsHeight_E11Q`,
  `tendsto_LSeries_symSq11_faltingsHeight`: under `ModularParametrization11`
  (`ModularDegree11.lean`), `h(11a1) = −(1/2) log(4π²⟨f, f⟩)`, Zagier's degree formula reads
  `deg φ = 4π²⟨f, f⟩ e^{2h} = 1`, and `L(Sym² f, s) → (2π/11) e^{−2h(11a1)}` as `s → 2⁺`.
* `stableFaltingsHeight_E27Q_eq`, `faltingsHeight_E27Q`: for 27a3 (`j = 0`),
  `h_st = −(1/2) log(3 Γ(1/3)⁶/(32 π⁴)) − log 2π ≈ −1.3211` and `h = (1/12) log 27 + h_st`.
* `im_pow_six_mul_norm_discriminant_le`: under the named input `EpsteinMinimalAtRho`, **the
  global maximum of `y⁶|Δ(τ)|` is `(3 Γ(1/3)⁶/(32 π⁴))⁶`, at `ρ`**; and
  `stableFaltingsHeight_E27Q_le`: **Deligne's minimum**, `h_st(27a3) ≤ h_st(E)` for all `E/ℚ`.

## Named inputs

* `ModularParametrization11` (from `ModularDegree11.lean`).
* `EpsteinMinimalAtRho`: `E(ρ, s) ≤ E(τ, s)` for `s > 1`, where `E(τ, s) = ∑' (y/|mτ + n|²)^s`.
  True: the hexagonal lattice minimises the Epstein zeta function of covolume-one lattices for
  every `s > 0` (Rankin 1953 for `s ≥ 1.035`; Cassels 1959; Ennola 1964 and Diananda 1964 for all
  `s > 0`; Montgomery 1988 for the theta function, which implies it). It does not mention `Δ`,
  `η` or a height; the passage to `y⁶|Δ|` is Kronecker's first limit formula (TauCeti's
  `tendsto_epsteinZeta_sub`). Witness: `scripts/numerics/szpiro_faltings_height.py` evaluates
  `E(τ, s) − E(ρ, s)` through the Fourier expansion of `E(τ, s)` on a grid of the fundamental
  domain and of `s`, and `y⁶|Δ(τ)|` against its value at `ρ`.
* `FreyHeightConjecture` is a conjecture (equivalent to the modified Szpiro conjecture), used
  only as the hypothesis of an implication.

## References

* L. Szpiro, *Discriminant et conducteur des courbes elliptiques*, Astérisque 183 (1990).
* J. Oesterlé, *Nouvelles approches du « théorème » de Fermat*, Sém. Bourbaki 694 (1988).
* G. Frey, *Links between solutions of `A − B = C` and elliptic curves*, LNM 1380 (1989).
* P. Deligne, *Preuve des conjectures de Tate et Shafarevitch*, Sém. Bourbaki 616 (1984).
* J. H. Silverman, *Heights and elliptic curves*, in *Arithmetic Geometry* (Storrs), Springer
  (1986); *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. II (Kronecker's limit
  formula).
* D. Zagier, *Modular parametrizations of elliptic curves*, Canad. Math. Bull. 28 (1985).
* R. A. Rankin, *A minimum problem for the Epstein zeta-function*, Proc. Glasgow Math. Assoc. 1
  (1953); J. W. S. Cassels, *On a problem of Rankin about the Epstein zeta-function*, ibid. 4
  (1959); V. Ennola, *A lemma about the Epstein zeta-function*, ibid. 6 (1964); P. H. Diananda,
  *Notes on two lemmas concerning the Epstein zeta-function*, ibid. 6 (1964); H. L. Montgomery,
  *Minimal theta functions*, Glasgow Math. J. 30 (1988).
-/

open Complex Filter Topology UpperHalfPlane
open scoped Real ModularForm MatrixGroups ComplexConjugate

namespace TauTrack.Szpiro

/-! ### The archimedean term -/

/-- The archimedean term `−(1/12) log(y⁶ |Δ(τ)|)`, `y = Im τ`. -/
noncomputable def archimedeanTerm (τ : ℍ) : ℝ :=
  -(1 / 12) * Real.log (τ.im ^ 6 * ‖ModularForm.discriminant τ‖)

theorem norm_eta_pos (τ : ℍ) : 0 < ‖η (τ : ℂ)‖ :=
  norm_pos_iff.2 (ModularForm.eta_ne_zero τ.2)

theorem im_pow_six_mul_norm_discriminant (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ = (τ.im * ‖η (τ : ℂ)‖ ^ 4) ^ 6 := by
  simp only [ModularForm.discriminant, norm_pow]
  ring

theorem im_pow_six_mul_norm_discriminant_pos (τ : ℍ) :
    0 < τ.im ^ 6 * ‖ModularForm.discriminant τ‖ := by
  have := norm_eta_pos τ
  have := τ.im_pos
  rw [im_pow_six_mul_norm_discriminant]
  positivity

theorem archimedeanTerm_eq (τ : ℍ) :
    archimedeanTerm τ = -(1 / 2) * Real.log (τ.im * ‖η (τ : ℂ)‖ ^ 4) := by
  rw [archimedeanTerm, im_pow_six_mul_norm_discriminant, Real.log_pow]
  push_cast
  ring

theorem archimedeanTerm_eq_logPeriod (τ : ℍ) :
    archimedeanTerm τ = -(1 / 2) * (logPeriod τ - Real.log (4 * π)) := by
  have h1 : 0 < τ.im * ‖η (τ : ℂ)‖ ^ 4 := by
    have := norm_eta_pos τ
    have := τ.im_pos
    positivity
  rw [archimedeanTerm_eq, logPeriod_def,
    show 4 * π * τ.im * ‖η (τ : ℂ)‖ ^ 4 = (4 * π) * (τ.im * ‖η (τ : ℂ)‖ ^ 4) by ring,
    Real.log_mul (by positivity) h1.ne']
  ring

theorem archimedeanTerm_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    archimedeanTerm (γ • τ) = archimedeanTerm τ := by
  rw [archimedeanTerm_eq_logPeriod, archimedeanTerm_eq_logPeriod, logPeriod_smul]

theorem im_pow_six_mul_norm_discriminant_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).im ^ 6 * ‖ModularForm.discriminant (γ • τ)‖ =
      τ.im ^ 6 * ‖ModularForm.discriminant τ‖ := by
  have h := archimedeanTerm_smul γ τ
  rw [archimedeanTerm, archimedeanTerm] at h
  exact Real.log_injOn_pos (im_pow_six_mul_norm_discriminant_pos _)
    (im_pow_six_mul_norm_discriminant_pos _) (mul_left_cancel₀ (by norm_num) h)

theorem archimedeanTerm_I :
    archimedeanTerm UpperHalfPlane.I =
      -(1 / 2) * Real.log (Real.Gamma (1 / 4) ^ 4 / (16 * π ^ 3)) := by
  rw [archimedeanTerm_eq, UpperHalfPlane.I_im, one_mul, UpperHalfPlane.coe_I,
    TauTrack.S73.ChowlaSelbergHeegner.norm_eta_I_pow_four]

theorem coe_T_smul_ρ :
    ((ModularGroup.T • UpperHalfPlane.ρ : ℍ) : ℂ) = (1 + (√3 : ℂ) * Complex.I) / 2 := by
  rw [modular_T_smul, coe_vadd]
  apply Complex.ext <;> simp [UpperHalfPlane.ρ]
  ring

theorem im_T_smul_ρ : (ModularGroup.T • UpperHalfPlane.ρ).im = √3 / 2 := by
  rw [UpperHalfPlane.im, coe_T_smul_ρ]
  simp

theorem archimedeanTerm_ρ :
    archimedeanTerm UpperHalfPlane.ρ =
      -(1 / 2) * Real.log (3 * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4)) := by
  rw [← archimedeanTerm_smul ModularGroup.T, archimedeanTerm_eq, coe_T_smul_ρ,
    TauTrack.S73.ChowlaSelbergHeegner.norm_eta_rho_pow_four, im_T_smul_ρ]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [show √3 / 2 * (√3 * Real.Gamma (1 / 3) ^ 6 / (16 * π ^ 4)) =
    (√3 * √3) * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4) by ring, h3]

/-! ### The Faltings height of a complex Weierstrass equation -/

/-- The Faltings height of `E/ℂ` relative to its invariant differential `ω = dx/(2y + a₁x + a₃)`,
in the normalisation `h = −(1/2) log((i/2) ∫ ω ∧ ω̄) = −(1/2) log covol(Λ_ω)`. -/
noncomputable def faltingsHeightℂ (E : WeierstrassCurve ℂ) [E.IsElliptic] : ℝ :=
  -(1 / 2) * Real.log (ZLattice.covolume E.periodLattice)

theorem covolume_lattice_smul_periodPair (c : ℂˣ) (τ : ℍ) :
    ZLattice.covolume (c • τ.periodPair).lattice = ‖(c : ℂ)‖ ^ 2 * τ.im := by
  rw [ZLattice.covolume_eq_abs_im _ (c • τ.periodPair).latticeBasis,
    PeriodPair.latticeBasis_zero, PeriodPair.latticeBasis_one, PeriodPair.smul_ω₁,
    PeriodPair.smul_ω₂, periodPair_ω₁, periodPair_ω₂, map_mul, mul_one,
    show conj (c : ℂ) * conj (τ : ℂ) * c = (conj (c : ℂ) * c) * conj (τ : ℂ) by ring,
    Complex.conj_mul', ← ofReal_pow, im_ofReal_mul, conj_im, mul_neg, abs_neg]
  exact abs_of_pos (mul_pos (pow_pos (norm_pos_iff.2 c.ne_zero) 2) τ.im_pos)

variable {E : WeierstrassCurve ℂ} [E.IsElliptic]

theorem exists_periodLattice_eq (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    ∃ (c : ℂˣ) (τ : ℍ), E.periodLattice = (c • τ.periodPair).lattice := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  obtain ⟨c, τ, h⟩ := L.exists_lattice_eq_smul_periodPair
  exact ⟨c, τ, hL ▸ h⟩

theorem Δ_eq_of_periodLattice_eq {c : ℂˣ} {τ : ℍ}
    (h : E.periodLattice = (c • τ.periodPair).lattice) :
    E.Δ = (c : ℂ)⁻¹ ^ 12 * ((2 * π) ^ 12 * ModularForm.discriminant τ) := by
  obtain ⟨C, hu, hC⟩ := WeierstrassCurve.periodLattice_eq_iff.1 h
  rw [← hC, WeierstrassCurve.variableChange_Δ, hu, PeriodPair.weierstrassCurve_smul,
    WeierstrassCurve.variableChange_Δ, weierstrassCurve_Δ_periodPair]
  simp

theorem j_eq_of_periodLattice_eq {c : ℂˣ} {τ : ℍ}
    (h : E.periodLattice = (c • τ.periodPair).lattice) :
    TauCeti.ModularForm.j τ = E.j := by
  obtain ⟨C, -, rfl⟩ := WeierstrassCurve.periodLattice_eq_iff.1 h
  rw [WeierstrassCurve.variableChange_j]
  simp only [PeriodPair.weierstrassCurve_smul, WeierstrassCurve.variableChange_j,
    weierstrassCurve_j_periodPair]

theorem exists_j_eq (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    ∃ τ : ℍ, TauCeti.ModularForm.j τ = E.j := by
  obtain ⟨c, τ, h⟩ := exists_periodLattice_eq E
  exact ⟨τ, j_eq_of_periodLattice_eq h⟩

theorem faltingsHeightℂ_eq_of_periodLattice_eq {c : ℂˣ} {τ : ℍ}
    (h : E.periodLattice = (c • τ.periodPair).lattice) :
    faltingsHeightℂ E =
      (1 / 12) * Real.log ‖E.Δ‖ + archimedeanTerm τ - Real.log (2 * π) := by
  have hc : 0 < ‖(c : ℂ)‖ := norm_pos_iff.2 c.ne_zero
  have hy := τ.im_pos
  have hD : 0 < ‖ModularForm.discriminant τ‖ :=
    norm_pos_iff.2 (ModularForm.discriminant_ne_zero τ)
  have hπ : 0 < 2 * π := by positivity
  rw [faltingsHeightℂ, h, covolume_lattice_smul_periodPair, Δ_eq_of_periodLattice_eq h,
    archimedeanTerm, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv,
    show ‖(2 * π : ℂ)‖ = 2 * π by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le],
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv]
  push_cast
  ring

/-- **The Faltings height through `Δ(τ)`** (Silverman, *Heights and elliptic curves*, Prop. 1.1):
for any `τ` with `j(τ) = j(E)`,
`h(E) = (1/12) log |Δ_E| − (1/12) log(y⁶ |Δ(τ)|) − log 2π`. -/
theorem faltingsHeightℂ_eq {τ : ℍ} (hτ : TauCeti.ModularForm.j τ = E.j) :
    faltingsHeightℂ E =
      (1 / 12) * Real.log ‖E.Δ‖ + archimedeanTerm τ - Real.log (2 * π) := by
  obtain ⟨c, τ₀, h⟩ := exists_periodLattice_eq E
  obtain ⟨γ, rfl⟩ :=
    TauCeti.ModularGroup.j_eq_j_iff.1 ((j_eq_of_periodLattice_eq h).trans hτ.symm)
  rw [archimedeanTerm_smul, faltingsHeightℂ_eq_of_periodLattice_eq h]

/-! ### Curves over `ℚ`: the Faltings height and the stable Faltings height -/

/-- The Faltings height of the Weierstrass equation `E/ℚ`, through its complex points. For a
global minimal equation this is the Faltings height of `E`. -/
noncomputable def faltingsHeight (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℝ :=
  faltingsHeightℂ (E.baseChange ℂ)

/-- The stable Faltings height `h(E) + (1/12)(log den j(E) − log |Δ_E|)`. -/
noncomputable def stableFaltingsHeight (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℝ :=
  faltingsHeight E + (1 / 12) * (Real.log E.j.den - Real.log |(E.Δ : ℝ)|)

section Rational

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

theorem j_baseChange_ℂ : (E.baseChange ℂ).j = (E.j : ℂ) :=
  (WeierstrassCurve.map_j (W := E) (algebraMap ℚ ℂ)).trans (eq_ratCast _ _)

omit [E.IsElliptic] in
theorem norm_Δ_baseChange_ℂ : ‖(E.baseChange ℂ).Δ‖ = |(E.Δ : ℝ)| := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_ratCast, norm_ratCast]

theorem exists_j_eq_ratCast (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ τ : ℍ, TauCeti.ModularForm.j τ = (E.j : ℂ) := by
  obtain ⟨τ, hτ⟩ := exists_j_eq (E.baseChange ℂ)
  exact ⟨τ, hτ.trans j_baseChange_ℂ⟩

/-- `h(E) = (1/12) log |Δ_E| − (1/12) log(y⁶|Δ(τ)|) − log 2π` for `j(τ) = j(E)`. -/
theorem faltingsHeight_eq {τ : ℍ} (hτ : TauCeti.ModularForm.j τ = (E.j : ℂ)) :
    faltingsHeight E =
      (1 / 12) * Real.log |(E.Δ : ℝ)| + archimedeanTerm τ - Real.log (2 * π) := by
  rw [faltingsHeight, faltingsHeightℂ_eq (hτ.trans j_baseChange_ℂ.symm), norm_Δ_baseChange_ℂ]

/-- **The stable Faltings height through `j`**:
`h_st(E) = (1/12) log den j(E) − (1/12) log(y⁶|Δ(τ)|) − log 2π` for `j(τ) = j(E)`. -/
theorem stableFaltingsHeight_eq {τ : ℍ} (hτ : TauCeti.ModularForm.j τ = (E.j : ℂ)) :
    stableFaltingsHeight E =
      (1 / 12) * Real.log E.j.den + archimedeanTerm τ - Real.log (2 * π) := by
  rw [stableFaltingsHeight, faltingsHeight_eq hτ]
  ring

/-- The stable Faltings height depends only on `j`: it is the same for all twists and all
models. -/
theorem stableFaltingsHeight_eq_of_j_eq {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    (h : E.j = E'.j) : stableFaltingsHeight E = stableFaltingsHeight E' := by
  obtain ⟨τ, hτ⟩ := exists_j_eq_ratCast E
  rw [stableFaltingsHeight_eq hτ, stableFaltingsHeight_eq (h ▸ hτ), h]

end Rational

/-! ### Semistable equations: `den j = |Δ|` -/

section Coprime

variable (W₀ : WeierstrassCurve ℤ) [(W₀.baseChange ℚ).IsElliptic]

theorem j_baseChange_ℚ :
    (W₀.baseChange ℚ).j = ((W₀.c₄ ^ 3 : ℤ) : ℚ) / ((W₀.Δ : ℤ) : ℚ) := by
  rw [WeierstrassCurve.j_eq]
  have h1 : (W₀.baseChange ℚ).Δ = (W₀.Δ : ℚ) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
  have h2 : (W₀.baseChange ℚ).c₄ = (W₀.c₄ : ℚ) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, eq_intCast]
  rw [h1, h2]
  push_cast
  ring

/-- If `gcd(c₄, Δ) = 1`, the denominator of `j = c₄³/Δ` is `|Δ|`. -/
theorem den_j_baseChange_of_isCoprime (hc : IsCoprime W₀.Δ W₀.c₄) :
    ((W₀.baseChange ℚ).j.den : ℤ) = |W₀.Δ| := by
  have hg : Nat.Coprime (W₀.c₄ ^ 3).natAbs W₀.Δ.natAbs :=
    Int.isCoprime_iff_gcd_eq_one.1 (hc.symm.pow_left)
  have hΔ : W₀.Δ ≠ 0 := by
    intro h0
    rw [h0, isCoprime_zero_left] at hc
    have hu := (W₀.baseChange ℚ).isUnit_Δ
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h0, map_zero] at hu
    exact not_isUnit_zero hu
  rw [j_baseChange_ℚ]
  rcases hΔ.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg, show ((W₀.c₄ ^ 3 : ℤ) : ℚ) / ((W₀.Δ : ℤ) : ℚ) =
      ((-(W₀.c₄ ^ 3) : ℤ) : ℚ) / ((-W₀.Δ : ℤ) : ℚ) by push_cast; rw [neg_div_neg_eq]]
    exact Rat.den_div_eq_of_coprime (by linarith) (by rwa [Int.natAbs_neg, Int.natAbs_neg])
  · rw [abs_of_pos hpos]
    exact Rat.den_div_eq_of_coprime hpos hg

/-- **For a semistable minimal equation the stable height is the Faltings height.** -/
theorem stableFaltingsHeight_eq_faltingsHeight_of_isCoprime (hc : IsCoprime W₀.Δ W₀.c₄) :
    stableFaltingsHeight (W₀.baseChange ℚ) = faltingsHeight (W₀.baseChange ℚ) := by
  have h := den_j_baseChange_of_isCoprime W₀ hc
  have hΔ : ((W₀.baseChange ℚ).Δ : ℝ) = (W₀.Δ : ℝ) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast, Rat.cast_intCast]
  have hden : ((W₀.baseChange ℚ).j.den : ℝ) = |(W₀.Δ : ℝ)| := by
    rw [← Int.cast_abs, ← h]
    rfl
  rw [stableFaltingsHeight, hΔ, hden, sub_self, mul_zero, add_zero]

end Coprime

/-! ### `y⁶|Δ|` is bounded, so the height controls the discriminant -/

/-- `y⁶ |Δ(τ)|` is bounded on `ℍ` (the cusp-form bound `|f(τ)| ≤ C y^{−k/2}` at `k = 12`). -/
theorem exists_bound_im_pow_six_mul_norm_discriminant :
    ∃ C : ℝ, ∀ τ : ℍ, τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound CuspForm.discriminant
  refine ⟨C, fun τ ↦ ?_⟩
  have h := hC τ
  have h6 : τ.im ^ (((12 : ℤ) : ℝ) / 2) = τ.im ^ 6 := by
    rw [show (((12 : ℤ) : ℝ) / 2) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h6, le_div_iff₀ (pow_pos τ.im_pos 6), CuspForm.coe_discriminant] at h
  linarith

/-- The archimedean term is bounded below. -/
theorem exists_le_archimedeanTerm : ∃ A : ℝ, ∀ τ : ℍ, A ≤ archimedeanTerm τ := by
  obtain ⟨C, hC⟩ := exists_bound_im_pow_six_mul_norm_discriminant
  refine ⟨-(1 / 12) * Real.log C, fun τ ↦ ?_⟩
  have := Real.log_le_log (im_pow_six_mul_norm_discriminant_pos τ) (hC τ)
  rw [archimedeanTerm]
  linarith

/-- **The stable Faltings height is bounded below** on all elliptic curves over `ℚ`. -/
theorem exists_le_stableFaltingsHeight :
    ∃ B : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], B ≤ stableFaltingsHeight E := by
  obtain ⟨A, hA⟩ := exists_le_archimedeanTerm
  refine ⟨A - Real.log (2 * π), fun E _ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := exists_j_eq_ratCast E
  rw [stableFaltingsHeight_eq hτ]
  have h1 : 0 ≤ Real.log (E.j.den : ℝ) := Real.log_nonneg (by exact_mod_cast E.j.den_pos)
  linarith [hA τ]

/-- **Frey's height conjecture** (exponent `1/2`): for every `ε > 0` there is `C` with
`h(E) ≤ (1/2 + ε) log N_E + C` for every elliptic curve `E/ℚ`, `h` the Faltings height of the
reduced minimal model. A conjecture, used only as a hypothesis. -/
def FreyHeightConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    faltingsHeight (WeierstrassCurve.reducedMinimalModel E) ≤
      (1 / 2 + ε) * Real.log (Ideal.absNorm (WeierstrassCurve.algorithmicConductor ℤ E)) + C

/-- **Frey's height conjecture implies Szpiro's conjecture** (Frey 1989): with
`12 h(E) = log |Δ_min| − log(y⁶|Δ(τ)|) − 12 log 2π` and `y⁶|Δ(τ)|` bounded,
`h(E) ≤ (1/2 + ε/12) log N + C` gives `|Δ_min| ≤ C' N^{6 + ε}`. -/
theorem algorithmicSzpiroConjecture_of_freyHeightConjecture (h : FreyHeightConjecture) :
    TauCeti.AlgorithmicSzpiroConjecture := by
  obtain ⟨A, hA⟩ := exists_le_archimedeanTerm
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε / 12) (by positivity)
  refine ⟨Real.exp (12 * (C - A + Real.log (2 * π))), fun E _ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := exists_j_eq_ratCast (WeierstrassCurve.reducedMinimalModel E)
  have hF := faltingsHeight_eq hτ
  have hD : (Ideal.absNorm (WeierstrassCurve.minimalDiscriminantIdeal ℤ E) : ℝ) =
      |((WeierstrassCurve.reducedMinimalModel E).Δ : ℝ)| := by
    have := congrArg (Rat.cast : ℚ → ℝ) (WeierstrassCurve.absNorm_minimalDiscriminantIdeal E)
    rwa [Rat.cast_natCast, Rat.cast_abs] at this
  have hN : 0 < (Ideal.absNorm (WeierstrassCurve.algorithmicConductor ℤ E) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.2 (WeierstrassCurve.algorithmicConductor_ne_bot ℤ E))
  have hΔ : 0 < |((WeierstrassCurve.reducedMinimalModel E).Δ : ℝ)| := by
    rw [abs_pos, Rat.cast_ne_zero]
    exact (WeierstrassCurve.reducedMinimalModel E).isUnit_Δ.ne_zero
  have key : Real.log |((WeierstrassCurve.reducedMinimalModel E).Δ : ℝ)| ≤
      12 * (C - A + Real.log (2 * π)) +
        Real.log (Ideal.absNorm (WeierstrassCurve.algorithmicConductor ℤ E)) * (6 + ε) := by
    have h1 := hC E
    have h2 := hA τ
    nlinarith
  rw [hD, Real.rpow_def_of_pos hN, ← Real.exp_add, ← Real.exp_log hΔ]
  exact Real.exp_le_exp.2 key

/-! ### The maximum of `y⁶|Δ|` at `ρ` and Deligne's minimum -/

/-- **Named input: the hexagonal lattice minimises the Epstein zeta function** (Rankin 1953,
Cassels 1959, Ennola 1964, Diananda 1964): `E(ρ, s) ≤ E(τ, s)` for all `τ ∈ ℍ` and `s > 1`, where
`E(τ, s) = ∑ (y/|mτ + n|²)^s` is the Epstein zeta function of the covolume-one lattice
`y^{-1/2}(ℤτ + ℤ)`. -/
def EpsteinMinimalAtRho : Prop :=
  ∀ (τ : ℍ) (s : ℝ), 1 < s → epsteinZeta UpperHalfPlane.ρ s ≤ epsteinZeta τ s

/-- Under `EpsteinMinimalAtRho`, Kronecker's first limit formula gives
`log(4π y |η(τ)|⁴) ≤ log(4π y |η(ρ)|⁴)`. -/
theorem logPeriod_le_logPeriod_ρ (h : EpsteinMinimalAtRho) (τ : ℍ) :
    logPeriod τ ≤ logPeriod UpperHalfPlane.ρ := by
  have hle := le_of_tendsto_of_tendsto (tendsto_epsteinZeta_sub UpperHalfPlane.ρ)
    (tendsto_epsteinZeta_sub τ)
    (eventually_nhdsWithin_of_forall fun s (hs : 1 < s) ↦ by linarith [h τ s hs])
  by_contra hc
  have := mul_lt_mul_of_pos_left (lt_of_not_ge hc) Real.pi_pos
  linarith

theorem archimedeanTerm_ρ_le (h : EpsteinMinimalAtRho) (τ : ℍ) :
    archimedeanTerm UpperHalfPlane.ρ ≤ archimedeanTerm τ := by
  rw [archimedeanTerm_eq_logPeriod, archimedeanTerm_eq_logPeriod]
  linarith [logPeriod_le_logPeriod_ρ h τ]

theorem im_pow_six_mul_norm_discriminant_ρ :
    UpperHalfPlane.ρ.im ^ 6 * ‖ModularForm.discriminant UpperHalfPlane.ρ‖ =
      (3 * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4)) ^ 6 := by
  rw [← im_pow_six_mul_norm_discriminant_smul ModularGroup.T, im_pow_six_mul_norm_discriminant,
    coe_T_smul_ρ, TauTrack.S73.ChowlaSelbergHeegner.norm_eta_rho_pow_four, im_T_smul_ρ]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [show √3 / 2 * (√3 * Real.Gamma (1 / 3) ^ 6 / (16 * π ^ 4)) =
    (√3 * √3) * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4) by ring, h3]

/-- **The global maximum of `y⁶|Δ(τ)|` is at `ρ`**, under `EpsteinMinimalAtRho`:
`y⁶ |Δ(τ)| ≤ (3 Γ(1/3)⁶/(32 π⁴))⁶`. -/
theorem im_pow_six_mul_norm_discriminant_le (h : EpsteinMinimalAtRho) (τ : ℍ) :
    τ.im ^ 6 * ‖ModularForm.discriminant τ‖ ≤ (3 * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4)) ^ 6 := by
  have h1 := archimedeanTerm_ρ_le h τ
  rw [archimedeanTerm, archimedeanTerm] at h1
  rw [← im_pow_six_mul_norm_discriminant_ρ]
  exact (Real.log_le_log_iff (im_pow_six_mul_norm_discriminant_pos τ)
    (im_pow_six_mul_norm_discriminant_pos _)).1 (by linarith)

/-! ### The curves of the corpus -/

section Examples

open TauTrack.S48 TauTrack.Manin

/-- **The Faltings height of 11a1**, under `ModularParametrization11`:
`h(11a1) = −(1/2) log(4π² ⟨f, f⟩)`. -/
theorem faltingsHeight_E11Q (h : ModularParametrization11) :
    faltingsHeight E11Q =
      -(1 / 2) * Real.log (4 * π ^ 2 * (CuspForm.peterssonInnerCosets eta11Form eta11Form).re) := by
  rw [faltingsHeight, faltingsHeightℂ, covolume_periodLattice_E11C h]

theorem stableFaltingsHeight_E11Q : stableFaltingsHeight E11Q = faltingsHeight E11Q :=
  stableFaltingsHeight_eq_faltingsHeight_of_isCoprime _ isCoprime_curve11a2

/-- **Zagier's degree formula through the Faltings height** at level 11:
`deg φ = 4π² ⟨f, f⟩ e^{2 h(E)} = 1`. -/
theorem zagier_degree_faltingsHeight_E11Q (h : ModularParametrization11) :
    4 * π ^ 2 * (CuspForm.peterssonInnerCosets eta11Form eta11Form).re *
      Real.exp (2 * faltingsHeight E11Q) = 1 := by
  have hpos : 0 < 4 * π ^ 2 * (CuspForm.peterssonInnerCosets eta11Form eta11Form).re := by
    have := peterssonInnerCosets_eta11Form_re_pos
    positivity
  rw [faltingsHeight_E11Q h, show 2 * (-(1 / 2) * Real.log (4 * π ^ 2 *
      (CuspForm.peterssonInnerCosets eta11Form eta11Form).re)) = -Real.log (4 * π ^ 2 *
      (CuspForm.peterssonInnerCosets eta11Form eta11Form).re) by ring, Real.exp_neg,
    Real.exp_log hpos]
  exact mul_inv_cancel₀ hpos.ne'

/-- **The symmetric square at the edge through the Faltings height**: under
`ModularParametrization11`, `L(Sym² f, s) → (2π/11) e^{−2 h(11a1)}` as `s → 2⁺`. -/
theorem tendsto_LSeries_symSq11_faltingsHeight (h : ModularParametrization11) :
    Tendsto (fun s : ℝ ↦ LSeries (fun n ↦ RankinSelberg.symSq11 n) s) (𝓝[>] 2)
      (𝓝 (((2 * π / 11) * Real.exp (-2 * faltingsHeight E11Q) : ℝ) : ℂ)) := by
  have hpos : 0 < ZLattice.covolume E11C.periodLattice := by
    rw [covolume_periodLattice_E11C h]
    have := peterssonInnerCosets_eta11Form_re_pos
    positivity
  have he : Real.exp (-2 * faltingsHeight E11Q) = ZLattice.covolume E11C.periodLattice := by
    have h2 : -2 * faltingsHeight E11Q = Real.log (ZLattice.covolume E11C.periodLattice) := by
      rw [faltingsHeight, faltingsHeightℂ]
      ring
    rw [h2, Real.exp_log hpos]
  rw [he]
  exact tendsto_LSeries_symSq11_area h

open TauTrack.S52 TauTrack.S56

theorem c₄_curve27a3 : curve27a3.c₄ = 0 := by
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

theorem j_E27Q : E27Q.j = 0 := by
  rw [j_baseChange_ℚ, c₄_curve27a3]
  simp

/-- **The stable Faltings height of 27a3** (`j = 0`, CM by `ℤ[ρ]`):
`h_st = −(1/12) log(y⁶|Δ(ρ)|) − log 2π = −(1/2) log(3 Γ(1/3)⁶/(32 π⁴)) − log 2π`. -/
theorem stableFaltingsHeight_E27Q :
    stableFaltingsHeight E27Q = archimedeanTerm UpperHalfPlane.ρ - Real.log (2 * π) := by
  rw [stableFaltingsHeight_eq (τ := UpperHalfPlane.ρ)
    (by rw [TauCeti.ModularForm.j_ρ, j_E27Q, Rat.cast_zero]), j_E27Q]
  simp

theorem stableFaltingsHeight_E27Q_eq :
    stableFaltingsHeight E27Q =
      -(1 / 2) * Real.log (3 * Real.Gamma (1 / 3) ^ 6 / (32 * π ^ 4)) - Real.log (2 * π) := by
  rw [stableFaltingsHeight_E27Q, archimedeanTerm_ρ]

/-- **The Faltings height of 27a3**: `h = (1/12) log 27 + h_st`, the additive reduction at `3`
contributing `(1/12) log 3³`. -/
theorem faltingsHeight_E27Q :
    faltingsHeight E27Q = (1 / 12) * Real.log 27 + stableFaltingsHeight E27Q := by
  rw [stableFaltingsHeight, j_E27Q]
  have hΔ : (E27Q.Δ : ℝ) = -27 := by
    show (((curve27a3.map (algebraMap ℤ ℚ)).Δ : ℚ) : ℝ) = -27
    rw [WeierstrassCurve.map_Δ, Δ_curve27a3]
    norm_num
  rw [hΔ]
  norm_num

/-- **Deligne's minimum** (Deligne, Bourbaki 616, 1984): under `EpsteinMinimalAtRho`, the stable
Faltings height over `ℚ` is smallest at `j = 0`: `h_st(27a3) ≤ h_st(E)` for every `E/ℚ`. -/
theorem stableFaltingsHeight_E27Q_le (h : EpsteinMinimalAtRho) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] : stableFaltingsHeight E27Q ≤ stableFaltingsHeight E := by
  obtain ⟨τ, hτ⟩ := exists_j_eq_ratCast E
  rw [stableFaltingsHeight_E27Q, stableFaltingsHeight_eq hτ]
  have h1 : 0 ≤ Real.log (E.j.den : ℝ) := Real.log_nonneg (by exact_mod_cast E.j.den_pos)
  linarith [archimedeanTerm_ρ_le h τ]

end Examples

end TauTrack.Szpiro
