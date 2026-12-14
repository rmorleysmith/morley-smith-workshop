module

public import Mathlib
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Basic
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Gram
public import TauCeti.NumberTheory.ModularForms.DedekindEta.LimitFormula

/-!
# Extremal lattice energies, Montgomery's hexagonal minimum, and Epstein zeta minima: target signatures

**This file is not the roadmap.** The definitive specification is `README.md`. This file states
the roadmap's headline definitions and theorems across Layers 0–5 against the pinned Mathlib and
Tau Ceti libraries, with `sorry` proofs; every definition has a genuine mathematical body.

Stated here:

* **Layer 0 (§§0.1–0.4):** unit-determinant forms `unitDetForms`, determinant normalization
  `unitDetNormalize`, the normalized lattice theta function `formTheta`, the planar parametrization
  `planarForm` and `planarTheta`, the general-rank theta inversion law (`formTheta_inv`) and planar
  self-duality (`planarTheta_inv`), the Epstein zeta series `formEpsteinSeries`, its canonical
  meromorphic continuation `formEpstein` with residue at `s = n / 2`, functional equation
  (`completedFormEpstein_functional_equation`), value `formEpstein A 0 = -1`, planar difference
  formula, and the Kronecker–Mellin identity for `discriminantHeight` and `torusLaplacianDet`.
* **Layer 1 (§§1.1–1.3):** half fundamental domain `halfFundamentalDomain` reduction, cusp
  coercivity, orbifold stationarity at `i` and `ρ`, the square-lattice saddle point
  (`planarTheta_saddle_at_I`), and the shifted 1D theta derivative sign (`deriv_shiftedTheta_neg`).
* **Layer 2 (§§2.1–2.3):** Montgomery's horizontal monotonicity (`deriv_planarTheta_re_neg`),
  vertical boundary monotonicity (`deriv_planarTheta_im_pos_on_half_line`), and global unique
  hexagonal minimum (`planarTheta_rho_le`, `planarTheta_eq_rho_iff`).
* **Layer 3 (§§3.1–3.2):** the Rankin–Cassels–Ennola–Diananda theorem for all `s > 1`
  (`epsteinZeta_rho_le`, `epsteinZeta_eq_rho_iff`) and for all continued `s > 0`, `s ≠ 1`
  (`formEpstein_planar_rho_le_of_pos`), and the unique hexagonal maximum of `(Im τ)⁶ |Δ(τ)|` and
  `det'(Δ_{T_τ})` (`discriminantHeight_le_rho`, `discriminantHeight_eq_rho_iff`,
  `torusLaplacianDet_le_rho`).
* **Layer 4 (§§4.1–4.2):** Tonelli–Laplace lattice energy representation via Tau Ceti's
  `hausdorff_bernstein_widder_onIoi` (`latticeEnergy_eq_integral_theta`), and universal optimality
  (with uniqueness) of `A₂` among covolume-one planar lattices (`planarEnergy_rho_le`,
  `planarEnergy_eq_rho_iff`).
* **Layer 5 (§§5.1–5.4):** exponential curves `expCurve` on `unitDetForms n`, first and second
  variations of `formTheta` and `formEpsteinSeries`, all-shells spherical `2k`-designs via the
  moment criterion of `LatticePackingsAndPerfectForms` §5.2 (`IsShellEvenDesign`,
  `IsAllShellsEvenDesign`), critical-point and asymptotic local minimality theorems, the exact
  Epstein Hessian for all-shells `4`-designs (`secondDeriv_epstein_of_isAllShellsEvenDesign_two`),
  theta Hessian duality (`thetaHessCoeff_inv`), and local universal optimality of `A₂`, `D₄`, `E₈`,
  and the Leech lattice `Λ₂₄`.

Local copies of vocabulary owned by `LatticePackingsAndPerfectForms` (`intCast`, `formMin`, and the
moment form `IsShellEvenDesign` of spherical `2k`-designs) are given inline so that this file
imports no other roadmap.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Filter Set Topology TauCeti
open scoped Real UpperHalfPlane MatrixGroups Matrix NNReal ENNReal ModularForm

namespace TauCetiRoadmap.ExtremalLatticeEnergies

/-! ## Local copies of vocabulary owned by `LatticePackingsAndPerfectForms` -/

section LocalCopies

variable {n : ℕ}

/-- Local copy of `LatticePackingsAndPerfectForms` §0.3: an integer vector `Fin n → ℤ` read in
`Fin n → ℝ`. -/
def intCast (x : Fin n → ℤ) : Fin n → ℝ := fun i => (x i : ℝ)

/-- Local copy of `LatticePackingsAndPerfectForms` §0.5: the dual positive definite form `A⁻¹`. -/
def dualForm (A : PosDefForm n) : PosDefForm n := ⟨A.val⁻¹, A.prop.inv⟩

/-- Local copy of `LatticePackingsAndPerfectForms` §1.1: the minimum `min A = inf {xᵀAx | x ≠ 0}`
of a positive definite real form. -/
def formMin (A : PosDefForm n) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℤ, x ≠ 0 ∧ A.eval (intCast x) = r}

end LocalCopies

/-! ## Layer 0: Lattice theta functions, Epstein zeta functions, and Kronecker's first limit formula -/

section Layer0

variable {n : ℕ}

/-- **0.1.** The hypersurface of unit-determinant positive definite real forms, modelling
`SL_n(ℝ) / SO(n)` inside `PosDefForm n`. -/
def unitDetForms (n : ℕ) : Set (PosDefForm n) :=
  {A : PosDefForm n | A.val.det = 1}

/-- **0.1.** Determinant-one normalization `(det A)^(-1/n) • A` of a positive definite form. -/
def unitDetNormalize (A : PosDefForm n) : PosDefForm n :=
  PosDefForm.smulPos (A.val.det ^ (-(1 : ℝ) / (n : ℝ)))
    (Real.rpow_pos_of_pos A.prop.det_pos _) A

/-- **0.1.** In positive rank, `unitDetNormalize A` has determinant one. -/
theorem unitDetNormalize_mem_unitDetForms (hn : 0 < n) (A : PosDefForm n) :
    unitDetNormalize A ∈ unitDetForms n := by
  sorry

/-- **0.1.** The real-parameter lattice theta function `Θ_A(t) = ∑_{x ∈ ℤⁿ} exp(-π t xᵀ A x)`. -/
def formTheta (A : PosDefForm n) (t : ℝ) : ℝ :=
  ∑' x : Fin n → ℤ, Real.exp (-π * t * A.eval (intCast x))

/-- **0.1.** The theta series `formTheta A t` converges for every `t > 0`. -/
theorem summable_formTheta (A : PosDefForm n) {t : ℝ} (ht : 0 < t) :
    Summable fun x : Fin n → ℤ => Real.exp (-π * t * A.eval (intCast x)) := by
  sorry

/-- **0.1.** `formTheta` is invariant under the right congruence action of `GL_n(ℤ)`. -/
theorem formTheta_actGL (U : GL (Fin n) ℤ) (A : PosDefForm n) (t : ℝ) :
    formTheta (PosDefForm.actGL U A) t = formTheta A t := by
  sorry

/-- **0.1.** The `2 × 2` symmetric matrix `(Im τ)⁻¹ [[|τ|², Re τ], [Re τ, 1]]` of the
covolume-one planar lattice `Λ_τ = (Im τ)^(-1/2) (ℤ τ + ℤ)`. -/
def planarFormMatrix (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![‖(τ : ℂ)‖ ^ 2 / τ.im, τ.re / τ.im; τ.re / τ.im, 1 / τ.im]

/-- **0.1.** `planarFormMatrix τ` is positive definite for every `τ ∈ ℍ`. -/
theorem posDef_planarFormMatrix (τ : ℍ) : (planarFormMatrix τ).PosDef := by
  sorry

/-- **0.1.** The covolume-one planar form `planarForm τ ∈ unitDetForms 2` attached to `τ ∈ ℍ`. -/
def planarForm (τ : ℍ) : PosDefForm 2 :=
  ⟨planarFormMatrix τ, posDef_planarFormMatrix τ⟩

/-- **0.1.** `planarForm τ` has determinant one. -/
theorem planarForm_mem_unitDetForms (τ : ℍ) : planarForm τ ∈ unitDetForms 2 := by
  sorry

/-- **0.1.** Evaluation of `planarForm τ` on integer coordinates `(m, n)` equals
`|m τ + n|² / Im τ`. -/
theorem planarForm_eval (τ : ℍ) (m n : ℤ) :
    (planarForm τ).eval ![(m : ℝ), (n : ℝ)] = ‖(m : ℂ) * (τ : ℂ) + (n : ℂ)‖ ^ 2 / τ.im := by
  sorry

/-- **0.1.** The normalized planar theta function `Θ_τ(t) = ∑_{(m, n) ∈ ℤ²} exp(-π t |m τ + n|² / Im τ)`. -/
def planarTheta (τ : ℍ) (t : ℝ) : ℝ :=
  formTheta (planarForm τ) t

/-- **0.1.** `planarTheta` is invariant under `SL(2, ℤ)`. -/
theorem planarTheta_smul (γ : SL(2, ℤ)) (τ : ℍ) (t : ℝ) :
    planarTheta (γ • τ) t = planarTheta τ t := by
  sorry

/-- **0.2.** General-rank theta inversion law via lattice Poisson summation:
`Θ_A(t) = (det A)^(-1/2) t^(-n/2) Θ_{A⁻¹}(1 / t)` for every `n ≥ 1` and `t > 0`. -/
theorem formTheta_inv (hn : 0 < n) (A : PosDefForm n) {t : ℝ} (ht : 0 < t) :
    formTheta A t =
      A.val.det ^ (-(1 : ℝ) / 2) * t ^ (-(n : ℝ) / 2) * formTheta (dualForm A) (1 / t) := by
  sorry

/-- **0.2.** Planar self-duality: `Θ_τ(1 / t) = t · Θ_τ(t)` for every `τ ∈ ℍ` and `t > 0`. -/
theorem planarTheta_inv (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    planarTheta τ (1 / t) = t * planarTheta τ t := by
  sorry

/-- **0.3.** The Epstein zeta Dirichlet series `E_A(s) = ∑_{x ∈ ℤⁿ ∖ {0}} (xᵀ A x)^(-s)` on
`Re s > n / 2`. -/
def formEpsteinSeries (A : PosDefForm n) (s : ℂ) : ℂ :=
  ∑' x : {x : Fin n → ℤ // x ≠ 0}, (A.eval (intCast x.1) : ℂ) ^ (-s)

/-- **0.3.** The canonical meromorphic continuation of `formEpsteinSeries A` to `ℂ`, in Mathlib's
meromorphic normal form. -/
def formEpstein (A : PosDefForm n) : ℂ → ℂ :=
  TauCeti.meromorphicContinuation ((n : ℝ) / 2) (formEpsteinSeries A)

/-- **0.3.** The canonical meromorphic continuation of the completed Epstein zeta function
`Λ_A(s) = π^(-s) Γ(s) E_A(s)`. -/
def completedFormEpstein (A : PosDefForm n) : ℂ → ℂ :=
  TauCeti.meromorphicContinuation ((n : ℝ) / 2) fun s =>
    (π : ℂ) ^ (-s) * Complex.Gamma s * formEpsteinSeries A s

/-- **0.3.** Absolute convergence of the Epstein zeta series for `Re s > n / 2`. -/
theorem summable_formEpsteinSeries (A : PosDefForm n) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    Summable fun x : {x : Fin n → ℤ // x ≠ 0} => (A.eval (intCast x.1) : ℂ) ^ (-s) := by
  sorry

/-- **0.3.** Compatibility with Tau Ceti's real planar Epstein zeta function for real `s > 1`. -/
theorem formEpsteinSeries_planarForm_eq_epsteinZeta (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    formEpsteinSeries (planarForm τ) (s : ℂ) = (UpperHalfPlane.epsteinZeta τ s : ℂ) := by
  sorry

/-- **0.3.** Mellin transform identity: for `Re s > n / 2`,
`mellin (Θ_A(t) - 1) s = π^(-s) Γ(s) E_A(s)`. -/
theorem mellin_formTheta_sub_one (hn : 0 < n) (A : PosDefForm n) {s : ℂ}
    (hs : (n : ℝ) / 2 < s.re) :
    mellin (fun t : ℝ => ((formTheta A t - 1 : ℝ) : ℂ)) s =
      (π : ℂ) ^ (-s) * Complex.Gamma s * formEpsteinSeries A s := by
  sorry

/-- **0.3.** Holomorphy of `formEpstein A` away from `s = n / 2` and agreement with the series on
`Re s > n / 2`. -/
theorem formEpstein_holomorphic_and_eqOn (hn : 0 < n) (A : PosDefForm n) :
    (∀ s : ℂ, s ≠ (n : ℂ) / 2 → DifferentiableAt ℂ (formEpstein A) s) ∧
      EqOn (formEpstein A) (formEpsteinSeries A) {s : ℂ | (n : ℝ) / 2 < s.re} := by
  sorry

/-- **0.3.** Residue of `formEpstein A` at its simple pole `s = n / 2`:
`(s - n / 2) E_A(s) → π^(n/2) / (Γ(n/2) √(det A))`. -/
theorem tendsto_formEpstein_residue (hn : 0 < n) (A : PosDefForm n) :
    Tendsto (fun s : ℂ => (s - (n : ℂ) / 2) * formEpstein A s)
      (𝓝[≠] ((n : ℂ) / 2))
      (𝓝 (((Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * Real.sqrt A.val.det) : ℝ) : ℂ))) := by
  sorry

/-- **0.3.** Value at `s = 0`: `E_A(0) = -1` for every positive-rank form `A`. -/
theorem formEpstein_zero (hn : 0 < n) (A : PosDefForm n) : formEpstein A 0 = -1 := by
  sorry

/-- **0.3.** Functional equation of the completed Epstein zeta function:
`Λ_A(n/2 - s) = (det A)^(-1/2) Λ_{A⁻¹}(s)` for `s ≠ 0, n/2`. -/
theorem completedFormEpstein_functional_equation (hn : 0 < n) (A : PosDefForm n) {s : ℂ}
    (hs0 : s ≠ 0) (hsn : s ≠ (n : ℂ) / 2) :
    completedFormEpstein A ((n : ℂ) / 2 - s) =
      ((A.val.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * completedFormEpstein (dualForm A) s := by
  sorry

/-- **0.3.** Planar entire difference formula: for all `τ₁, τ₂ ∈ ℍ` and every real `s`,
`Λ_{τ₁}(s) - Λ_{τ₂}(s) = ∫_{1}^∞ (Θ_{τ₁}(t) - Θ_{τ₂}(t)) (t^s + t^(1-s)) / t dt`. -/
theorem completedFormEpstein_planar_sub (τ₁ τ₂ : ℍ) (s : ℝ) :
    (completedFormEpstein (planarForm τ₁) (s : ℂ) -
        completedFormEpstein (planarForm τ₂) (s : ℂ)) =
      ((∫ t in Ioi (1 : ℝ),
          (planarTheta τ₁ t - planarTheta τ₂ t) * (t ^ s + t ^ (1 - s)) / t : ℝ) : ℂ) := by
  sorry

/-- **0.4.** The `SL(2, ℤ)`-invariant modular discriminant height `(Im τ)⁶ |Δ(τ)|`. -/
def discriminantHeight (τ : ℍ) : ℝ :=
  τ.im ^ 6 * ‖ModularForm.discriminant τ‖

/-- **0.4.** Spectral zeta function `ζ_{T_τ}(s) = (4π²)^(-s) E_τ(s)` of the flat unit-area
two-torus `T_τ = ℝ² / Λ_τ`. -/
def torusSpectralZeta (τ : ℍ) (s : ℂ) : ℂ :=
  (((4 * π ^ 2 : ℝ) : ℂ) ^ (-s)) * formEpstein (planarForm τ) s

/-- **0.4.** The zeta-regularized determinant `det'(Δ_{T_τ}) = exp(-Re ζ'_{T_τ}(0))` of the
Laplacian on the flat unit-area two-torus `T_τ`. -/
def torusLaplacianDet (τ : ℍ) : ℝ :=
  Real.exp (-(deriv (torusSpectralZeta τ) 0).re)

/-- **0.4.** Relation between Tau Ceti's `logPeriod` and `discriminantHeight`. -/
theorem logPeriod_eq_log_discriminantHeight (τ : ℍ) :
    UpperHalfPlane.logPeriod τ = Real.log (4 * π) + (1 / 6 : ℝ) * Real.log (discriminantHeight τ) := by
  sorry

/-- **0.4.** Kronecker–Mellin exact integral identity for the ratio of discriminant heights. -/
theorem log_discriminantHeight_div_eq_integral (τ₁ τ₂ : ℍ) :
    (1 / 6 : ℝ) * Real.log (discriminantHeight τ₁ / discriminantHeight τ₂) =
      ∫ t in Ioi (1 : ℝ), (planarTheta τ₂ t - planarTheta τ₁ t) * (1 + 1 / t) := by
  sorry

/-- **0.4.** Ray–Singer / Kronecker formula for the zeta-regularized Laplacian determinant of a
flat unit-area two-torus: `det'(Δ_{T_τ}) = (Im τ) |η(τ)|⁴ = ((Im τ)⁶ |Δ(τ)|)^(1/6)`. -/
theorem torusLaplacianDet_eq (τ : ℍ) :
    torusLaplacianDet τ = τ.im * ‖ModularForm.eta (τ : ℂ)‖ ^ 4 ∧
      torusLaplacianDet τ = discriminantHeight τ ^ ((1 : ℝ) / 6) := by
  sorry

end Layer0

/-! ## Layer 1: `SL₂(ℤ)` fundamental-domain geometry, orbifold stationarity, and Jacobi theta monotonicity -/

section Layer1

/-- **1.1.** The left half of the standard fundamental domain `𝒟`, containing `UpperHalfPlane.ρ` as
the unique representative of the hexagonal orbit. -/
def halfFundamentalDomain : Set ℍ :=
  {τ : ℍ | τ ∈ ModularGroup.fd ∧ τ.re ≤ 0}

/-- **1.1.** Every `τ ∈ ℍ` reduces under `SL(2, ℤ)` and reflection `τ ↦ -τ̄` to `halfFundamentalDomain`,
leaving `planarTheta · t` unchanged. -/
theorem exists_mem_halfFundamentalDomain_planarTheta_eq (τ : ℍ) :
    ∃ z ∈ halfFundamentalDomain, ∀ t : ℝ, planarTheta z t = planarTheta τ t := by
  sorry

/-- **1.1.** Uniqueness of the hexagonal representative in `halfFundamentalDomain`. -/
theorem mem_halfFundamentalDomain_orbit_rho_iff {τ : ℍ} (hτ : τ ∈ halfFundamentalDomain) :
    (∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ) ↔ τ = UpperHalfPlane.ρ := by
  sorry

/-- **1.1.** Cusp coercivity of `planarTheta`: `Θ_τ(t) → +∞` as `Im τ → ∞`. -/
theorem planarTheta_ge_sqrt_im_div (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (τ.im / t) ≤ planarTheta τ t := by
  sorry

/-- **1.2.** The square lattice `τ = i` is a nondegenerate saddle point of `planarTheta · t` for
every `t > 0`: `∂_x² Θ(i) < 0 < ∂_y² Θ(i)` while `∂_x Θ(i) = ∂_y Θ(i) = 0`. -/
theorem planarTheta_saddle_at_I {t : ℝ} (ht : 0 < t) :
    deriv (fun x : ℝ => planarTheta (UpperHalfPlane.ofComplex ((x : ℂ) + Complex.I)) t) 0 = 0 ∧
    deriv (fun y : ℝ => planarTheta (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ))) t) 1 = 0 ∧
    iteratedDeriv 2
      (fun x : ℝ => planarTheta (UpperHalfPlane.ofComplex ((x : ℂ) + Complex.I)) t) 0 < 0 ∧
    0 < iteratedDeriv 2
      (fun y : ℝ => planarTheta (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ))) t) 1 := by
  sorry

/-- **1.3.** The shifted one-dimensional Jacobi theta function
`ϑ(a; u) = ∑_{n ∈ ℤ} exp(-π a (n + u)²)`. -/
def shiftedTheta (a u : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-π * a * ((n : ℝ) + u) ^ 2)

/-- **1.3.** Strict decrease of `shiftedTheta a` on `(0, 1/2)` (from Jacobi's triple product and
its logarithmic derivative). -/
theorem deriv_shiftedTheta_neg {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    deriv (shiftedTheta a) u < 0 := by
  sorry

end Layer1

/-! ## Layer 2: Montgomery's theorem (1988) on minimal planar theta functions -/

section Layer2

/-- **2.1. Montgomery's horizontal monotonicity (Theorem 2):** `∂_x Θ_{x + iy}(t) < 0` for every
`t > 0`, `y ≥ 1 / 2`, and `0 < x < 1 / 2`. -/
theorem deriv_planarTheta_re_neg {t y x : ℝ} (ht : 0 < t) (hy : 1 / 2 ≤ y)
    (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    deriv (fun u : ℝ => planarTheta (UpperHalfPlane.ofComplex ((u : ℂ) + Complex.I * (y : ℂ))) t) x < 0 := by
  sorry

/-- **2.2. Montgomery's vertical boundary monotonicity:** `∂_y Θ_{-1/2 + iy}(t) > 0` for every
`t > 0` and `y > √3 / 2`. -/
theorem deriv_planarTheta_im_pos_on_half_line {t y : ℝ} (ht : 0 < t) (hy : Real.sqrt 3 / 2 < y) :
    0 < deriv (fun v : ℝ => planarTheta (UpperHalfPlane.ofComplex (-(1 / 2 : ℂ) + Complex.I * (v : ℂ))) t) y := by
  sorry

/-- **2.3. Montgomery's theorem (1988, Theorem 1):** the hexagonal lattice uniquely minimizes
`Θ_τ(t)` for every `t > 0`. -/
theorem planarTheta_rho_le (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    planarTheta UpperHalfPlane.ρ t ≤ planarTheta τ t := by
  sorry

/-- **2.3. Strict `SL(2, ℤ)`-uniqueness in Montgomery's theorem:** equality holds if and only if
`τ` lies in the `SL(2, ℤ)`-orbit of `ρ`. -/
theorem planarTheta_eq_rho_iff (τ : ℍ) {t : ℝ} (ht : 0 < t) :
    planarTheta τ t = planarTheta UpperHalfPlane.ρ t ↔ ∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ := by
  sorry

end Layer2

/-! ## Layer 3: Rankin–Cassels–Ennola–Diananda and the modular discriminant height maximum -/

section Layer3

/-- **3.1. Rankin–Cassels–Ennola–Diananda theorem (`s > 1`):** the hexagonal lattice minimizes
Tau Ceti's planar Epstein zeta function for every real `s > 1`. -/
theorem epsteinZeta_rho_le (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    UpperHalfPlane.epsteinZeta UpperHalfPlane.ρ s ≤ UpperHalfPlane.epsteinZeta τ s := by
  sorry

/-- **3.1. Strict uniqueness in Rankin–Cassels–Ennola–Diananda (`s > 1`).** -/
theorem epsteinZeta_eq_rho_iff (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    UpperHalfPlane.epsteinZeta τ s = UpperHalfPlane.epsteinZeta UpperHalfPlane.ρ s ↔
      ∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ := by
  sorry

/-- **3.1. Continued Rankin–Cassels–Ennola–Diananda theorem (`s > 0`, `s ≠ 1`):** via meromorphic
continuation, the hexagonal lattice uniquely minimizes `Re E_τ(s)` for every positive real `s ≠ 1`. -/
theorem formEpstein_planar_rho_le_of_pos (τ : ℍ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) :
    (formEpstein (planarForm UpperHalfPlane.ρ) (s : ℂ)).re ≤
        (formEpstein (planarForm τ) (s : ℂ)).re ∧
      ((formEpstein (planarForm τ) (s : ℂ)).re =
          (formEpstein (planarForm UpperHalfPlane.ρ) (s : ℂ)).re ↔
        ∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ) := by
  sorry

/-- **3.2. Global maximum of the modular discriminant height:** `(Im τ)⁶ |Δ(τ)|` attains its global
maximum at `ρ`. -/
theorem discriminantHeight_le_rho (τ : ℍ) :
    discriminantHeight τ ≤ discriminantHeight UpperHalfPlane.ρ := by
  sorry

/-- **3.2. Strict `SL(2, ℤ)`-uniqueness of the modular discriminant height maximizer.** -/
theorem discriminantHeight_eq_rho_iff (τ : ℍ) :
    discriminantHeight τ = discriminantHeight UpperHalfPlane.ρ ↔
      ∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ := by
  sorry

/-- **3.2. Osgood–Phillips–Sarnak flat-torus theorem (1988):** the zeta-regularized determinant
`det'(Δ_{T_τ})` of the Laplacian on flat unit-area two-tori is uniquely maximized at the hexagonal
torus `T_ρ`. -/
theorem torusLaplacianDet_le_rho (τ : ℍ) :
    torusLaplacianDet τ ≤ torusLaplacianDet UpperHalfPlane.ρ ∧
      (torusLaplacianDet τ = torusLaplacianDet UpperHalfPlane.ρ ↔
        ∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ) := by
  sorry

end Layer3

/-! ## Layer 4: Universal optimality of `A₂` among planar lattices (Cohn–Kumar 2007, lattice case) -/

section Layer4

variable {n : ℕ}

/-- **4.1.** The pairwise lattice energy `∑_{x ∈ ℤⁿ ∖ {0}} f(xᵀ A x)` of a potential `f` evaluated
at squared Euclidean lengths. -/
def latticeEnergy (f : ℝ → ℝ) (A : PosDefForm n) : ℝ :=
  ∑' x : {x : Fin n → ℤ // x ≠ 0}, f (A.eval (intCast x.1))

/-- **4.1.** The planar lattice energy `∑_{(m, n) ≠ (0, 0)} f(|m τ + n|² / Im τ)`. -/
def planarEnergy (f : ℝ → ℝ) (τ : ℍ) : ℝ :=
  latticeEnergy f (planarForm τ)

/-- **4.1.** Tonelli–Laplace representation of the lattice energy of a completely monotonic
potential `f` in terms of its open-half-line Bernstein representing measure `μ`. -/
theorem latticeEnergy_eq_integral_theta (hn : 0 < n) (A : PosDefForm n) {f : ℝ → ℝ}
    {μ : Measure ℝ≥0} (hμ : TauCeti.RepresentsLaplaceOnIoi μ f)
    (hsum : Summable fun x : {x : Fin n → ℤ // x ≠ 0} => f (A.eval (intCast x.1))) :
    μ {0} = 0 ∧
      latticeEnergy f A = ∫ u in Ioi (0 : ℝ≥0), (formTheta A ((u : ℝ) / π) - 1) ∂μ := by
  sorry

/-- **4.2. Universal optimality of `A₂` among planar lattices (Cohn–Kumar 2007, lattice case):**
for every completely monotonic function `f` on `(0, ∞)` whose energy sum converges at `τ ∈ ℍ`, the
energy sum converges at `ρ` and is bounded above by the energy at `τ`. -/
theorem planarEnergy_rho_le {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f) (τ : ℍ)
    (hsum : Summable fun x : {x : Fin 2 → ℤ // x ≠ 0} => f ((planarForm τ).eval (intCast x.1))) :
    Summable (fun x : {x : Fin 2 → ℤ // x ≠ 0} =>
        f ((planarForm UpperHalfPlane.ρ).eval (intCast x.1))) ∧
      planarEnergy f UpperHalfPlane.ρ ≤ planarEnergy f τ := by
  sorry

/-- **4.2. Strict uniqueness in planar universal optimality:** if `f` is completely monotonic on
`(0, ∞)`, not identically zero on `(0, ∞)`, and summable at `τ`, then equality holds if and only if
`τ` lies in the `SL(2, ℤ)`-orbit of `ρ`. -/
theorem planarEnergy_eq_rho_iff {f : ℝ → ℝ} (hf : TauCeti.IsCompletelyMonotoneOnIoi f)
    (hpos : ∃ r : ℝ, 0 < r ∧ 0 < f r) (τ : ℍ)
    (hsum : Summable fun x : {x : Fin 2 → ℤ // x ≠ 0} => f ((planarForm τ).eval (intCast x.1))) :
    planarEnergy f τ = planarEnergy f UpperHalfPlane.ρ ↔
      ∃ γ : SL(2, ℤ), γ • UpperHalfPlane.ρ = τ := by
  sorry

end Layer4

/-! ## Layer 5: Higher-dimensional local extremality and spherical design lattices -/

section Layer5

variable {n : ℕ}

/-- **5.1.** The matrix-exponential curve `u ↦ A · exp(u A⁻¹ H)` through `A` with tangent `H`. -/
def expCurveMatrix (A : PosDefForm n) (H : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A.val * NormedSpace.exp (u • (A.val⁻¹ * H))

/-- **5.1.** For symmetric `H`, `expCurveMatrix A H u` is symmetric positive definite for every
`u ∈ ℝ`. -/
theorem posDef_expCurveMatrix (A : PosDefForm n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : Hᵀ = H) (u : ℝ) : (expCurveMatrix A H u).PosDef := by
  sorry

/-- **5.1.** The smooth geodesic curve in `PosDefForm n` through `A` with velocity `H`. -/
def expCurve (A : PosDefForm n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (u : ℝ) :
    PosDefForm n :=
  ⟨expCurveMatrix A H u, posDef_expCurveMatrix A hH u⟩

/-- **5.1.** When `A ∈ unitDetForms n` and `tr(A⁻¹ H) = 0`, `expCurve A hH u` stays in
`unitDetForms n` for every `u ∈ ℝ`. -/
theorem expCurve_mem_unitDetForms {A : PosDefForm n} (hA : A ∈ unitDetForms n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (htr : Matrix.trace (A.val⁻¹ * H) = 0) (u : ℝ) :
    expCurve A hH u ∈ unitDetForms n := by
  sorry

/-- **5.1.** First and second variations of `formTheta` along `expCurve A hH`. -/
theorem formTheta_variations (A : PosDefForm n) {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : Hᵀ = H) {t : ℝ} (ht : 0 < t) :
    deriv (fun u => formTheta (expCurve A hH u) t) 0 =
      -π * t * ∑' x : Fin n → ℤ,
        (intCast x ⬝ᵥ (H *ᵥ intCast x)) * Real.exp (-π * t * A.eval (intCast x)) ∧
    iteratedDeriv 2 (fun u => formTheta (expCurve A hH u) t) 0 =
      ∑' x : Fin n → ℤ,
        (-π * t * (intCast x ⬝ᵥ ((H * A.val⁻¹ * H) *ᵥ intCast x)) +
          (π * t) ^ 2 * (intCast x ⬝ᵥ (H *ᵥ intCast x)) ^ 2) *
          Real.exp (-π * t * A.eval (intCast x)) := by
  sorry

/-- **5.2.** The norm-`m` shell `{x ∈ ℤⁿ | xᵀ A x = m}` of a positive definite form. -/
def shell (A : PosDefForm n) (m : ℝ) : Set (Fin n → ℤ) :=
  {x : Fin n → ℤ | A.eval (intCast x) = m}

/-- **5.2.** Moment characterization (`LatticePackingsAndPerfectForms` §5.2) that the antipodal
shell `shell A m` is a spherical `2k`-design (equivalently `(2k+1)`-design) on the sphere of
radius `√m` in `FormSpace A`. -/
def IsShellEvenDesign (k : ℕ) (A : PosDefForm n) (m : ℝ) : Prop :=
  ∃ s : Finset (Fin n → ℤ), s.Nonempty ∧ (s : Set (Fin n → ℤ)) = shell A m ∧
    ∀ j ≤ k, ∀ a : Fin n → ℝ,
      ∑ x ∈ s, (A.pairing a (intCast x)) ^ (2 * j) =
        ((∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) /
          (∏ i ∈ Finset.range j, ((n : ℝ) + 2 * (i : ℝ)))) *
          (s.card : ℝ) * m ^ j * (A.eval a) ^ j

/-- **5.2.** An all-shells spherical `2k`-design form: every nonempty positive norm shell of `A`
is a spherical `2k`-design (`k = 1` is all-shells `2`-design; `k = 2` is all-shells `4`-design). -/
def IsAllShellsEvenDesign (k : ℕ) (A : PosDefForm n) : Prop :=
  ∀ m : ℝ, 0 < m → (shell A m).Nonempty → IsShellEvenDesign k A m

/-- **5.2.** Local copy of `LatticePackingsAndPerfectForms` §5.3: `A` is strongly perfect when its
minimal shell `S(A)` is a spherical `4`-design. -/
def IsStronglyPerfectForm (A : PosDefForm n) : Prop :=
  IsShellEvenDesign 2 A (formMin A)

/-- **5.2.** Every all-shells `2`-design form is a critical point of `formTheta · t` (`t > 0`)
and of `formEpsteinSeries · s` (`s > n / 2`) on `unitDetForms n`. -/
theorem critical_of_isAllShellsEvenDesign_one (hn : 0 < n) {A : PosDefForm n}
    (hA : A ∈ unitDetForms n) (h2 : IsAllShellsEvenDesign 1 A)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (htr : Matrix.trace (A.val⁻¹ * H) = 0) :
    (∀ t : ℝ, 0 < t → deriv (fun u => formTheta (expCurve A hH u) t) 0 = 0) ∧
    (∀ s : ℝ, (n : ℝ) / 2 < s →
      deriv (fun u => (formEpsteinSeries (expCurve A hH u) (s : ℂ)).re) 0 = 0) := by
  sorry

/-- **5.2. Coulangeon (2006, Theorem 3.1):** an all-shells `2`-design form that is strongly perfect
is a strict local minimum on `unitDetForms n` of `formTheta · t` for sufficiently large `t` and of
`E_·(s)` for sufficiently large `s`. -/
theorem strictLocalMin_large_of_isStronglyPerfect (hn : 0 < n) {A : PosDefForm n}
    (hA : A ∈ unitDetForms n) (h2 : IsAllShellsEvenDesign 1 A) (h4 : IsStronglyPerfectForm A) :
    (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ≥ t₀,
        ∀ᶠ B in 𝓝[unitDetForms n \ {A}] A, formTheta A t < formTheta B t) ∧
    (∃ s₀ : ℝ, (n : ℝ) / 2 < s₀ ∧ ∀ s ≥ s₀,
        ∀ᶠ B in 𝓝[unitDetForms n \ {A}] A,
          (formEpsteinSeries A (s : ℂ)).re < (formEpsteinSeries B (s : ℂ)).re) := by
  sorry

/-- **5.3.** The scalar Hessian coefficient of `formTheta` for an all-shells `4`-design form. -/
def thetaHessCoeff (A : PosDefForm n) (t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * t * deriv (formTheta A) t +
    (2 / ((n : ℝ) * ((n : ℝ) + 2))) * t ^ 2 * iteratedDeriv 2 (formTheta A) t

/-- **5.3. Exact Epstein Hessian for all-shells `4`-designs (Coulangeon 2006, Theorem 3.3;
Sarnak–Strömbergsson 2006, Theorem 2):** for every `s > n / 2` and every tangent `H`,
`d²/du²|_{u=0} E_{A(u)}(s) = (s(2s - n) / (n(n+2))) E_A(s) tr((A⁻¹ H)²)`. -/
theorem secondDeriv_epstein_of_isAllShellsEvenDesign_two (hn : 0 < n) {A : PosDefForm n}
    (hA : A ∈ unitDetForms n) (h4 : IsAllShellsEvenDesign 2 A)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) (htr : Matrix.trace (A.val⁻¹ * H) = 0)
    {s : ℝ} (hs : (n : ℝ) / 2 < s) :
    iteratedDeriv 2 (fun u => (formEpsteinSeries (expCurve A hH u) (s : ℂ)).re) 0 =
      (s * (2 * s - (n : ℝ)) / ((n : ℝ) * ((n : ℝ) + 2))) *
        (formEpsteinSeries A (s : ℂ)).re * Matrix.trace ((A.val⁻¹ * H) ^ 2) := by
  sorry

/-- **5.3.** Every all-shells `4`-design form in `unitDetForms n` is a strict local minimum of
`E_·(s)` for **every** `s > n / 2`. -/
theorem strictLocalMin_epstein_of_isAllShellsEvenDesign_two (hn : 0 < n) {A : PosDefForm n}
    (hA : A ∈ unitDetForms n) (h4 : IsAllShellsEvenDesign 2 A)
    {s : ℝ} (hs : (n : ℝ) / 2 < s) :
    ∀ᶠ B in 𝓝[unitDetForms n \ {A}] A,
      (formEpsteinSeries A (s : ℂ)).re < (formEpsteinSeries B (s : ℂ)).re := by
  sorry

/-- **5.3.** Theta Hessian duality from Poisson summation:
`thetaHessCoeff A t = t^(-n/2) * thetaHessCoeff A⁻¹ (1 / t)` for `A ∈ unitDetForms n`. -/
theorem thetaHessCoeff_inv (hn : 0 < n) {A : PosDefForm n} (hA : A ∈ unitDetForms n)
    {t : ℝ} (ht : 0 < t) :
    thetaHessCoeff A t = t ^ (-(n : ℝ) / 2) * thetaHessCoeff (dualForm A) (1 / t) := by
  sorry

/-- **5.3. Coulangeon–Schürmann (2012, Theorem 3.3):** an isodual all-shells `4`-design form with
`thetaHessCoeff A t > 0` for all `t ≥ 1` is a strict local minimum of `formTheta · t` for every
`t > 0`, and of `latticeEnergy f` for every nonzero completely monotonic `f` of sufficient decay. -/
theorem strictLocalMin_theta_and_energy_of_isodual (hn : 0 < n) {A : PosDefForm n}
    (hA : A ∈ unitDetForms n) (h4 : IsAllShellsEvenDesign 2 A)
    (hiso : ∃ U : GL (Fin n) ℤ, PosDefForm.actGL U A = dualForm A)
    (hpos : ∀ t : ℝ, 1 ≤ t → 0 < thetaHessCoeff A t) :
    (∀ t : ℝ, 0 < t →
      ∀ᶠ B in 𝓝[unitDetForms n \ {A}] A, formTheta A t < formTheta B t) ∧
    (∀ (f : ℝ → ℝ), TauCeti.IsCompletelyMonotoneOnIoi f → (∃ r : ℝ, 0 < r ∧ 0 < f r) →
      (∃ C δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 1 ≤ r → |f r| ≤ C * r ^ (-((n : ℝ) / 2 + δ))) →
      ∀ᶠ B in 𝓝[unitDetForms n \ {A}] A, latticeEnergy f A < latticeEnergy f B) := by
  sorry

/-- **5.4. Local universal optimality of `A₂` (`n = 2`)** on `unitDetForms 2` (in addition to
global optimality from Layers 2–4). -/
theorem local_universal_optimality_A2
    (b : Module.Basis (Fin 2) ℤ (TauCeti.IntegralLattice.typeARootLattice 2)) :
    let A := unitDetNormalize
      (TauCeti.IntegralLattice.gramForm (TauCeti.IntegralLattice.isPosDef_typeARootLattice 2) b)
    (∀ t : ℝ, 0 < t → ∀ᶠ B in 𝓝[unitDetForms 2 \ {A}] A, formTheta A t < formTheta B t) ∧
    (∀ s : ℝ, 1 < s → ∀ᶠ B in 𝓝[unitDetForms 2 \ {A}] A,
      (formEpsteinSeries A (s : ℂ)).re < (formEpsteinSeries B (s : ℂ)).re) := by
  sorry

/-- **5.4. Local universal optimality of `D₄` (`n = 4`)** (Coulangeon–Schürmann 2012,
Corollary 3.4; Sarnak–Strömbergsson 2006, Theorem 2). -/
theorem local_universal_optimality_D4
    (b : Module.Basis (Fin 4) ℤ (TauCeti.IntegralLattice.checkerboardLattice 4)) :
    let A := unitDetNormalize
      (TauCeti.IntegralLattice.gramForm
        (TauCeti.IntegralLattice.isPosDef_checkerboardLattice 4) b)
    (∀ t : ℝ, 0 < t → ∀ᶠ B in 𝓝[unitDetForms 4 \ {A}] A, formTheta A t < formTheta B t) ∧
    (∀ s : ℝ, 2 < s → ∀ᶠ B in 𝓝[unitDetForms 4 \ {A}] A,
      (formEpsteinSeries A (s : ℂ)).re < (formEpsteinSeries B (s : ℂ)).re) ∧
    (∀ (f : ℝ → ℝ), TauCeti.IsCompletelyMonotoneOnIoi f → (∃ r : ℝ, 0 < r ∧ 0 < f r) →
      (∃ C δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 1 ≤ r → |f r| ≤ C * r ^ (-(2 + δ))) →
      ∀ᶠ B in 𝓝[unitDetForms 4 \ {A}] A, latticeEnergy f A < latticeEnergy f B) := by
  sorry

/-- **5.4. Local universal optimality of `E₈` (`n = 8`)** (Coulangeon–Schürmann 2012,
Corollary 3.4; Sarnak–Strömbergsson 2006, Theorem 2). -/
theorem local_universal_optimality_E8
    (b : Module.Basis (Fin 8) ℤ TauCeti.IntegralLattice.typeE₈RootLattice) :
    let A := unitDetNormalize
      (TauCeti.IntegralLattice.gramForm TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice b)
    (∀ t : ℝ, 0 < t → ∀ᶠ B in 𝓝[unitDetForms 8 \ {A}] A, formTheta A t < formTheta B t) ∧
    (∀ s : ℝ, 4 < s → ∀ᶠ B in 𝓝[unitDetForms 8 \ {A}] A,
      (formEpsteinSeries A (s : ℂ)).re < (formEpsteinSeries B (s : ℂ)).re) ∧
    (∀ (f : ℝ → ℝ), TauCeti.IsCompletelyMonotoneOnIoi f → (∃ r : ℝ, 0 < r ∧ 0 < f r) →
      (∃ C δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 1 ≤ r → |f r| ≤ C * r ^ (-(4 + δ))) →
      ∀ᶠ B in 𝓝[unitDetForms 8 \ {A}] A, latticeEnergy f A < latticeEnergy f B) := by
  sorry

/-- **5.4. Local universal optimality of the Leech lattice `Λ₂₄` (`n = 24`)**
(Coulangeon–Schürmann 2012, Corollary 3.4; Sarnak–Strömbergsson 2006, Theorem 2). -/
theorem local_universal_optimality_Leech
    (b : Module.Basis (Fin 24) ℤ TauCeti.leechLattice) :
    let A := unitDetNormalize
      (TauCeti.IntegralLattice.gramForm TauCeti.isPosDef_leechLattice b)
    (∀ t : ℝ, 0 < t → ∀ᶠ B in 𝓝[unitDetForms 24 \ {A}] A, formTheta A t < formTheta B t) ∧
    (∀ s : ℝ, 12 < s → ∀ᶠ B in 𝓝[unitDetForms 24 \ {A}] A,
      (formEpsteinSeries A (s : ℂ)).re < (formEpsteinSeries B (s : ℂ)).re) ∧
    (∀ (f : ℝ → ℝ), TauCeti.IsCompletelyMonotoneOnIoi f → (∃ r : ℝ, 0 < r ∧ 0 < f r) →
      (∃ C δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 1 ≤ r → |f r| ≤ C * r ^ (-(12 + δ))) →
      ∀ᶠ B in 𝓝[unitDetForms 24 \ {A}] A, latticeEnergy f A < latticeEnergy f B) := by
  sorry

end Layer5

end TauCetiRoadmap.ExtremalLatticeEnergies
