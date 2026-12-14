module

public import Mathlib
public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced

/-!
# Yoshida lifts, definite-quaternion Böcherer formulas, and Tunnell's congruent-number criterion: target signatures

**This file is not the roadmap.** The definitive specification is `README.md`. This file states
representative headline definitions and theorems across Layers 0–5 against the pinned Mathlib and
Tau Ceti APIs, each theorem with `sorry`, together with the concrete definitions those statements
need. Every definition has a real body; no `Prop` is defined by `sorry`.

Headline theorems stated below against the pinned APIs:

* Layer 0 (§§0.1–0.3): positive-definite even quaternary Gram invariants, the Pizer mass formula
  expression, existence of the two level-`32` Pizer orders `R₁, R₂ ⊂ ℍ[ℚ, -1, -1]` realizing
  `gram32R1`, `gram32R2` with respect to `2 · nrd`, and the level-`37` Gram invariants `gram37C`,
  `gram37D`.
* Layer 1 (§§1.1–1.2, 1.4): all-genera quaternary Siegel theta series, the general bilinear
  weight-`2` Yoshida lift `yoshidaWeightTwo`, modularity of `yoshida32` on `Γ₀^{(2)}(32)`,
  all-genera vanishing in degrees `0` and `1`, the Siegel `Φ` boundary pinch limit in every degree,
  and nonvanishing on `TauCeti.SiegelUpperHalfSpace 2`.
* Layer 2 (§2.1): good-prime degree-`2` Hecke equivariance of `yoshidaCoeff32` for `T(p)` (`p` odd
  prime) with eigenvalue `a_p(E₁) + (p + 1)` via the `R_p` Fourier-coefficient action.
* Layer 4 (§§4.3–4.4): the bijection between Gauss-reduced even `2 × 2` matrices and
  `TauCeti.reducedForms`, the general Plücker / Klein-quadric (`Λ² ℤ⁴ ≅ ℤ⁶`) orbital vanishing
  criterion (`orbitalRepSum_eq_of_kleinQuadricIsometry`), and the level-`37` orbital Böcherer
  dichotomy (`orbital_bocherer_dichotomy_37a`) across all `D < 0`, the nine Heegner discriminants,
  and the nontrivial class-character evaluations at `D = -15` and `D = -23`.
* Layer 5 (§§5.1–5.4): congruent-number torsion and Mordell–Weil rank equivalence, Fermat's
  descent and unconditional rank-`0` BSD for `E₁`, Birch–Stephens exact conductors, functional
  equations and root numbers across all squarefree `n ≥ 1`, Tunnell's unconditional central
  `L`-value formulas for all odd and even squarefree `n`, the level-`32` Yoshida–Böcherer bridge,
  Tunnell's unconditional necessary condition and conditional BSD rank-clause equivalence, and the
  unconditional witness at `n = 219`.

Headline theorems of `README.md` not yet statable at the pins, and what each lacks:

* General Pizer-order local embedding counts, class-number formula, and Jacquet–Langlands transfer
  (§§0.2, 0.4): invertible right ideal class sets, local optimal embedding numbers, and Brandt
  matrices of `QuaternionArithmetic` Layers 3, 6, 7 and `QuaternionicModularForms` §2.5.
* Higher-weight pluriharmonic Yoshida lifts `Y_k(f, g)` (`k ≥ 3`) and general cuspidality across
  all cusps (§§1.2–1.3): `SiegelModularForms`'s `SiegelModularForm Γ ρ` and pluriharmonic theta
  series (§5.3), together with `QuaternionicModularForms` §2.5's `Sym^{2k-4}` algebraic forms.
* General spinor `L`-function factorization `L^N(s, Y_k(f, g), spin) = L^N(s, f) L^N(s - k + 2, g)`
  (§2.2): the congruence Hecke algebra, Satake parameters, and spinor `L`-functions of
  `SiegelModularForms` Layers 7–8.
* General Gross central-value formula, adelic Waldspurger comparison, and Böcherer–Schulze-Pillot's
  theorem for arbitrary Yoshida lifts (§§3.1–3.4, 4.1–4.2): the oriented optimal-embedding torsor,
  class-group characters on `Pic(𝒪_D)`, degree-one Petersson inner products, and the adelic
  Waldspurger period formula of `GrossZagierAndArithmeticHeights` Layers 5–6.
-/

@[expose] public section

namespace TauCetiRoadmap.YoshidaLiftsAndBochererConjecture

open Complex Filter Matrix
open scoped MatrixGroups BigOperators Classical Quaternion Topology

/-! ## Layer 0: Definite quaternary norm lattices, Pizer orders, and Gram invariants -/

/-- A `4 × 4` integer matrix is a positive-definite even quaternary Gram matrix (§0.1). -/
def EvenPosDefGram4 (G : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  G.IsSymm ∧ (∀ i : Fin 4, Even (G i i)) ∧ (G.map (Int.cast : ℤ → ℝ)).PosDef

/-- Genus-1 integer representation number `r_G^{(1)}(m) = #{v ∈ ℤ⁴ : vᵀ G v = m}` (§0.1). -/
noncomputable def quatRep1 (G : Matrix (Fin 4) (Fin 4) ℤ) (m : ℤ) : ℕ :=
  {v : Fin 4 → ℤ | dotProduct v (G.mulVec v) = m}.ncard

/-- Genus-2 integer Gram representation number `r_G^{(2)}(T) = #{X ∈ (ℤ⁴)² : X_iᵀ G X_j = T_{ij}}`
(§0.1). -/
noncomputable def quatRep2 (G : Matrix (Fin 4) (Fin 4) ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  {X : Fin 2 → (Fin 4 → ℤ) | ∀ i j : Fin 2, dotProduct (X i) (G.mulVec (X j)) = T i j}.ncard

/-- Pizer's mass expression `(1/24) · p^{2r} · ∏_{q ∣ D} (q - 1) · M · ∏_{q ∣ M} (1 + 1/q)`
with full unit counts `e_i = #O_iˣ` (§0.2). -/
def pizerMass (D p r M : ℕ) : ℚ :=
  (1 / 24 : ℚ) * (p : ℚ) ^ (2 * r) *
    (∏ q ∈ D.primeFactors, ((q : ℚ) - 1)) *
    ((M : ℚ) * ∏ q ∈ M.primeFactors, (1 + 1 / (q : ℚ)))

/-- `4 × 4` Gram matrix of `2 · nrd` on the first Pizer order `R₁ ⊂ B_{2,∞}` of reduced
discriminant `32` (index `16` in the Hurwitz maximal order, §0.3). -/
def gram32R1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, 1, 1; -1, 2, -1, -1; 1, -1, 22, -10; 1, -1, -10, 22]

/-- `4 × 4` Gram matrix of `2 · nrd` on the second Pizer order `R₂ ⊂ B_{2,∞}` of reduced
discriminant `32` (index `16` in the Hurwitz maximal order, §0.3). -/
def gram32R2 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -1, -1, 0; -1, 6, 1, 1; -1, 1, 18, 3; 0, 1, 3, 6]

/-- `4 × 4` Gram matrix of `2 · nrd` on the connecting ideal lattice `I₁₂ ⊂ B_{2,∞}` between `R₁`
and `R₂` (§0.3). -/
def gram32I12 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![6, 3, 0, -2; 3, 6, -2, 0; 0, -2, 8, -4; -2, 0, -4, 8]

/-- `4 × 4` Gram matrix of `2 · nrd` on the maximal order `O₂ ⊂ B_{37,∞}` (§0.3). -/
def gram37C : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 1, 0, 1; 1, 8, 1, 4; 0, 1, 10, -2; 1, 4, -2, 12]

/-- `4 × 4` Gram matrix of `2 · nrd` on the connecting ideal `I₂₃ ⊂ B_{37,∞}` (§0.3). -/
def gram37D : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, -1, -1, 0; -1, 4, 2, 1; -1, 2, 6, -2; 0, 1, -2, 20]

/-- Invariants of the level-`32` Pizer Gram matrices: even positive-definite, determinant `32²`,
unit counts `6, 2, 0`, and mass `1/6 + 1/2 = 2/3 = pizerMass 2 2 2 1` (§0.3). -/
theorem gram32_invariants :
    EvenPosDefGram4 gram32R1 ∧ EvenPosDefGram4 gram32R2 ∧ EvenPosDefGram4 gram32I12 ∧
      gram32R1.det = 1024 ∧ gram32R2.det = 1024 ∧ gram32I12.det = 1024 ∧
      quatRep1 gram32R1 2 = 6 ∧ quatRep1 gram32R2 2 = 2 ∧ quatRep1 gram32I12 2 = 0 ∧
      (1 : ℚ) / quatRep1 gram32R1 2 + (1 : ℚ) / quatRep1 gram32R2 2 = pizerMass 2 2 2 1 := by
  sorry

/-- Realization of `gram32R1` and `gram32R2` as `2 · nrd` on two `ℤ`-orders `R₁, R₂` in Hamilton's
rational quaternion algebra `ℍ[ℚ, -1, -1]` (`QuaternionAlgebra.normForm`, §0.3). -/
theorem exists_pizer_orders_level32 :
    ∃ (R₁ R₂ : Subalgebra ℤ ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)])
      (b₁ : Module.Basis (Fin 4) ℤ R₁) (b₂ : Module.Basis (Fin 4) ℤ R₂),
      (∀ i j : Fin 4,
        QuadraticMap.polar (QuaternionAlgebra.normForm (-1 : ℚ) 0 (-1))
            ((b₁ i : R₁) : ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)])
            ((b₁ j : R₁) : ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)]) =
          (gram32R1 i j : ℚ)) ∧
      (∀ i j : Fin 4,
        QuadraticMap.polar (QuaternionAlgebra.normForm (-1 : ℚ) 0 (-1))
            ((b₂ i : R₂) : ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)])
            ((b₂ j : R₂) : ℍ[ℚ, (-1 : ℚ), (-1 : ℚ)]) =
          (gram32R2 i j : ℚ)) := by
  sorry

/-- Invariants of the level-`37` Gram matrices `gram37C` and `gram37D`: even positive-definite,
determinant `37² = 1369`, and unit counts `2` and `0` (§0.3). -/
theorem gram37_invariants :
    EvenPosDefGram4 gram37C ∧ EvenPosDefGram4 gram37D ∧
      gram37C.det = 1369 ∧ gram37D.det = 1369 ∧
      quatRep1 gram37C 2 = 2 ∧ quatRep1 gram37D 2 = 0 := by
  sorry

/-! ## Layer 1: Degree-`g` Siegel theta series of quaternion ideals and the weight-`2` Yoshida lift -/

/-- Degree-`n` Siegel theta series of a `4 × 4` integer Gram matrix `G`:
`Θ_G^{(n)}(Z) = ∑_{X ∈ (ℤ⁴)ⁿ} exp(π i · tr(Gram_G(X) Z))` (§1.1). -/
noncomputable def quatSiegelTheta {n : Type*} [Fintype n]
    (G : Matrix (Fin 4) (Fin 4) ℤ) (Z : Matrix n n ℂ) : ℂ :=
  ∑' X : n → (Fin 4 → ℤ),
    Complex.exp ((Real.pi : ℂ) * Complex.I *
      ∑ i : n, ∑ j : n, ((dotProduct (X i) (G.mulVec (X j)) : ℤ) : ℂ) * Z j i)

/-- The bilinear weight-`2` Yoshida lift attached to a matrix of connecting-ideal Gram matrices `L`,
unit counts `e`, and class functions `f, g : Fin h → ℂ` (§1.2). -/
noncomputable def yoshidaWeightTwo {h : ℕ}
    (L : Fin h → Fin h → Matrix (Fin 4) (Fin 4) ℤ) (e : Fin h → ℕ)
    (f g : Fin h → ℂ) {n : Type*} [Fintype n] (Z : Matrix n n ℂ) : ℂ :=
  ∑ i : Fin h, ∑ j : Fin h,
    (f i * g j / ((e i : ℂ) * (e j : ℂ))) * quatSiegelTheta (L i j) Z

/-- The explicit level-`32` all-genera Yoshida theta combination `2 Y(f_{32}, 1)`:
`(1/6) (Θ_{R₁} − 3 Θ_{R₂} + 2 Θ_{I₁₂})` (§1.2, §1.4). -/
noncomputable def yoshida32 {n : Type*} [Fintype n] (Z : Matrix n n ℂ) : ℂ :=
  ((1 : ℂ) / 6) *
    (quatSiegelTheta gram32R1 Z -
      3 * quatSiegelTheta gram32R2 Z +
      2 * quatSiegelTheta gram32I12 Z)

/-- Explicit genus-`2` Fourier / Gram-count coefficient of `yoshida32` at an even `2 × 2` matrix
`T` (§1.2, §1.4). -/
noncomputable def yoshidaCoeff32 (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 gram32R1 T : ℤ) - 3 * (quatRep2 gram32R2 T : ℤ) +
    2 * (quatRep2 gram32I12 T : ℤ) : ℤ) : ℚ) / 6

/-- Underlying `2g × 2g` integer matrix of an element of `TauCeti.GLSymplectic (Fin g) ℤ`. -/
def spMat {g : ℕ} (γ : TauCeti.GLSymplectic (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  ((γ : GL (Fin g ⊕ Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)

/-- The congruence subgroup `Γ₀^{(g)}(N) = {γ ∈ Sp_{2g}(ℤ) : C ≡ 0 mod N}` on Tau Ceti's
`GLSymplectic (Fin g) ℤ` (§1.1). -/
def IsInGamma0 (g N : ℕ) (γ : TauCeti.GLSymplectic (Fin g) ℤ) : Prop :=
  ∀ i j : Fin g, (N : ℤ) ∣ (spMat γ).toBlocks₂₁ i j

/-- Fractional linear action `(A Z + B)(C Z + D)⁻¹` of an integral symplectic matrix on `M_g(ℂ)`. -/
noncomputable def siegelActInt {g : ℕ} (γ : TauCeti.GLSymplectic (Fin g) ℤ)
    (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  let M := (spMat γ).map (Int.cast : ℤ → ℂ)
  (M.toBlocks₁₁ * Z + M.toBlocks₁₂) * (M.toBlocks₂₁ * Z + M.toBlocks₂₂)⁻¹

/-- Automorphy factor `C Z + D` of an integral symplectic matrix on `M_g(ℂ)`. -/
def siegelFactorInt {g : ℕ} (γ : TauCeti.GLSymplectic (Fin g) ℤ)
    (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  let M := (spMat γ).map (Int.cast : ℤ → ℂ)
  M.toBlocks₂₁ * Z + M.toBlocks₂₂

/-- Modularity of `yoshida32` as a weight-`2` Siegel modular form on `Γ₀^{(2)}(32)` with trivial
character (§§1.1–1.2). -/
theorem yoshida32_modularity_gamma0 (γ : TauCeti.GLSymplectic (Fin 2) ℤ)
    (hγ : IsInGamma0 2 32 γ) (Z : Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : Z ∈ TauCeti.SiegelUpperHalfSpace 2) :
    yoshida32 (siegelActInt γ Z) = (siegelFactorInt γ Z).det ^ 2 * yoshida32 Z := by
  sorry

/-- All-genera vanishing of `yoshida32` in degrees `0` and `1`, the Siegel `Φ` boundary pinch limit
in every degree `g`, and nonvanishing on `TauCeti.SiegelUpperHalfSpace 2` (§§1.1–1.2, 1.4). -/
theorem yoshida32_vanishing_pinch_and_nonvanishing :
    (∀ Z : Matrix (Fin 0) (Fin 0) ℂ, yoshida32 Z = 0) ∧
    (∀ Z : Matrix (Fin 1) (Fin 1) ℂ, Z ∈ TauCeti.SiegelUpperHalfSpace 1 → yoshida32 Z = 0) ∧
    (∀ (g : ℕ) (Z : Matrix (Fin g) (Fin g) ℂ),
      Z ∈ TauCeti.SiegelUpperHalfSpace g →
      Tendsto
        (fun t : ℝ ↦
          yoshida32 (Matrix.fromBlocks Z 0 0 (Matrix.of fun _ _ : Fin 1 ↦ Complex.I * (t : ℂ))))
        atTop (𝓝 (yoshida32 Z))) ∧
    (∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Z ∈ TauCeti.SiegelUpperHalfSpace 2 ∧ yoshida32 Z ≠ 0) := by
  sorry

/-! ## Layer 2: Good-prime Hecke equivariance of Yoshida lifts -/

/-- The congruent-number elliptic curve `E_n : y² = x³ − n² x` over `ℚ` (matching
`CMRankZeroConverse.congruentTwist`, §5.1). -/
def congruentCurve (n : ℕ) : WeierstrassCurve ℚ :=
  WeierstrassCurve.shortCurve (-(n : ℚ) ^ 2) 0

/-- The `p + 1` upper-triangular coset representatives `R_p = {[[1,0],[0,p]]} ∪ {[[p,u],[0,1]]}`
for the degree-`2` Hecke operator `T(p)` (`SiegelModularForms` §7.5, §2.1). -/
def heckeRepR (p : ℕ) (j : Fin (p + 1)) : Matrix (Fin 2) (Fin 2) ℤ :=
  if j.val = 0 then !![1, 0; 0, (p : ℤ)]
  else !![(p : ℤ), ((j.val - 1 : ℕ) : ℤ); 0, 1]

/-- Entrywise divisibility test that `p⁻¹ M` is an even integral `2 × 2` matrix (§2.1). -/
def IsDivByEven2 (p : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (∀ i j : Fin 2, (p : ℤ) ∣ M i j) ∧ (∀ i : Fin 2, (2 * p : ℤ) ∣ M i i)

/-- The degree-`2` weight-`2` Hecke operator `T(p)` on Fourier coefficients indexed by even
integral `2 × 2` matrices (`SiegelModularForms` §7.5, §2.1). -/
noncomputable def heckeTpWeightTwoCoeff (p : ℕ) (a : Matrix (Fin 2) (Fin 2) ℤ → ℚ)
    (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  a ((p : ℤ) • T) +
    (∑ j : Fin (p + 1),
      let M := (heckeRepR p j)ᵀ * T * heckeRepR p j
      if IsDivByEven2 p M then a (M.map (· / (p : ℤ))) else 0) +
    (p : ℚ) * (if IsDivByEven2 p T then a (T.map (· / (p : ℤ))) else 0)

/-- Good-prime Hecke equivariance of `yoshida32 = 2 Y(f_{32}, 1)` at every odd prime `p`:
`T(p)` acts with eigenvalue `a_p(E₁) + (p + 1)` (§2.1). -/
theorem heckeTp_yoshidaCoeff32 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (T : Matrix (Fin 2) (Fin 2) ℤ) (hSymm : T.IsSymm) (hEven : ∀ i : Fin 2, Even (T i i)) :
    heckeTpWeightTwoCoeff p yoshidaCoeff32 T =
      (((congruentCurve 1).LFunction p + (p : ℤ) + 1 : ℤ) : ℚ) * yoshidaCoeff32 T := by
  sorry

/-! ## Layer 4: Gauss-reduced even matrices, Klein-quadric cancellation, and level 37 -/

/-- Positive-definite even `2 × 2` integer matrix of discriminant `D = T_{01}² − T_{00} T_{11}`
(counting both primitive and imprimitive forms, §4.3). -/
def IsPosDefEvenMat2 (D : ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  T 0 1 = T 1 0 ∧ Even (T 0 0) ∧ Even (T 1 1) ∧ 0 < T 0 0 ∧ (T 0 1) ^ 2 - T 0 0 * T 1 1 = D

/-- Gauss-reduced positive-definite even `2 × 2` integer matrix of discriminant `D` (§4.3). -/
def IsGaussReducedEvenMat2 (D : ℤ) (T : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsPosDefEvenMat2 D T ∧ |2 * T 0 1| ≤ T 0 0 ∧ T 0 0 ≤ T 1 1 ∧
    ((2 * T 0 1 = -T 0 0 → False) ∧ (T 0 0 = T 1 1 → 0 ≤ T 0 1))

/-- The Gauss-reduced principal even `2 × 2` matrix `2 T_{prin}(D) = !![2, b; b, (|D| + b²)/2]`
(`b = |D| mod 2`) of discriminant `D < 0` (§0.1, §4.3). -/
def principalMatRed (D : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let b := D.natAbs % 2
  !![2, (b : ℤ); (b : ℤ), ((D.natAbs : ℤ) + (b : ℤ) ^ 2) / 2]

/-- Proper `SL(2, ℤ)`-automorphism group `{γ ∈ SL(2, ℤ) : γᵀ T γ = T}` (§4.3). -/
def autSL2 (T : Matrix (Fin 2) (Fin 2) ℤ) : Set SL(2, ℤ) :=
  {γ : SL(2, ℤ) | (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * T * (γ : Matrix (Fin 2) (Fin 2) ℤ) = T}

/-- Cardinality `#Aut_{SL₂(ℤ)}(T)` (§4.3). -/
noncomputable def autSL2Card (T : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Nat.card (autSL2 T)

/-- Bridge between `{T | IsGaussReducedEvenMat2 D T}` and Tau Ceti's `TauCeti.reducedForms` via
`f = (a, b, c) ↦ !![2a, b; b, 2c]` (§4.3). -/
theorem mem_reducedEvenMat2_iff_exists_mem_reducedForms {D : ℤ} (hD : D < 0)
    (T : Matrix (Fin 2) (Fin 2) ℤ) :
    IsGaussReducedEvenMat2 D T ↔
      ∃ f ∈ TauCeti.reducedForms D.natAbs, T = !![2 * f.a, f.b; f.b, 2 * f.c] := by
  sorry

/-- The six ordered index pairs `0 ≤ i < j ≤ 3` parametrizing `Λ² ℤ⁴ ≅ ℤ⁶` (§4.3). -/
def wedge2Pairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Plücker coordinates `π(u, v) = (u_i v_j − u_j v_i)_{0 ≤ i < j ≤ 3} ∈ ℤ⁶` (§4.3). -/
def pluckerPair (u v : Fin 4 → ℤ) : Fin 6 → ℤ :=
  fun k ↦ u (wedge2Pairs k).1 * v (wedge2Pairs k).2 - u (wedge2Pairs k).2 * v (wedge2Pairs k).1

/-- The Pfaffian `Pf(p) = p₀ p₅ − p₁ p₄ + p₂ p₃` cutting out the Klein quadric in `ℤ⁶` (§4.3). -/
def pfaffian (p : Fin 6 → ℤ) : ℤ :=
  p 0 * p 5 - p 1 * p 4 + p 2 * p 3

/-- The Plücker content `gcd(p₀, …, p₅) ∈ ℕ` of a bivector `p ∈ ℤ⁶` (§4.3). -/
def pluckerContent (p : Fin 6 → ℤ) : ℕ :=
  Nat.gcd (p 0).natAbs (Nat.gcd (p 1).natAbs (Nat.gcd (p 2).natAbs
    (Nat.gcd (p 3).natAbs (Nat.gcd (p 4).natAbs (p 5).natAbs))))

/-- Exterior-square Gram matrix `Λ² G ∈ M_6(ℤ)` of a `4 × 4` symmetric integer matrix `G` (§4.3). -/
def wedge2Gram (G : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun a b ↦
    G (wedge2Pairs a).1 (wedge2Pairs b).1 * G (wedge2Pairs a).2 (wedge2Pairs b).2 -
      G (wedge2Pairs a).1 (wedge2Pairs b).2 * G (wedge2Pairs a).2 (wedge2Pairs b).1

/-- A bijection `Φ : ℤ⁶ ≃ ℤ⁶` is a **Klein-quadric isometry** from `G₁` to `G₂` when it preserves
the Klein quadric (`Pf(Φ p) = ±Pf(p)`), the Plücker content `gcd₆`, and the exterior-square norm
form `Λ² G` (§4.3). -/
def IsKleinQuadricIsometry (G₁ G₂ : Matrix (Fin 4) (Fin 4) ℤ)
    (Φ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)) : Prop :=
  (∀ p : Fin 6 → ℤ, pfaffian (Φ p) = pfaffian p ∨ pfaffian (Φ p) = -pfaffian p) ∧
  (∀ p : Fin 6 → ℤ, pluckerContent (Φ p) = pluckerContent p) ∧
  (∀ p : Fin 6 → ℤ,
    dotProduct (Φ p) ((wedge2Gram G₂).mulVec (Φ p)) = dotProduct p ((wedge2Gram G₁).mulVec p))

/-- **General Klein-quadric orbital vanishing criterion** (§4.3): if two positive-definite even
rank-`4` Gram matrices `G₁, G₂` admit a Klein-quadric isometry `Φ : ℤ⁶ ≃ ℤ⁶`, then their
automorphism-weighted genus-`2` representation sums over `ℛ_even(D)` agree for every `D < 0`. -/
theorem orbitalRepSum_eq_of_kleinQuadricIsometry {G₁ G₂ : Matrix (Fin 4) (Fin 4) ℤ}
    (hG₁ : EvenPosDefGram4 G₁) (hG₂ : EvenPosDefGram4 G₂)
    {Φ : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ)} (hΦ : IsKleinQuadricIsometry G₁ G₂ Φ)
    {D : ℤ} (hD : D < 0) :
    (∑ᶠ T ∈ {T | IsGaussReducedEvenMat2 D T}, (quatRep2 G₁ T : ℚ) / (autSL2Card T : ℚ)) =
      ∑ᶠ T ∈ {T | IsGaussReducedEvenMat2 D T}, (quatRep2 G₂ T : ℚ) / (autSL2Card T : ℚ) := by
  sorry

/-- The explicit level-`37` Klein signed-permutation isometry on `ℤ⁶` linking `Λ² gram37C` and
`Λ² gram37D` (§4.4). -/
def kleinIso37 : (Fin 6 → ℤ) ≃ (Fin 6 → ℤ) where
  toFun p := ![p 0, p 2, -p 4, p 1, -p 3, p 5]
  invFun q := ![q 0, q 3, q 1, -q 4, -q 2, q 5]
  left_inv p := by ext k; fin_cases k <;> simp
  right_inv q := by ext k; fin_cases k <;> simp

/-- Explicit genus-`2` Fourier / Gram-count difference `yoshidaCoeff37a(T) = (r_C - r_D)/2` of
`Y(v_{37a}, v_{37a})` at level `37` (§4.4). -/
noncomputable def yoshidaCoeff37a (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 gram37C T : ℤ) - (quatRep2 gram37D T : ℤ) : ℤ) : ℚ) / 2

/-- **Level-`37` orbital Böcherer dichotomy (`37a1`)** (§4.4): `kleinIso37` is a Klein-quadric
isometry, forcing universal all-`D` untwisted vanishing, singleton reduced-set vanishing, principal
vanishing across all nine Heegner discriminants, and exact nontrivial character-weighted
evaluations `2` (`D = -15`) and `3/2` (`D = -23`). -/
theorem orbital_bocherer_dichotomy_37a :
    IsKleinQuadricIsometry gram37C gram37D kleinIso37 ∧
    (∀ {D : ℤ}, D < 0 →
      (∑ᶠ T ∈ {T | IsGaussReducedEvenMat2 D T},
        yoshidaCoeff37a T / (autSL2Card T : ℚ)) = 0) ∧
    (∀ {D : ℤ}, D < 0 → 4 ∣ D ^ 2 - D →
      {T | IsGaussReducedEvenMat2 D T}.ncard = 1 →
      yoshidaCoeff37a (principalMatRed D) = 0) ∧
    (∀ D ∈ ({-3, -4, -7, -8, -11, -19, -43, -67, -163} : Set ℤ),
      yoshidaCoeff37a (principalMatRed D) = 0) ∧
    ({T | IsGaussReducedEvenMat2 (-15) T} = {!![2, 1; 1, 8], !![4, 1; 1, 4]} ∧
      yoshidaCoeff37a !![2, 1; 1, 8] / (autSL2Card !![2, 1; 1, 8] : ℚ) -
        yoshidaCoeff37a !![4, 1; 1, 4] / (autSL2Card !![4, 1; 1, 4] : ℚ) = 2) ∧
    ({T | IsGaussReducedEvenMat2 (-23) T} =
        {!![2, 1; 1, 12], !![4, 1; 1, 6], !![4, -1; -1, 6]} ∧
      ∀ {ω : ℂ}, 1 + ω + ω ^ 2 = 0 →
        (yoshidaCoeff37a !![2, 1; 1, 12] : ℂ) / (autSL2Card !![2, 1; 1, 12] : ℂ) +
          ω * ((yoshidaCoeff37a !![4, 1; 1, 6] : ℂ) / (autSL2Card !![4, 1; 1, 6] : ℂ)) +
          ω ^ 2 * ((yoshidaCoeff37a !![4, -1; -1, 6] : ℂ) / (autSL2Card !![4, -1; -1, 6] : ℂ)) =
            3 / 2) := by
  sorry

/-! ## Layer 5: Birch–Stephens root numbers and Tunnell's congruent-number criterion -/

/-- A natural number `n` is a congruent number if `n = a b / 2` is the area of a right triangle
with positive rational sides `a, b, c` (§5.1). -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- `F : ℂ → ℂ` is an entire analytic continuation of the Hasse–Weil `L`-series `W.LSeries` of
`W / ℚ` (matching `CMRankZeroConverse`'s `Re s > 3/2` convention, §5.1). -/
def IsEntireContinuation (W : WeierstrassCurve ℚ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → F s = W.LSeries s

/-- The rank clause of the Birch and Swinnerton-Dyer conjecture for `W / ℚ`: `W.LSeries` admits an
entire continuation to `ℂ`, and every entire continuation `F` vanishes at `s = 1` to order
`Module.finrank ℤ W.toAffine.Point` (§5.1, §5.4). -/
def BSDRankClause (W : WeierstrassCurve ℚ) : Prop :=
  (∃ F : ℂ → ℂ, IsEntireContinuation W F) ∧
    ∀ F : ℂ → ℂ, IsEntireContinuation W F →
      analyticOrderAt F 1 = Module.finrank ℤ W.toAffine.Point

/-- Exact conductor `N(E_n)` for positive squarefree `n`: `32 n²` if `n` is odd and `16 n²` if `n`
is even (§5.2). -/
def congruentConductor (n : ℕ) : ℕ :=
  if Odd n then 32 * n ^ 2 else 16 * n ^ 2

/-- Birch–Stephens global root number `w(E_n) ∈ {+1, -1}` for positive squarefree `n`: `+1` when
`n ≡ 1, 2, 3 (mod 8)` and `-1` when `n ≡ 5, 6, 7 (mod 8)` (§5.2). -/
def birchStephensRootNumber (n : ℕ) : ℤ :=
  if n % 8 ∈ ({1, 2, 3} : Finset ℕ) then 1 else -1

/-- Tunnell's odd ternary count `A(n) = #{(x, y, z) ∈ ℤ³ : 2x² + y² + 8z² = n}` (§5.3). -/
noncomputable def tunnellA (n : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | 2 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (n : ℤ)}.ncard

/-- Tunnell's odd ternary count `B(n) = #{(x, y, z) ∈ ℤ³ : 2x² + y² + 32z² = n}` (§5.3). -/
noncomputable def tunnellB (n : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | 2 * v.1 ^ 2 + v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = (n : ℤ)}.ncard

/-- Tunnell's even ternary count `C(n) = #{(x, y, z) ∈ ℤ³ : 4x² + y² + 8z² = n / 2}` (§5.3). -/
noncomputable def tunnellC (n : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | 4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = ((n / 2 : ℕ) : ℤ)}.ncard

/-- Tunnell's even ternary count `D(n) = #{(x, y, z) ∈ ℤ³ : 4x² + y² + 32z² = n / 2}` (§5.3). -/
noncomputable def tunnellD (n : ℕ) : ℕ :=
  {v : ℤ × ℤ × ℤ | 4 * v.1 ^ 2 + v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = ((n / 2 : ℕ) : ℤ)}.ncard

/-- **Torsion and Mordell–Weil rank equivalence on `E_n`** (§5.1): for every `n ≥ 1`, every torsion
point of `E_n(ℚ)` is `2`-torsion and `n` is a congruent number iff `rank E_n(ℚ) ≠ 0`. -/
theorem torsion_and_congruentNumber_iff_finrank {n : ℕ} (hn : 0 < n) :
    (∀ P : (congruentCurve n).toAffine.Point, IsOfFinAddOrder P → 2 • P = 0) ∧
      (IsCongruentNumber n ↔ Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0) := by
  sorry

/-- **Fermat's fourth-power descent and unconditional rank-`0` BSD for `E₁`** (§5.1). -/
theorem fermat_and_bsd_rank_clause_congruentCurve_one :
    (¬ ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u ^ 4 - v ^ 4 = w ^ 2) ∧
      ¬ IsCongruentNumber 1 ∧
      Module.finrank ℤ (congruentCurve 1).toAffine.Point = 0 ∧
      BSDRankClause (congruentCurve 1) ∧
      (∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 1) F → F 1 ≠ 0) := by
  sorry

/-- **Birch–Stephens (1966) functional equation and global root number for all squarefree `E_n`**
(§5.2): for every positive squarefree `n`, `(congruentCurve n).LSeries` admits an entire
continuation `F` whose completed `L`-function `Λ(s) = N(E_n)^{s/2} (2π)^{-s} Γ(s) F(s)` extends
entirely to `ℂ` and satisfies `Λ(2 − s) = w(E_n) Λ(s)`, forcing `F(1) = 0` for `n ≡ 5, 6, 7 (mod 8)`.
Also supplies the congruent-number root-number input of `CMRankZeroConverse` §§5.3–5.4. -/
theorem birch_stephens_functional_equation_and_root_number {n : ℕ} (hn : Squarefree n) :
    ∃ (F Λ : ℂ → ℂ),
      IsEntireContinuation (congruentCurve n) F ∧
      Differentiable ℂ Λ ∧
      (∀ s : ℂ, 0 < s.re →
        Λ s = ((congruentConductor n : ℂ) ^ (s / 2)) *
          (((2 * Real.pi : ℝ) : ℂ) ^ (-s)) * Complex.Gamma s * F s) ∧
      (∀ s : ℂ, Λ (2 - s) = (birchStephensRootNumber n : ℂ) * Λ s) ∧
      (n % 8 ∈ ({5, 6, 7} : Finset ℕ) → F 1 = 0) := by
  sorry

/-- **Tunnell's (1983) unconditional central `L`-value formula for odd squarefree `n`** (§5.3):
`(√n · F_n(1)) / F_1(1) = (2 B(n) − A(n))² / 4` and `F_n(1) = 0 ↔ A(n) = 2 B(n)`. -/
theorem tunnell_central_L_formula_odd {n : ℕ} (hn_sq : Squarefree n) (hn_odd : Odd n)
    {Fn F1 : ℂ → ℂ} (hFn : IsEntireContinuation (congruentCurve n) Fn)
    (hF1 : IsEntireContinuation (congruentCurve 1) F1) :
    ((Real.sqrt (n : ℝ) : ℂ) * Fn 1) / F1 1 =
      ((((2 * (tunnellB n : ℤ) - (tunnellA n : ℤ) : ℤ) : ℂ) ^ 2) / 4) ∧
      (Fn 1 = 0 ↔ tunnellA n = 2 * tunnellB n) := by
  sorry

/-- **Tunnell's (1983) unconditional central `L`-value formula for even squarefree `n`** (§5.3):
`(√n · F_n(1)) / (√2 · F_2(1)) = (2 D(n) − C(n))² / 4` and `F_n(1) = 0 ↔ C(n) = 2 D(n)`. -/
theorem tunnell_central_L_formula_even {n : ℕ} (hn_sq : Squarefree n) (hn_even : Even n)
    {Fn F2 : ℂ → ℂ} (hFn : IsEntireContinuation (congruentCurve n) Fn)
    (hF2 : IsEntireContinuation (congruentCurve 2) F2) :
    ((Real.sqrt (n : ℝ) : ℂ) * Fn 1) / ((Real.sqrt (2 : ℝ) : ℂ) * F2 1) =
      ((((2 * (tunnellD n : ℤ) - (tunnellC n : ℤ) : ℤ) : ℂ) ^ 2) / 4) ∧
      (Fn 1 = 0 ↔ tunnellC n = 2 * tunnellD n) := by
  sorry

/-- **Level-`32` Yoshida–Böcherer bridge** (§3.3, §4.2, §5.4): for every squarefree `n ≡ 3 (mod 8)`,
the principal genus-`2` Gram count of `yoshida32` satisfies
`(√n · F_n(1)) / (√3 · F_3(1)) = yoshidaCoeff32(principalMatRed(−n))² / 4` and
`2 · yoshidaCoeff32(principalMatRed(−n)) = 2 B(n) − A(n)`. -/
theorem yoshida32_bocherer_bridge {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    {Fn F3 : ℂ → ℂ} (hFn : IsEntireContinuation (congruentCurve n) Fn)
    (hF3 : IsEntireContinuation (congruentCurve 3) F3) :
    2 * yoshidaCoeff32 (principalMatRed (-(n : ℤ))) =
        ((2 * (tunnellB n : ℤ) - (tunnellA n : ℤ) : ℤ) : ℚ) ∧
      ((Real.sqrt (n : ℝ) : ℂ) * Fn 1) / ((Real.sqrt (3 : ℝ) : ℂ) * F3 1) =
        (yoshidaCoeff32 (principalMatRed (-(n : ℤ))) : ℂ) ^ 2 / 4 ∧
      (Fn 1 = 0 ↔ yoshidaCoeff32 (principalMatRed (-(n : ℤ))) = 0) := by
  sorry

/-- **Tunnell's (1983) unconditional necessary condition for all squarefree `n ≥ 1`** (§5.4):
if `n` is a squarefree congruent number, then `A(n) = 2 B(n)` (`n` odd) or `C(n) = 2 D(n)`
(`n` even). -/
theorem tunnell_congruent_number_necessary_unconditional {n : ℕ} (hn_sq : Squarefree n)
    (hcong : IsCongruentNumber n) :
    (Odd n → tunnellA n = 2 * tunnellB n) ∧ (Even n → tunnellC n = 2 * tunnellD n) := by
  sorry

/-- **Tunnell's (1983) congruent-number criterion from the BSD rank clause alone** (§5.4): for every
squarefree `n ≥ 1` satisfying `BSDRankClause (congruentCurve n)`, `n` is a congruent number iff
`A(n) = 2 B(n)` (for odd `n`) or `C(n) = 2 D(n)` (for even `n`). -/
theorem tunnell_congruent_number_iff_of_bsd {n : ℕ} (hn_sq : Squarefree n)
    (hBSD : BSDRankClause (congruentCurve n)) :
    (Odd n → (IsCongruentNumber n ↔ tunnellA n = 2 * tunnellB n)) ∧
      (Even n → (IsCongruentNumber n ↔ tunnellC n = 2 * tunnellD n)) := by
  sorry

/-- **Unconditional witness at `n = 219`** (§5.4): `219 ≡ 3 (mod 8)` is a congruent number with
positive Mordell–Weil rank, `A(219) = 48 = 2 B(219)`, `yoshidaCoeff32(principalMatRed(−219)) = 0`,
and `F(1) = 0` for every entire continuation `F` of `E_{219}`. -/
theorem congruent_number_219_central_zero :
    IsCongruentNumber 219 ∧
      Module.finrank ℤ (congruentCurve 219).toAffine.Point ≠ 0 ∧
      tunnellA 219 = 48 ∧ tunnellB 219 = 24 ∧
      yoshidaCoeff32 (principalMatRed (-219)) = 0 ∧
      ∀ F : ℂ → ℂ, IsEntireContinuation (congruentCurve 219) F → F 1 = 0 := by
  sorry

end TauCetiRoadmap.YoshidaLiftsAndBochererConjecture
