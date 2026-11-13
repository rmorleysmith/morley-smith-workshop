# Roadmap: the Hecke and congruence track

Written 27 October 2026. Private. The question it answers: how does the 11.4.a.a congruence fit
with Hecke operators and the Hecke recursion at the primes?

## The picture

A Hecke eigenform is a tune made from its prime notes. Its Fourier coefficients satisfy, at each
good prime p,

    c(p^{r+2}) = c(p) · c(p^{r+1}) − χ(p) p^{k−1} · c(p^r),    c(mn) = c(m) c(n) when gcd(m, n) = 1,

so the values c(p) at the primes decide every c(n). Two eigenforms of the same weight and level
obey the *same* recursion. So if their prime values agree modulo some prime ideal 𝔭, every value
agrees modulo 𝔭: the congruence is born at the primes and the recursion carries it everywhere.

11.4.a.a is the example (checked exactly for n < 150 by `scripts/explore/level11_congruence.py`):
`a(2) = 1 + √3`, `a(p) ≡ 1 + p³` for p ≠ 11, and at the bad prime `a(11) = −11 ≡ 11³ (mod 61)`.
That gives `a(n) ≡ σ₃(n) − σ₃(n/11) (mod (61, √3 − 8))` for every n. The modulus is itself a
prime-level fact: 61 divides 11⁴ − 1 = 14640, the size of the Eisenstein series' constant term at
the other cusp. Ramanujan's `τ(n) ≡ σ₁₁(n) (mod 691)` is the level-one case of the same story.

## What already exists (do not rebuild)

- **Mathlib v4.35** (our pin): level-one Sturm bound (`ModularForm.sturm_bound_levelOne`),
  dimension formula, `E_k` q-expansions, Δ, norm and trace maps between levels, Dedekind η
  (definition, no transformation law).
- **[TauCeti](https://github.com/TauCetiProject/TauCeti)** (Lean FRO and Mathlib Initiative;
  Apache-2.0; AI-written, human roadmaps; tracks Mathlib master, Lean v4.36.0-rc1):
  Hecke operators T_p at every level, with the coefficient recurrence
  `a_m(T_p f) = a_{pm}(f) + χ(p) p^{k−1} a_{m/p}(f)` (`HeckeSlash/Recurrence.lean`); Δ as a full
  Hecke eigenform with multiplicative τ and the prime-power recurrence, i.e. Mordell's theorem
  (`LevelOne/DiscriminantEigenform.lean`); eigenforms built from prime eigenvalues
  (`Newforms/EigenFromPrimes.lean`); the Sturm bound for every finite-index subgroup
  (`SturmBound.lean`); newforms; the parity lemma `χ(−1) = (−1)^k` (`Parity.lean`).
- **Not found in either** (search of 27 October 2026): congruences *between* forms modulo a
  prime, Ramanujan-type or Eisenstein. That is the gap this track fills.

## Stages

| Stage | Result | Needs | Size |
|---|---|---|---|
| **C1** | *Propagation*: two multiplicative sequences with the same Hecke recursion that agree modulo 𝔭 at every prime agree modulo 𝔭 at every n (with the bad-prime case `c(p^r) = c(p)^r`) | nothing beyond Mathlib | **done 27 Oct 2026**: `Workshop/HeckePropagation`, comparator passes |
| **C2** | *Ramanujan's family at level one*: for k = 12, 16, 18, 20, 22, 26 (where S_k has dimension 1), the normalised cusp form Δ·E_{k−12} has coefficients ≡ σ_{k−1}(n) modulo 691, 3617, 43867, 283·617, 131·593, 657931 (the primes in the numerator of B_k / 2k) | Mathlib's level-one Sturm bound and dimension formula, exact identities in M_k, integrality; same method as `Tau691.lean` | **done 27 Oct 2026**: `Workshop/RamanujanCongruences`, comparator passes |
| **C3** | *Hecke at level one*: E_k and Δ·E_{k−12} are Hecke eigenforms; with C1, the C2 congruences read as congruences of eigenvalues at the primes | TauCeti (T_p, Mordell) | medium; needs TauCeti pinned |
| **C4** | *11.4.a.a*: build it in M_4(Γ₀(11)) from η²(τ)η²(11τ) and E₂(τ) − 11E₂(11τ); prove a(2) = 1 + √3 and the congruence mod (61, √3 − 8) | η²(τ)η²(11τ) ∈ S₂(Γ₀(11)) is now proved (`tau-track/TauTrack/LevelEleven`, 10 Nov 2026); remaining: E₂(τ) − 11E₂(11τ) (TauCeti `correctedE2`), products into weight 4, TauCeti's Sturm bound at Γ₀(11) (bound 4), integrality at 𝔭 | large; the headline |

## Choices to make before C3

- **Depend on TauCeti, or not.** It tracks Mathlib master and moves hourly; we would pin one
  commit and its matching Mathlib in a separate Lake package. Palomar requires the *Challenge*
  to import only Lean core and Mathlib, and every statement above can be written that way; only
  the proofs would use TauCeti.
- **Contribute upstream instead.** TauCeti's code is AI-written, but its roadmaps are written
  and reviewed by humans in [TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap).
  A roadmap for "congruences between modular forms" (C1–C4, plus a mod-ℓ Sturm bound) is a way
  for the author to direct work there, credited.

## The Siegel track (started 11 November 2026)

Goal: Siegel modular forms of degree n, with theta series and Eisenstein series as the first
examples, then their Fourier and Fourier–Jacobi expansions. Nothing on Siegel modular forms was
found in Mathlib or TauCeti at our pin (text search, 11 Nov 2026).

| Stage | Result | Needs | Status |
|---|---|---|---|
| **S1** | ℍ_n and the action of Sp(2n, ℝ): CZ + D invertible, M·Z ∈ ℍ_n, action law | Mathlib | **done 11 Nov 2026**: `tau-track/TauTrack/Siegel`, comparator passes |
| **S2** | Definition of a Siegel modular form of weight k and degree n (holomorphic, `F ∣[k] γ = F` for γ ∈ Sp(2n, ℤ), bounded at infinity); cocycle and slash action; sums, products, constants; for n = 1, agreement with Mathlib's level-one modular forms in both directions; first example: theta series of an even unimodular lattice in degree one | S1; TauCeti (openness of the positive definite cone, `thetaForm`) | **done 11 Nov 2026**: `Form.lean`, `DegreeOne.lean`, `Examples.lean` |
| **S3** | Theta series of an even unimodular lattice in degree n is a Siegel modular form of weight rank/2. Pieces: (a) definition and convergence of `∑_{x ∈ Lⁿ} exp(πi tr(G(x) Z))`, holomorphy; (b) invariance under `Z ↦ Z + S` and `Z ↦ UZUᵀ`; (c) inversion `Z ↦ −Z⁻¹`: Fourier transform of the Gaussian with a *matrix* parameter, then TauCeti's lattice Poisson summation; (d) `Sp(2n, ℤ)` is generated by these three kinds of matrix | S2; TauCeti `Analysis/Fourier/PoissonSummation`, `ThetaSeries/Inversion.lean` (scalar parameter only); (c) and (d) are not in Mathlib or TauCeti; Cobord/ZetaThetaFunctions does (c) for the Riemann theta function (no licence, older Lean: route only) | **(a) convergence and (b) done 11 Nov 2026** in `Theta.lean`, with the product formulas `Θ(diag(Z₁, Z₂)) = Θ(Z₁)Θ(Z₂)` and `Θ_{L ⊕ M} = Θ_L Θ_M`, the bound on `Im Z ≥ c·1`, and `Θ^{(2)}_{E8}(diag(τ₁, τ₂)) = E₄(τ₁)E₄(τ₂)`. Holomorphy and boundedness at infinity **done 11 Nov 2026** in `ThetaHolomorphic.lean` (term-by-term differentiation). (c) **done 12 Nov 2026**: `Θ_L(−Z⁻¹) = (−i)^{nk} det(Z)^k Θ_L(Z)` on all of `ℍ_n` for `L` unimodular (`ThetaInversion.lean`, `ThetaInversionGeneral.lean`), by reduction to TauCeti's scalar inversion for the lattice `Lⁿ` twisted by `√Y`, then the one-variable identity theorem. (d) **reduced 12 Nov 2026** (`ThetaForm.lean`): `Θ_L` is invariant under the subgroup generated by `J`, translations and `GL(n, ℤ)`; `thetaForm` is a `SiegelModularForm n k` given `standardSubgroup n = ⊤`. (d) **done 13 Nov 2026** (`Generation.lean`: `standardSubgroup_eq_top`, by Euclid's algorithm on columns with a set of frozen indices). **S3 complete**: `thetaModularForm : SiegelModularForm n k` and `thetaE8 n : SiegelModularForm n 4` in `ThetaModular.lean`. (c) and (d) are each a result in their own right |
| **S4** | Fourier expansion `F = ∑_T a(T) e^{2πi tr(TZ)}` over half-integral T ≥ 0 (Koecher for n ≥ 2), and `a(UTUᵀ) = det(U)^k a(T)` | S2 | medium. **Theta case done 11 Nov 2026** (`ThetaFourier.lean`): `Θ_L = ∑_T r_L(T) e^{πi tr(TZ)}`, `r_L(0) = 1`, only `T ≥ 0` occur. General forms open |
| **S5** | Degree 2: Fourier–Jacobi expansion `F(τ, z, τ') = ∑_m φ_m(τ, z) e^{2πi m τ'}`; the Maass Spezialschar relation `A(n, r, m) = ∑_{d ∣ (n, r, m)} d^{k−1} A(nm/d², r/d, 1)` stated; the operator V_m on Jacobi forms | S4; Jacobi forms (not found in Mathlib or TauCeti) | large |
| **S6** | Siegel Eisenstein series (convergence for k > n + 1), the Φ operator | S2 | large |
| **S7** | Geometry of the quotient, following Hulek–Sankaran §I–II: (a) Cayley transform `Z ↦ (Z − i)(Z + i)⁻¹` onto the bounded domain `1 − Z Z̄ > 0`; (b) the invariant metric `tr(Y⁻¹ dZ Y⁻¹ dZ̄)` (the coupling matrix of the original investigation is a block of its inverse); (c) the partial quotient at the standard cusp, `Z ↦ (τ', z, t = e^{2πi τ_gg})`, which gives the Fourier–Jacobi expansion `F = ∑_{n ≥ 0} F_n(τ', z) tⁿ` and the definition of cusp form (`F₀ = 0`); (d) Satake and toroidal compactifications (statements only until the algebraic geometry exists in Lean) | S2, S4, S5; Mathlib has no moduli of abelian varieties or toric geometry (TauCeti has `Geometry/Toric`, found 12 Nov 2026, not yet surveyed) | (a)–(c) medium each; (d) far |
| **S8** | Zeta side (owner's direction, 11 Nov 2026): (a) Mellin transform of a degree-one lattice theta series = Epstein zeta with its gamma factor and functional equation; (b) for an imaginary quadratic field, `ζ_K` as a sum of Epstein zeta functions over the class group; (c) the Hardy `Z`-function and Riemann–Siegel theta for `ζ` and then for `ζ_K` (real on the critical line because of the gamma factor); (d) Siegel's method: restrict an Eisenstein series in several variables to the diagonal to get values of `ζ_K` at negative integers | S3 (inversion); Mathlib `hardyZ` (`NumberTheory/LSeries/HardyZ.lean`), `completedRiemannZeta`, `dedekindZeta`; TauCeti `DedekindZeta`, `Quadratic/DedekindZeta` (`ζ_K = ζ · L(χ_D)`); `Fugue/Epstein.lean` | not started; (a) is the natural first step after the inversion |
| **S9** | Hilbert space (owner's direction, 11 Nov 2026). (a) Petersson integrand `conj(F)·G·(det Y)^k` is `Sp(2n, ℤ)`-invariant; (b) the invariant measure `(det Y)^{−(n+1)} dX dY` on `ℍ_n`; (c) a fundamental domain of finite volume (Siegel); (d) cusp forms; the Petersson inner product converges on them and is positive definite; (e) cusp forms of weight `k` are finite-dimensional, hence a Hilbert space; (f) the larger space `L²(Sp(2n, ℤ)\ℍ_n)` containing `(det Y)^{k/2}F` | S2; S4 for cusp forms; Mathlib has the degree-one integrand (`UpperHalfPlane.petersson`) but, as far as found, no Petersson inner product as an integral | **(a) done 11 Nov 2026** (`Petersson.lean`); (b) medium, and Mathlib has it for `n = 1` (`UpperHalfPlane/Measure.lean`, `GL(2, ℝ)`-invariant `dx dy/y²`); (c) and (e) large, each a classical theorem |

| **S10** | Graded ring and derivations (owner's direction, 13 Nov 2026). (a) `M_* = ⨁_k M_k(Sp(2n, ℤ))` is a commutative graded `ℂ`-algebra; (b) degree one: the Serre derivative as a derivation of degree 2 of `ℂ[E₄, E₆]` (`∂E₄ = −E₆/3`, `∂E₆ = −E₄²/2`), `∂_{12}Δ = 0`; (c) the Lie-derivative form: Ramanujan's vector field on `ℂ³` and the `sl₂` it generates on `ℂ[E₂, E₄, E₆]`; (d) ring homomorphisms out of `M_*`: restriction to the diagonal (`Θ(diag) = Θ·Θ` is the theta case) and the Φ operator; (e) differential operators on Siegel forms (Rankin–Cohen brackets) | S2; Mathlib `ModularForms/Derivative.lean`, `RamanujanFormula.lean`, `LevelOne/GradedRing.lean`; TauCeti `LevelOne/GradedRing.lean` | **(a) done 13 Nov 2026** (`GradedRing.lean`). **(b) done 13 Nov 2026**: `∂_{12}Δ = 0`, `DΔ = E₂Δ` (`SerreDerivative/Basic.lean`; the rest of (b) is Mathlib's). **(c) done 13 Nov 2026**: `D(P(E₂, E₄, E₆)) = (L_v P)(E₂, E₄, E₆)` for Ramanujan's vector field `v`, and the `sl₂` relations `[W, L] = 2L`, `[W, δ] = −2δ`, `[L, δ] = W` (`SerreDerivative/Sl2.lean`). (d) medium, needs S6 for Φ. (e) far |
| **S11** | Teichmüller and Hodge link (owner's direction, 13 Nov 2026). (a) every `Z ∈ ℍ_g` gives a Riemann form on `ℤ^{2g}`, i.e. a principally polarised weight-one Hodge structure; (b) `Sp(2g, ℤ)` acts compatibly; (c) for `g = 1` this is the lattice `ℤ + τℤ`; (d) statement of the period map `T_g → ℍ_g` and its equivariance | S1; TauCeti `Geometry/Hodge/WeightOne/` (has only `Z = i·1`), `Analysis/Complex/Fuchsian/` | **(a) done 13 Nov 2026** (`ComplexStructure.lean`, `Hodge.lean`): `siegelHodgeStructure Z`, `siegelPolarization Z`. **(b) done 13 Nov 2026 at the level of matrices** (`Equivariance.lean`): `g_γ J_{γZ} = J_Z g_γ` with `g_γ = (Dᵀ Bᵀ; Cᵀ Aᵀ)` symplectic, for all of `Sp(2n, ℝ)`; the transport of TauCeti's `HodgeStructure` objects along `g_γ` is still to write. (d) far: no Teichmüller space or period matrices found in Lean |
| **S12** | Fricke and Frobenius (owner's direction, 13 Nov 2026). (a) inversion for any lattice: `Θ_L(−Z⁻¹) = covol(L)^{−n} (−i)^{nk} det(Z)^k Θ_{L^∨}(Z)`; (b) Fricke: `Z ↦ −(NZ)⁻¹` exchanges `Θ_L` and `Θ_{√N·L^∨}`; (c) degree one: agreement with TauCeti's `W_N`; (d) Frobenius and Eichler–Shimura: destination only | S3(c); TauCeti `thetaSeries_S_smul` (general lattice), `ModularForms/Fricke/` | **(a) done 13 Nov 2026** (`ThetaInversionLattice.lean`), with `covol(Lⁿ) = covol(L)ⁿ` in even rank proved from the theta series at `Z = i·1`. **(b) done 13 Nov 2026** in the form `Θ_L(−(NZ)⁻¹) = covol(L)^{−n}(−i)^{nk}N^{nk}det(Z)^kΘ_{L^∨}(NZ)`; and with `Θ_{√N·L^∨}(Z)` on the right (`siegelTheta_fricke_sqrt`, via `Θ_{c·L}(Z) = Θ_L(c²Z)`). (c) medium. (d) destination |

| **S13** | Cohomology (owner's direction, 13 Nov 2026). (a) degree one: period polynomials of cusp forms, the Eichler–Shimura map into `W_w = ker(1 + S) ∩ ker(1 + U + U²)`; (b) the reading of `W_w` as group cohomology of `SL₂(ℤ)` with coefficients in binary forms; (c) the family `Z ↦ siegelHodgeStructure Z` as a variation of Hodge structure over `ℍ_n` (first cohomology of the abelian variety `ℂⁿ/(ℤⁿ + Zℤⁿ)`); (d) Siegel modular forms as classes in the cohomology of `Sp(2n, ℤ)\ℍ_n` | S11; TauCeti `LevelOne/PeriodPolynomial/` (space, period polynomial of a cusp form, dimension, L-values), `LevelOne/TraceFormula/` (Eichler–Selberg) | (a) is TauCeti's (`periodPolynomialEquiv`, read 13 Nov 2026). **(b) first half done 13 Nov 2026** (`Cohomology/PeriodCocycle.lean`): the value `φ(S)` of a parabolic 1-cocycle lies in `W_w`, and `φ ↦ φ(S)` is injective. The converse needs the presentation `PSL(2, ℤ) = ⟨S, U | S², U³⟩` (not found in Mathlib or TauCeti): next. (c), (d) not started |
| **S14** | Hyperbolic 3-space and the geometry behind AdS/CFT (owner's direction, 12 and 13 Nov 2026). (a) the upper half-space model of hyperbolic 3-space with the action of `PSL₂(ℂ)`; (b) `PSL₂(𝒪_K)` for `K` imaginary quadratic acts discretely, with a quotient of finite volume and one cusp per ideal class; (c) the boundary is the Riemann sphere and isometries of the interior are exactly the Möbius maps of the boundary: this isometry–conformal correspondence is the mathematical statement underneath AdS₃/CFT₂; (d) cuspidal `L²` on the quotient as a Hilbert space (joins S9) | S9; TauCeti `Geometry/Manifold/Riemannian/Hyperbolic/` (`UpperHalfSpace`, finite volume, Mostow; not yet surveyed) | not started. The physical correspondence itself is not a theorem; only (a)–(d) are targets |

| **S15** | Orthogonal side, phase space and the metaplectic group (owner's direction, 13 Nov 2026). (a) the orthogonal group `O(L)` of the lattice acts on `Lⁿ`, commuting with `GL(n, ℤ)`, and fixes every theta term; (b) `sp(2n, ℝ)` = quadratic Hamiltonians, commutator = Poisson bracket, flows lie in `Sp(2n, ℝ)`; a point `Z ∈ ℍ_n` is a harmonic oscillator with flow `cos t − sin t·J_Z`; (c) `O(S) × Sp(2n)` inside the symplectic group of `S ⊗ J` (the dual pair); (d) theta series with a harmonic polynomial coefficient: the first place where a non-trivial representation of `O(L)` is paired with a Siegel modular form (theta correspondence); (e) odd rank: inversion with `det(Z/i)^{1/2}`, the square-root cocycle and the metaplectic double cover; the Heisenberg group and its Schrödinger representation; (f) Spin: `SL(2, ℝ) ≅ Spin(2,1)`, `SL(2, ℂ) ≅ Spin(3,1)`, `Sp(4, ℝ) ≅ Spin(3,2)` (joins S14); spinor norm and spinor genus of a lattice | S3, S11; Mathlib `LieAlgebra.Symplectic.sp`, `Matrix.exp_*`, `Matrix.kronecker`; TauCeti `Topology/Algebra/CliffordAlgebra/Spin/`, `Topology/Algebra/QuadraticForm/OrthogonalGroup/`, `GroupTheory/SpecificGroups/Heisenberg` (survey in PROOF-OUTLINES) | **(a), (b), (c) done 13 Nov 2026** (`ThetaOrthogonal.lean`, `Hamiltonian.lean`, `DualPair.lean`). (d) medium: needs the inversion with a polynomial weight. (e) large: all our inversion theorems assume even rank. (f) TauCeti has `Spin(2,1) ≅ SL₂(ℝ)`, `Spin(3,1) ≅ SL₂(ℂ)` and `Spin₅ ≅ Sp₄` over a field when the even Clifford algebra splits; the target is the real case `Spin(3,2) ≅ Sp(4, ℝ)` (needs `C₀(3,2) ≅ M₄(ℝ)`), then the action on `ℍ₂`. No spinor genus anywhere |

| **S16** | The two rings and modules (owner's direction, June corpus and 13 Nov 2026). (a) Ring B (Dirichlet) acts on Ring A (`q`-series) through `q ↦ q^d`; the module is free of rank one on `q`; Lambert series: `n^k • q/(1−q) = ∑ σ_k(n)qⁿ`; (b) `M_*(SL(2, ℤ))` and `K⟦q⟧` are Noetherian; (c) cusp forms as a graded module over `M_*` (`DirectSum.Gmodule`), free on `Δ`; the same for Siegel cusp forms once S4 defines them; (d) the weight-`k` action `g ↦ ∑ g(d) d^{k−1} V_d` together with `U_d`, giving Hecke operators on `q`-expansions and the statement that eigenforms are the common eigenvectors of Ring B; (e) Ramanujan's identities (`E₄² = E₈`, i.e. `σ₇ = σ₃ + 120 ∑ σ₃(i)σ₃(n−i)`) as identities mixing the two products; (f) Ring B is not Noetherian (one variable per prime); Hecke algebra as a finitely generated module, Eisenstein ideal and the 691 congruence | Mathlib `ArithmeticFunction`, `PowerSeries.expand`; TauCeti `LevelOne/GradedRing`, Hecke operators at level one | **(a), (b) done 13 Nov 2026** (`TwoRings/Basic.lean`, `TwoRings/Noetherian.lean`). (c) small, next. (d) medium: compare with TauCeti's Hecke operators first. (e) medium. (f) far |

The link to the level-one track: the τ product formula says `T_m Δ = τ(m) Δ`; the Spezialschar
relation says `φ_m = V_m φ_1`. Both are the coefficient formula of one index-raising Hecke
operator, `a ↦ ∑_{d ∣ gcd} d^{k−1} a(mn/d²)`.
