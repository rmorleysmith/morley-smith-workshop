# S45 progress: the systole of a torus as a Morse function on M₁ (S44 addendum)

Brief: `docs/RALPH-S44-SYSTOLE.md`. Started 25 Nov 2026 on the owner's word ("Push and launch"). The owner's
sentence: "the Hessian can be used to show singularities as nodal curves, and orbifold points".

**Key fact carried from S43 (owner's emphasis): "Four curves give everything."** In S45 it sits on the boundary:
a *separating* pinch of a genus-g curve lands on a product of lower-genus Jacobians, and products of elliptic
curves are the deepest such points, where S44 stage 3 proved the Schottky form vanishes. Genus 1 has only the
*non-separating* pinch, which runs to the cusp; S45 studies that case completely.

**Motif line.** "Up to 3 / at 4" does not apply in genus 1. S45 fills the "boundary" row of S44's table: the
pinching that produces products and the cusp, seen in its simplest case.

## Stage table

| Stage | Content | Status | Commit |
|---|---|---|---|
| 0(a) | Library scan (Mathlib, TauCeti) | done 25 Nov 2026 | this commit |
| 0(b) | Sources read and graded | next | |
| 1 | `sys = 1/Im τ` on the fundamental domain (Lean) | pending | |
| 2 | The maximum at ρ, `γ₂ = 2/√3` (Lean) | pending | |
| 3 | The saddle at i (Lean) | pending | |
| 4 | No other critical points | pending | |
| 5 | The squeeze to the cusp | pending | |
| 6 | Genus 2 and beyond (statements) | pending | |
| 7 | Dictionary and outlines | pending | |

## Components (filled as they are proved)

None yet.

## Open problems

None yet.

## Stage 0(a): library scan (25 Nov 2026)

**Definitions used in this stage.**
- *Lattice of a torus.* For `τ` in the upper half-plane ℍ (`Im τ > 0`), `Λ_τ = ℤ + ℤτ ⊂ ℂ`. The torus
  `ℂ/Λ_τ` has area `Im τ` (the area of the parallelogram on `1` and `τ`).
- *Systole function.* `sys(τ) = min_{(m, n) ≠ (0, 0)} |m + nτ|² / Im τ`: the squared length of the shortest
  closed geodesic on `ℂ/Λ_τ` rescaled to area 1. Equivalently, the minimum of the binary quadratic form
  `Q_τ(m, n) = (m² + 2mn Re τ + n²|τ|²)/Im τ`, whose Gram matrix `[[1, Re τ], [Re τ, |τ|²]]/Im τ` has
  determinant `(|τ|² − (Re τ)²)/(Im τ)² = 1`. So `sys` is the minimum of a determinant-1 form, and its largest
  value is Hermite's constant `γ₂`.
- *Hessian.* At a critical point of a twice-differentiable `f`, the matrix of second partial derivatives.
  *Non-degenerate*: its determinant is non-zero. *Morse index*: the number of negative eigenvalues.
- *Node* (ordinary double point). A point where a curve looks locally like `xy = 0`: two smooth branches crossing
  transversally.

**Library versions.** TauCeti `522d48f5c`; Mathlib `31ce06eaad` (toolchain `v4.37.0-rc1`).

**Found** (each statement read in the source; `ls` before every grep; no truncated greps).

| Need | Declaration(s) | File | Use |
|---|---|---|---|
| Fundamental domain | `ModularGroup.fd` (`𝒟 = {1 ≤ |z|², |Re z| ≤ 1/2}`), `fdo`, `exists_smul_mem_fd`, `ρ_mem_fd`, `I_mem_fd`, `eq_smul_self_of_mem_fdo_mem_fdo`, `im_smul_eq_div_normSq` | Mathlib `NumberTheory/Modular.lean` | stage 1 |
| The height bound on `𝒟` | `three_le_four_mul_im_sq_of_mem_fd` (`3 ≤ 4 (Im τ)²`), `three_lt_four_mul_im_sq_of_mem_fdo`, `abs_two_mul_re_lt_one_of_mem_fdo` | same | stage 2 |
| Half-open domain with the corners | `ModularGroup.fdHalfOpen` (one of each boundary pair identified by `T` or `S`; keeps i and ρ), `isFundamentalDomain_fdo`, `volume_fd = π/3` | TauCeti `NumberTheory/Modular.lean` | stages 1, 4 |
| The orbifold points | `S` fixes i, `ST` fixes ρ, automorphy factors i and `ρ + 1` (primitive 4th and 6th roots of unity); `apply_I_eq_zero_of_not_dvd`, `apply_ρ_eq_zero_of_not_dvd` | TauCeti `NumberTheory/ModularForms/EllipticPoints.lean` | stage 3, dictionary |
| Shortest vectors, ties | `ZLattice.IsShortestPair`, `IsShortestPair.span_eq` (in the plane every shortest pair is a ℤ-basis: Lagrange–Gauss reduction), `finite_setOf_isShortestPair` (all ties kept, finitely many), `successiveMin_zero`, `successiveMin_one` | TauCeti `Algebra/Module/ZLattice/ShortestPair.lean` | stages 1, 3 |
| Area of a lattice in ℂ | `ZLattice.covolume_eq_abs_im` (basis `a, b`: `|Im(ā b)|`), `covolume_complex_smul` | TauCeti `Algebra/Module/ZLattice/Complex.lean` | stage 1 (normalisation) |
| Hexagonal lattice | `Hexagonal.lattice`, `covolume_lattice = √3/2`, `four_div_three_le_norm_sq`, `isLeast_norm_sq_dual` (dual minimum `4/3`) | TauCeti `Algebra/Module/ZLattice/Hexagonal.lean` | stage 2 |
| Hermite's inequality | `LinearMap.BilinForm.exists_ne_zero_three_pow_mul_pow_le_four_pow_mul_det` (**integral** symmetric positive definite forms only: some `x ≠ 0` with `3^C(n,2) B(x,x)ⁿ ≤ 4^C(n,2) det B`); `IsPosDef.minimum_le_rpow_mul_determinant_rpow`; `minimum_typeARootLattice_two_eq_rpow_mul_determinant_rpow` (`A₂` is sharp in rank 2) | TauCeti `LinearAlgebra/BilinearForm/Hermite.lean`, `IntegralLattice/PosDef/Hermite.lean`, `RootLattice/TypeA/Hermite.lean` | stage 2 (link, not the proof: `Q_τ` is real) |
| Reduced bases | `IsMinkowskiReduced`, `two_mul_abs_integralForm_le` (`2|β(bᵢ, bⱼ)| ≤ β(bᵢ, bᵢ)`), `monotone_integralNorm` | TauCeti `IntegralLattice/PosDef/Reduction.lean` | the integral form of `|Re τ| ≤ 1/2`, `|τ| ≥ 1` |
| Smooth Morse theory | `IsNondegenerateCriticalPoint.exists_morse_chart_of_contDiffOn` (Morse lemma), `morseIndex`; the chart-independent critical Hessian on a manifold; `morseIndex_le_complexFinrank_of_add_comp_posDef` | TauCeti `Analysis/Calculus/Morse/` (≈70 files), `Geometry/Manifold/Morse/` (≈60 files, `Hessian.lean`, `ComplexIndex.lean`) | stage 6, the contrast in stage 3 |
| **Hessian criterion for nodes** | `mem_maximalIdeal_sq_and_isUnit_det_hessian_of_formallyUnramified` (at a node `f ∈ 𝔪²` and `det Hess f` is a unit), `isUnit_det_hessian_iff_isUnit_discrim` (`f = as² + bst + ct²`: `b² − 4ac` a unit), `exists_etale_nodeAlgebra_hom_of_critical` (critical with non-degenerate Hessian ⇒ étale locally `uv = h`), `exists_etale_nodeAlgebra_hom_of_isDiscreteValuationRing` (over a DVR: `uv` or `uv − πⁿ`), `NodeAlgebra.flat_spec` | TauCeti `RingTheory/Node/Hessian.lean`, `CriticalChart.lean`, `PlaneCurve.lean`, `LocalNormalForm.lean`; `AlgebraicGeometry/Curves/Node/Basic.lean` (Stacks Tag 0C58) | stage 5, dictionary |
| Nodal curves, more | `NodalGluing`, `DualGraph`, `StableReduction`, `Normalization`, `Blowup` | TauCeti `AlgebraicGeometry/Curves/` | stage 5, 6 (statements) |
| Systole *of a surface* | `exists_pos_le_dist_smul_of_two_lt_abs_trace` (cofinite Γ: positive systole), elliptic separation, finitely many elliptic orbits; Γ(N): `four_mul_log_div_two_le_dist_smul_of_mem_Gamma` | TauCeti `Analysis/Complex/Fuchsian/Systole.lean`, `Elliptic/`, `CongruenceSubgroups/Systole.lean` | the "other systole" of the brief |
| Klein quartic | (genus 3, 168 automorphisms) | TauCeti `FieldTheory/FunctionField/PlaneCurve/KleinQuartic.lean` | stage 6 (statement) |
| Morse polynomials | Galois group `Sₙ` for polynomials whose roots collide at most once modulo each maximal ideal | Mathlib `RingTheory/Polynomial/Morse.lean` | a parallel, see below |

**Absent** (searched, none found):
- topological Morse theory, which is needed for a minimum of smooth functions such as `sys` (no "topologically
  Morse", no Clarke-type generalised gradients);
- eutactic and perfect forms, Voronoi's reduction theory, and Hermite's constant as a named real constant;
- Teichmüller space (all 97 "Teichm" hits are Teichmüller *lifts* in Witt vectors and perfectoid rings), the
  Weil–Petersson metric, Nielsen realisation (the "Nielsen" hits are Nielsen–Schreier and Nielsen
  transformations of free groups);
- the Deligne–Mumford compactification as a moduli space, the Bolza surface (Mathlib's "Bolza" hits are
  Bolzano–Weierstrass), and the j-function on ℍ (Mathlib's j is the algebraic j-invariant of a Weierstrass
  curve);
- a formal Picard–Lefschetz formula (TauCeti cites Seidel and Pham in docstrings only).

**What this means for the plan.**
- *Stages 1–3* need no new infrastructure. Mathlib's `fd` lemmas plus `nlinarith` give stage 1's inequality.
  `three_le_four_mul_im_sq_of_mem_fd` is stage 2's bound on `𝒟`. Equality forces `|τ| = 1` and
  `|Re τ| = 1/2`, so the equality cases are ρ and `ρ + 1`.
- *Stage 2, second route closed.* Hermite's inequality in TauCeti is for integral forms, and `Q_τ` has real
  coefficients, so the `𝒟` route is the proof. The link to TauCeti's `A₂` and hexagonal lattices is the
  example. `Q_ρ(m, n) = (2/√3)(m² − mn + n²)`, so multiplying by `√3/2` gives the integral form `m² − mn + n²`;
  doubling that gives Gram matrix `[[2, −1], [−1, 2]]`, the root lattice `A₂` (minimum 2, determinant 3).
- *Stage 3* uses explicit vectors for the ties. `IsShortestPair` explains why a tie of two shortest vectors at
  i is a ℤ-basis.
- *Stage 5* now has a formal anchor for the owner's sentence. The algebraic statement "a critical point with
  non-degenerate Hessian is a node" is in TauCeti, and over a discrete valuation ring the local model is
  `uv = πⁿ`: smooth curves pinching to a node as `π → 0`. For the torus that parameter is `q = e^{2πiτ} → 0`
  at the cusp, the Tate curve [memory, to source in 0(b)].
- *Stage 6* stays statements only: none of Teichmüller space, Weil–Petersson or DM is in the libraries.

**A parallel found in passing** [memory, to source in 0(b)]. Mathlib's "Morse polynomial" is the
zero-dimensional case of the same picture. For `f(x) − t` over `ℂ(t)`, each critical value of `f` where only
two roots collide (a node of the zero-dimensional fibre) contributes a *transposition* to the monodromy: the
two colliding roots swap, which is Picard–Lefschetz in dimension 0. Transpositions that generate a transitive
group generate `Sₙ`. Mathlib's arithmetic definition ("at most one collision modulo each maximal ideal") is the
same condition read prime by prime.

**Searches** (from `tau-track/.lake/packages`).
- `grep -rli` across `mathlib/Mathlib` and `TauCeti/TauCeti` for each of: hermite; `exists_ne_zero_three_pow…`;
  Morse; eutactic; perfect form; systole; Teichm; Weil–Petersson; Deligne–Mumford / stable curve / nodal;
  Nielsen; vanishing cycle / Picard–Lefschetz; Morse lemma; binary quadratic / reduced form; elliptic point /
  stabilizer of ρ; Bolza / Klein quartic; j-invariant; topological Morse / Clarke.
- `ls` of `ZLattice/`, `IntegralLattice/PosDef/`, `RootLattice/TypeA/`, `Analysis/Calculus/Morse/`,
  `Geometry/Manifold/Morse/`, `RingTheory/Node/`, `AlgebraicGeometry/Curves/Node/`.
- Hits grouped by directory and read through module docstrings and declaration lists.

## Sources (to read and grade in 0(b))

Akrout (the systole is a topological Morse function); Bavard (Voronoi theory for the systole); Schmutz Schaller
(critical points of the systole, genus 2); Jenni (the Bolza surface maximises the genus-2 systole); Hermite and
Lagrange/Gauss (`γ₂ = 2/√3`, reduction of binary forms); Voronoi (perfect and eutactic forms); Deligne–Mumford
(nodal boundary); Kerckhoff (Nielsen realisation, 1983); Wolpert (Weil–Petersson convexity, 1987); Tate curve;
Picard–Lefschetz and Morse polynomials (Serre, *Topics in Galois Theory*).
