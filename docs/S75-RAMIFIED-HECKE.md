# S75: ramified Hecke characters, our own functional equation (construction sheet, 6 Dec 2026)

The owner's choice (6 Dec 2026): build the functional equation of `L(s, χ)` for ramified ray class characters
ourselves, in our own framework, rather than porting PaperLib's chain. It continues account §7.9
(`docs/ZETA-TATE-CONSOLIDATION.md`), which did the class group characters (conductor one).

## Target

Let `χ` be a primitive ray class character of a number field `K`, of conductor `𝔪 = 𝔣·∞_S`, with `S` the ramified real
places. Write `r₁`, `r₂` for the numbers of real and complex places. The completion is

`Λ(s, χ) = (|d_K| N𝔣)^{s/2} Γ_ℝ(s)^{r₁ − |S|} Γ_ℝ(s + 1)^{|S|} Γ_ℂ(s)^{r₂} L(s, χ)`.

It should be entire for `χ ≠ 1` and satisfy `Λ(1 − s, χ) = W(χ) Λ(s, χ̄)`, `|W(χ)| = 1`, with `W` a normalised Gauss sum
(Hecke 1918, 1920; Neukirch VII §6–§8).

Then account §7.9's chain runs for `χ`:
- the zeros;
- the Riesz identity, where the order at `0` is now `r₁ + r₂ − |S|`, since `Γ_ℝ(s + 1)` has no pole at `0`;
- the archimedean match, where the odd Dirichlet case of §7.8 is the template at the places of `S`;
- the explicit formula in PaperLib's shape;
- positivity under GRH, as a hypothesis.

## What exists (listed 6 Dec 2026)

**Our corpus first.** No functional equation for a ramified `χ` over a general `K`. The pieces we reuse:

| Piece | Where | Use |
|---|---|---|
| Class sum, normal form, conjugation, root number through the different | `S75/HeckeClassXi.lean` | the wrapper (H4) |
| Landau's nonvanishing at `1` | `S75/HeckeClassZeros.lean` | zeros (H5) |
| Riesz identity for an abstract completion | `S75/HeckeClassRiesz.lean` | H5, with a new order at `0` |
| The conj-even match, odd places | `S75/ArchCompareDirichlet.lean`, `ArchByPartsDirichlet.lean` | H6 |
| Coset split and finite Fourier transform producing the Gauss sum; odd one-variable Poisson | `S69/TwistTheta.lean` (`wTheta_inv`, `symplFT_chiWeight`, `tsum_shift_phase_lin`) | the template for H1 |
| `WeakFEPair` with a weight and its dual (`f ≠ g`) | `S69/TwistFE.lean` (`twistFEPair`) | the template for H2 |
| A ramified Hecke theta functional equation over `ℚ(i)` by shifted Poisson | `S42/GaussPsiL.lean` (`psiTheta_inv`) | the template and test case for H1 |
| Epstein functional equation on any lattice of the mixed space | `S41/EpsteinFE.lean` | a cross-check |
| `W` for `ψ` over `ℚ(ζ₁₂)` by Tate's local factors | `Zeta12/TateGlobal.lean` | a test value for `W` |

morley-smith-formal (`origin/main` 2aadd4e9) mirrors S41/S42/S69/Zeta12 under `EpsteinZeta/`, `HeckeCharacters/`,
`PsiRankinSelberg/` and `HeckeZeta12/`. It has nothing beyond the workshop.

**TauCeti (pin `0ebf08ec`).** Upstream `main` adds nothing relevant here.
- `Grossencharacter.heckeTheta χ I y = ε(χ) + Σ_{a ∈ I} χ_f(a) h(a) e^{−π Σ y_w |a_w|²}`, where `h` is the harmonic
  factor (`x_v` at `v ∈ S`).
- The summand is invariant under all units (`finiteCharacter_mul_harmonicFactor_unit`), so the unit group needs no
  congruence subgroup.
- `heckeMellinKernel`, with its continuity, decay and Mellin transform on `Re s > 1` as a cone integral
  (`hasMellin_heckeMellinKernel_sub`).
- Invariance of the kernel under principal ideals (`heckeMellinKernel_toPrincipalIdeal_mul`).
- Shifted harmonic Poisson summation on any lattice (`tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual`).
- The weighted gamma integral, giving `Γ_ℝ(s + 1)` at `P_w = 1`
  (`integral_archGaussian_mul_archWeight_mul_archNorm_cpow`).
- The Gauss sum `Grossencharacter.gaussSum`, with `‖τ‖ = √N𝔣` (`norm_gaussSum`) and `τ(χ, ay) = conj χ_f(a) τ(χ, y)`
  (`gaussSum_smul`).
- The trace-dual lattice (`mixedDual_idealLattice`, `mixedInner_mixedEmbedding_traceToEuclidean`), `FEPairWithLevel`,
  and the template for the unramified case, `completedPartialZeta`.

**Missing everywhere.** Five things:
- the inversion of `heckeTheta`;
- the kernel's functional-equation pair;
- the unfolding of the cone integral to a partial `L`-series;
- the class sum for `𝔣 ≠ 1`;
- `W(χ)`.

## Stages

- **H1. Theta inversion** (`S75/HeckeThetaInversion.lean`).
  - Use an integral ideal `I` prime to `𝔣`. Split `I` into the cosets of `𝔣I`; `I/𝔣I ≅ 𝓞/𝔣`.
  - Apply shifted harmonic Poisson summation on `σ(𝔣I)`. Turn the phase into `Tr`. Collapse the coset sum into
    `τ(χ)` with `gaussSum_smul`.
  - Result:
    `θ_χ(I, y) = (constant)·τ(χ)·N(y)^{−1/2} ∏_w y_w^{−P_w} θ_χ̄(I*, y⁻¹)`, with `I*` in the class of `(I𝔣𝔡)⁻¹`.
  - Templates: `S69/TwistTheta` and `S42/GaussPsiL`.
- **H2. Kernel inversion and FE pair** (`S75/HeckeKernelFE.lean`). Mirror TauCeti's `mellinKernel_inv` and
  `mellinKernelFEPair`, with `f₀ = g₀ = 0` when `ε(χ) = 0` and the root number from H1.
- **H3. Unfolding** (`S75/HeckeUnfolding.lean`). For `Re s > 1`, the cone integral of `hasMellin_heckeMellinKernel_sub`
  is the gamma product `∏ Γ_ℝ(s + P_w)·Γ_ℂ(s)` times the partial series `Σ_{𝔟} χ(𝔟) N𝔟^{−s}` over the integral ideals
  of one class. It is the weighted analogue of TauCeti's (private) `unitCone_integral_eq_tsum`.
- **H4. The completion and its functional equation** (`S75/HeckeRayXi.lean`): the class sum as in `HeckeClassXi`.
  - The completion is entire for `χ ≠ 1`.
  - `Λ(1 − s, χ) = W(χ) Λ(s, χ̄)`, with `|W| = 1`.
  - Conjugation.
  - Test values: Dirichlet characters at `K = ℚ` (Mathlib's `rootNumber`), and §7.9 at `𝔣 = 1`.
- **H5. Zeros and the Riesz identity**:
  - order one;
  - the strip;
  - `L(1, χ) ≠ 0` (TauCeti for `χ² ≠ 1`, Landau for quadratic `χ`);
  - the order `r₁ + r₂ − |S|` at `0`;
  - the Riesz identity with `G(2,2)` at the unramified real places, `G(1,2)` at `S` (the poles `−(1 + 2n)` of
    `Γ_ℝ(s + 1)`), and `G(1,1)` at the complex places.
- **H6. The explicit formula in PaperLib's shape.** The kernel is
  `log(|d_K| N𝔣) − (r₁ log π + 2r₂ log 2π) + (r₁ − |S|)ψ-term(μ = 0) + |S|ψ-term(μ = 1/2) + r₂ψ-term(λ = 1)`.
  - The constant `c = −κ̄ + n(γ + log 2π) − log(|d_K| N𝔣)` is expected, since `Γ_ℝ′/Γ_ℝ` at `1` and `2` appear again.
  - Then `rayClassExplicitFormula` and positivity.

H1 and H3 are independent; H2 needs H1; H4 needs H2 and H3; H5 and H6 need H4.

## Log

- 6 Dec 2026: sheet written; H1 and H3 started.
- 6 Dec 2026: H6's archimedean half done in `S75/ArchRay.lean`, for any gamma factor
  `Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}` and log-conductor `A`:
  - PaperLib's kernel `rayArchKernel` and route B′'s main term `rayRieszMain` (three towers `G(2,2)`, `G(1,2)`,
    `G(1,1)`);
  - the by-parts series `hasSum_rieszArchConj_rayRieszMain`;
  - the finite part `c = −κ̄ + (e + o + 2c₂)(γ + log 2π) − A` from the functional equation
    (`rayFinitePart_eq_of_logDeriv_zero_eq_neg_conj`);
  - the match `rayArchSide_eq_neg_rieszArchConj_rayRieszMain`, with the zero at `0` of order `e + c₂`;
  - instances: `ζ_K` and the class group characters (`e = r₁`, `o = 0`, `c₂ = r₂`), even and odd Dirichlet
    characters.
  For `χ` take `e = r₁ − |S|`, `o = |S|`, `c₂ = r₂`, `A = log(|d_K| N𝔣)`.
- 6 Dec 2026: H5's Riesz identity done in `S75/RayRiesz.lean` (`rieszRemainder_eq_rayRieszZeroSide_of`), for
  any primitive `ψ ≠ 1` and an abstract completion with gamma factor `Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`:
  `R_ψ(y) = Σ_ρ y^ρ/(ρ(1 − ρ)) + e G(2,2) + o G(1,2) + c₂ G(1,1) + c + (e + c₂)(1 + log y)`. The odd places need no
  shift and add nothing at `0`. Conductor one entered `HeckeClassRiesz` only through "`L` is its Dirichlet series on
  `Re s > 1` and entire"; here these are the inputs `hEq`, `hA`, for H4 to discharge.
- 6 Dec 2026: H5's nonvanishing done in `S75/RayNonvanishing.lean` for every modulus, given the same two inputs:
  `L(s, χ) ≠ 0` on `Re s ≥ 1` (`heckeLFunctionC_ne_zero_of_one_le_re_of_entire`). TauCeti's nonvanishing is general;
  only the bridge to `continuedLFunctionOfWeight` was conductor one. Landau's argument for quadratic `χ` goes through
  with `χ(𝔭) = 0` at the primes dividing `𝔪`, so `1 + ε + ⋯ + εⁿ ≥ 0` with `ε ∈ {0, ±1}`.
- 6 Dec 2026: H6 done from an abstract completion in `S75/RayExplicit.lean`. `IsRayCompletion ψ e o c₂ Q F` lists what
  H4 must deliver:
  - `L` is entire and is its Dirichlet series;
  - `F` is entire of order one;
  - `F = Q^{s/2} Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂} L` on `Re s > 0`;
  - `F(1 − s) = W·conj F(s̄)` with `W ≠ 0`.
  From these alone follow the strip, the zero symmetry, `F′/F` at `0` and `1`, the finite part, the Riesz identity,
  `IsRayCompletion.explicitFormula` (PaperLib's shape, kernel `rayArchKernel e o c₂ (log Q)`) and
  `IsRayCompletion.weil_positivity` under `HeckeGRH`. Witness: `heckeClassXi` (`isRayCompletion_heckeClassXi`), which
  also recovers §7.9's formula. What remains is H2–H4: construct `F` for ramified `ψ` and prove these fields.
- 6 Dec 2026: H3 done in `S75/HeckeUnfolding.lean`, for any `χ : Grossencharacter K 𝔪` and `J` prime to `𝔣`:
  - the cone integral is `w_K ∏_w Γ_ℝ(mult_w s + P_w) · χ_u(J) N(J)^{−s} · Σ_{𝔟 ∈ [J]⁻¹} χ_u(𝔟) N𝔟^{−s}`
    (`heckeCone_integral_eq`), by the unit-orbit parametrisation `heckeConeEquiv`;
  - so the centred kernel has Mellin transform
    `(|d_K| N𝔣)^{s/2} ∏_real Γ_ℝ(s + P_w) ∏_complex Γ_ℂ(s + P_w/2) · χ_u(J) · L_{[J]⁻¹}(s)`
    (`heckeCone_hasMellin_LSeries`, `HeckeCone.mellinConst_eq`); the powers of `2` cancel exactly.
  For H4: choose representatives `J_c` prime to `𝔣` and sum `χ_u(J_c)⁻¹ ·` over classes (`sum_classWeight`). Then
  match the result with `heckeLFunctionC ψ.character` for primitive `ψ`; an imprimitive `η` differs at the primes of
  `𝔪` not dividing `𝔣`.
- 6 Dec 2026: H1 done in `S75/HeckeThetaInversion.lean` (`heckeTheta_inv`), for any `χ : Grossencharacter K 𝔪` and
  any integral `𝔞` coprime to `𝔣`:
  `θ_χ(𝔞, y) = covol(σ(𝔣𝔞))⁻¹ (−i)^{Tr p} N(y)^{−1/2} ∏ y_w^{−P_w} ∏ mult_w^{P_w} τ(χ, y₀) conj N(σ(y₀)^p) ·
  θ_{χ⁻¹}(J, y*)`, with `J = y₀⁻¹(𝔣𝔞𝔡)⁻¹` and `y*_w = (mult_w |y₀|_w)²/y_w`. Here `y₀ ∈ 𝔣^∨` satisfies `y₀𝔣𝔡 + 𝔣 = 1`;
  such a `y₀` always exists (`exists_mem_dual_spanSingleton_mul_add_eq_one`).
  - Route: the coset split of `𝔞` mod `𝔣𝔞`, shifted Poisson read through the trace dual, and the finite Fourier
    collapse to the Gauss sum.
  - The dual series is the theta of `χ.inverse` (`tsum_dual_eq_heckeTheta_inverse`).
- 6 Dec 2026: H4a done in `S75/HeckeRayClassSum.lean`.
  - Representatives prime to any modulus in every class (`exists_mem_idealsPrimeTo_mk_eq`, from TauCeti's ray class
    surjections).
  - The class-summed kernel `Σ_c χ_u(J_c)⁻¹ (θ-kernel(J_c) − ε a₀)` has Mellin transform `mellinConst χ s · L(s, χ_u)`
    (`heckeClassSumKernel_hasMellin`).
  - For primitive `ψ`, with `rayGrossencharacter ψ := Grossencharacter.ofRayClassCharacter ψ.character`: weights
    agree, `P_w = 1` exactly on `S`, `ε = 1` exactly at conductor one, and
    `mellinConst = rayGammaFactor (r₁ − |S|) |S| r₂ (|d_K| N𝔣)` (`heckeClassSumKernel_hasMellin_rayGammaFactor`).
- 6 Dec 2026: H2 done in `S75/HeckeKernelFE.lean`, for any `χ`, integral `𝔞` coprime to `𝔣`, one `y₀` and
  `J = (y₀𝔣𝔡𝔞)⁻¹`:
  - the kernel inversion `K_χ(𝔞, 1/u) = W u^k K_{χ⁻¹}(J, u)` on the same fundamental domain, at level `1`
    (`heckeMellinKernel_inv`), with `k = 1/2 + Tr p/n` and
    `W = (−i)^{Tr p} τ(χ, y₀) conj N(y₀^p) / (√N𝔣 |N(y₀^p)|)`, `|W| = 1` (`norm_heckeKernelRoot`);
  - the pair `heckeKernelFEPair`; its `Λ(s/2 + q)` is H3's series on `Re s > 1`;
  - `Λ(s/2 + q) = W Λ^∨((1 − s)/2 + q)`;
  - when `ε(χ) = 0` (ramified, or `Tr p ≠ 0`): entire, of order one.
  `W` depends on `(χ, y₀)` only, not on `𝔞`.
- 6 Dec 2026: **H4 done; the sheet is complete.** `S75/HeckeRayXi.lean` (H4b):
  - `rayXi ψ := Σ_c χ_u(𝔞_c)⁻¹ Λ_c(s/2 + q)`, the class sum of H2's pairs, with one `y₀` (`y₀ = 1` when `𝔣 = 𝓞_K`) and
    integral representatives coprime to `𝔣`.
  - On `Re s > 1`, `rayXi ψ = rayGammaFactor (r₁ − |S|) |S| r₂ (|d_K| N𝔣) · L(s, ψ)`.
  - Entire and of order one; `L(s, ψ) = rayXi ψ · rayGammaFactorInv` is entire (`heckeLFunctionC_eq_rayXi_mul`).
  - The functional equation `rayXi ψ(1 − s) = W(ψ) conj rayXi ψ(s̄)`, with
    `W(ψ) = (−i)^{|S|} τ(χ, y₀) conj N(y₀^p)/(√N𝔣 |N(y₀^p)|) · ψ(y₀𝔣𝔡)` and `|W(ψ)| = 1`. The class factor
    `χ_u(𝔞_c)⁻¹ χ̄_u(J_c) = ψ(y₀𝔣𝔡)` is the same for every class because `J_c 𝔞_c = (y₀𝔣𝔡)⁻¹`.
  - `isRayCompletion_rayXi`, hence `rayClassExplicitFormula` (conductor `≠ 1`), `exists_isRayCompletion` and
    `rayClass_weil_positivity` for every primitive `ψ ≠ 1` (conductor one via `heckeClassXi`), under `HeckeGRH` as a
    hypothesis.
  Open: independence of `W(ψ)` from the choice of `y₀` and representatives; test values against Mathlib's Dirichlet
  `rootNumber` at `K = ℚ`.
- 6 Dec 2026: independence done (ab0a123, end of `S75/HeckeRayXi.lean`).
  - A ray completion is unique (`IsRayCompletion.unique`): two are entire and agree on `Re s > 0`.
  - So is its root number (`IsRayCompletion.root_unique`), since `F(2) ≠ 0`.
  - Hence the class sum from any representatives and any `y₀` is `rayXi ψ` (`heckeXi_eq_rayXi`), and
    `W(χ, y₀) · ψ(y₀𝔣𝔡) = W(ψ)` for every choice (`heckeXiRoot_eq_rayRootNumber`).
  Open: test values against Mathlib's Dirichlet `rootNumber` at `K = ℚ`.
- 6 Dec 2026: the calibration at `K = ℚ` done (3eb2122, `S75/RayRootRat.lean`). For a primitive Dirichlet character
  `χ ≠ 1` of conductor `N` and `ψ` its ray class character (TauCeti's `toPrimitiveRayClassCharacter`):
  - the ray gamma factor is `N^{s/2}` times Mathlib's `gammaFactor χ` (`rayGammaFactor_rat`);
  - every ray completion of `ψ` is `N^{s/2} Λ(χ, s)`, `Λ` Mathlib's `completedLFunction`;
  - `rayRootNumber ψ = rootNumber χ = τ(χ)/(i^a √N)` (`rayRootNumber_toPrimitiveRayClassCharacter`), by Mathlib's
    functional equation, `conj Λ(χ, s̄) = Λ(χ⁻¹, s)` (TauCeti's `LFunction_inv_conj`) and
    `IsRayCompletion.root_unique`.
  So our Gauss sum `τ(χ, y₀)`, the sign `(−i)^{|S|}`, the factor `conj N(y₀^p)/|N(y₀^p)|` and the twist
  `ψ(y₀𝔣𝔡)` reproduce Mathlib's normalisation with the standard additive character. Nothing in the sheet is open.
