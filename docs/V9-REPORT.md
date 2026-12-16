# V9: routes to the Gross–Zagier derivative formula — decision document

16 December 2026. Read-only survey. No repository was edited, nothing was committed, no `lake build` was run.

## 0. Conventions

* `$FW` = the workshop root (branch `deep/2026-12-14-part2`); Lean paths below are relative to `$FW/tau-track/TauTrack/` unless stated.
* `$GP` = `tau-track/TauTrack/GrossPrime/` (then on branch `deep/gross-prime` at `0e8a617`; merged since, STRUCTURES 1.315).
* `$TC` = `tau-track/.lake/packages/TauCeti/` (pin `0ebf08ec`, 1 Dec 2026).
* `$MSF` = `git grep … origin/main` in morley-smith-formal (`71ccaa7`, 14 Dec).
* Labels: **[G]** name or path confirmed by `git grep`/`sed` in this run; **[M]** cited from TauCetiRoadmap `GrossZagierAndArithmeticHeights` (repo HEAD `2eed295`, read to stdout through `gh api`), numbering as in that roadmap and not checked against the original papers; **[R]** recalled literature, not checked in this run; **[E]** size estimate (lines of Lean). Section, proposition and page numbers for Gross–Zagier (GZ, Invent. Math. 84 (1986)) are as the roadmap gives them [M].

Target (GZ V (2.1), roadmap 8.19 [M]): for `E/ℚ` optimal of conductor `N`, `K = ℚ(√D)` with `D < 0` odd fundamental and every `p | N` split in `K`, `y_K ∈ E(K)` the Heegner point,

  `L′(E/K, 1) = 8π² ⟨f, f⟩ ĥ_K(y_K) / (u² √|D| · deg φ)`   (Manin constant `1`; `u = |O_K^×|/2`).

The normalisation of `ĥ_K` against TauCeti's `canonicalHeight` must be fixed once; `scripts/numerics/gross_zagier_11a.py` [G] asserts the companion form `L(f,1) L′(f_D,1) √|D| = 8π²⟨f,f⟩ ĥ(R_D)/2` for 11a1 and `D = −7, −8, −19, −43` to `10⁻²⁵`, with `R_D` the minus part on the twist.

## 1. Summary and recommendation

**Recommendation: Route A (classical Gross–Zagier), split as follows.**

1. **Analytic half in Lean, now.** The Rankin–Selberg identity is already proved on `Re s > 0` inside `petersson_trace_eq_central_L_product` (`GrossZagier/RankinSelbergOne.lean`, local `have heq_U` at line 4154 [G]); exporting it gives T002 targets 2–3 almost for free. Then T001 (weight-two holomorphic projection with Hecke's trick) and the coefficient formula GZ IV (6.9)(ii) at the coefficients actually needed.
2. **Algebraic half: heights taken on `E`, not on `J₀(N)`.** TauCeti has `canonicalHeight` on elliptic curves [G] but no Jacobian of a curve and no Hecke correspondences [G, searches in §6]. The corpus has explicit parametrisations (`X₀(11) = 11a1`; `X₀(37)⁺ → 37a1` in `BSDLadder/EichlerShimura37.lean` and `X0ThirtySevenCurve.lean` [G]) and the Hecke relation on the parametrisation `PeriodBridge.sum_param_primitiveReps_of_heckeT` (`Σ φ(Aτ) = a_ℓ φ(τ)`, `HeegnerDenom/HeegnerValues.lean` [G]). Working with Néron local heights on `E` and the projection formula along `φ` avoids `J₀(N)` entirely.
3. **First instance at genus one: `N = 11`, `D = −7`, coefficient `m = 3`.** There `S₂(Γ₀(11))` is one-dimensional, `X₀(11) = E`, `h(−7) = 1`, `u = 1`, `r(3) = 0` (3 is inert in `ℚ(√−7)`), and in the finite-height formula (roadmap 7.102 [M]) the only term has `n = 1`, where `σ′(1) = 0`. So, by GZ's formula, the finite part of `⟨c, T₃ d⟩` vanishes and the identity is purely archimedean; and the finite local heights can in any case be computed from explicit points over the ring class field of conductor 3 (degree 4 over `K`) instead of from quasi-canonical liftings. This instance yields `L′` of the twist `11a1^{(−7)}` (conductor 539; rank one, `finrank_twistModel_neg7_eq_one` [G]).
4. **Then 37a1 over `ℚ(√−7)`, coefficients `m ∈ {3, 5}`.** `S₂(Γ₀(37))` is spanned by `f_a, f_b`; the matrix `(a_m(f_a), a_m(f_b))_{m=3,5} = ((−3, 1), (−2, 0))` has determinant 2 (checked in this run by counting points of `y² + y = x³ − x` and `y² + y = x³ + x² − 23x − 50` mod 3 and 5), so two coefficients separate the components. For `m ≤ 5` one has `m|D| − nN = 7m − 37n < 0` for every `n ≥ 1`, and `r(3) = r(5) = 0`, so the finite part vanishes term by term in GZ's formula. The curve `X₀(37)` has genus 2, but heights are taken on `E_a = X₀(37)⁺` through the degree-2 map; `y_K = (0,0)` is already proved (`Heegner/Level37.lean`, `XY_tauQ37` [G]).
5. **Named inputs, if the owner agrees after the searches in §6:** the archimedean local identity (GZ II) and, for general statements only, the finite local identity (GZ III). The Néron local decomposition of `ĥ` on elliptic curves and the Manin constant at 11 and 37 are formalisable from what exists and should not be inputs.

**Route B (Kudla programme) is not recommended.** It needs everything Route A's algebraic half needs (local intersection numbers of CM cycles on an integral model, Green functions at infinity) plus incoherent Siegel Eisenstein series, their derivatives and Gross–Keating-type local densities, and arithmetic Chow groups. The corpus's Siegel material (S65) is coherent, holomorphic, level 1, weight `k > 6`; reuse is pattern-only.

**Route C (via GrossPrime) is not a real route to the derivative formula.** GrossPrime treats the definite case `χ_D(N) = −1` (Gross 1987, special values `L(f,1)L(f⊗χ_D,1)`), with Gross's pairing on the supersingular module of `B_{N,∞}`. The Gross–Zagier case has every `p | N` split, and its finite heights at an inert prime `p` live in `B_{p,∞}` with Eichler orders of level `N`: a different algebra for each `p`. GrossPrime supplies a template and cross-checks for the supersingular counting, not a route. Known `p`-adic routes through Gross points (Bertolini–Darmon, Invent. Math. 126 (1996), 131 (1998) [R]) give `p`-adic logarithms of Heegner points, not `ĥ`.

**Three biggest missing pieces (Route A).**

1. **The archimedean height identity (GZ II, Prop. (5.8) [M]):** the Néron symbol at infinity of a Heegner divisor against its Hecke translate equals the regularised automorphic Green function sum, expressed with `Q_{s−1}` (Legendre second kind) at `cosh d = 1 + 2nN/(m|D|)`. Needs Green functions on `Γ₀(N)\ℍ` with cusps, their regularisation at `s = 1`, and the comparison with Néron's function on `E(ℂ)`. [E] 5000–9000.
2. **Weight-two holomorphic projection with Hecke's trick at level `N` (T001)** and the **coefficient formula GZ IV (6.9)(ii)**, including the Fourier expansion in `x` of the weight-one non-holomorphic Eisenstein series at level `N|D|` and its `s`-derivative. [E] 3000–6000 (T001) + 1800–2400 (Eisenstein expansion, CS-GROSS-ZAGIER-G1 estimate) + 2000–4000 (coefficients).
3. **Néron local heights on elliptic curves and `ĥ = Σ_v λ_v`** (Néron 1965; Tate; Silverman, *Advanced Topics*, Ch. VI [R]). Absent in Mathlib, TauCeti at pin and the corpus (§6). TauCeti has the Weierstrass σ-function, the main ingredient at infinity. [E] 2500–5000.

## 2. Route A: components

### 2.1 Analytic half

| # | Component | Exists [G] | Missing | Size [E] |
|---|---|---|---|---|
| A1 | Rankin–Selberg unfolding of `⟨f, Θ_K·E*(·,s)⟩` at level `N|D|`, all `s` | `GrossZagier/RankinSelbergOne.lean`: `rsLambda` (l. 2843), `differentiable_rsLambda`, `rsLambda_eq_integral`, `rsLambda_at_one`, `rsLambda_eq_dirichlet` (Re s > 7/2), `petersson_trace_eq_central_L_product` (l. 4059; any `N`, `D < 0` fundamental, `IsWeightTwoHeckeSeq`, real coefficients). Inside its proof: `let G s := 2 M^{2s} (4π²)^{−s} Γ(s)² · ModularForm.L two_pos f s · ModularForm.L two_pos (twistChiD N hD_fund f) s` and `have heq_U : EqOn (rsLambda hD_fund f (etaWeightND N hD_fund)) G {s ∣ 0 < s.re}` | Export `heq_U` as a lemma; differentiate at 1: if `L(f,1) = 0` then `rsLambda′(1) = 2M²(4π²)⁻¹ L′(f,1) L(f⊗χ_D,1)` (T002 targets 2–3); differentiation under the integral (target 1) | 300–1500 |
| A2 | `L(E/K,s) = L(E,s) L(E^D,s)` | Product form inside `G` (A1); `Heegner/Level37Twist.lean`: `L_twist_seven_ne_zero`, `L_twist_four`; `Heegner/BirchManin.lean`: `gaussSum_mul_L_twistForm` | Packaging | <200 |
| A3 | Weight-one Eisenstein series with genus character, Fourier expansion in `x`, derivative in `s` | `S69/TwistFE.lean`: `completedTwist`, `completedTwist_eq_mellin`, `differentiable_completedTwist`, `completedTwist_two_sub`, `twistFEPair`; template `Zeros/EisensteinFourier.lean` (weight 0, level 1, Bessel `K`, `eisFourierCoeff`, `hasSum_eisFourierCoeff`); TauCeti `Complex.legendreQ`, `hasDerivAt_legendreQ`, `isBigO_legendreQ_add_half_log_nhdsGT_one` (`Analysis/SpecialFunctions/Legendre/SecondKind.lean`) | The weight-one, level-`N|D|` expansion and its `∂_s` at `s = 1` (T002 target 4) | 1800–2400 |
| A4 | Trace `N|D| → N` and adjointness | `traceMF`, `peterssonInnerCosetsMF_traceMF_right` (RankinSelbergOne) | — | 0 |
| A5 | Holomorphic projection, weight 2, Hecke's trick (T001) | Templates `ShimuraKohnen/PoincareUnfold.lean`, `PoincareSeedN.lean` (Jacobi Poincaré series, level 1). PaperLib `ModularForms/GrossZagierProjection.lean` exists but is not to be ported (`docs/PAPERLIB-SCAN-2026-12-05.md` l. 90, 154) | Poincaré series on `Γ₀(N)`, reproducing property, weight-2 limit with growth control (Sturm's formula) | 3000–6000 |
| A6 | Coefficient formula GZ IV (6.9)(ii) [M: roadmap 6.78] at `(m,N) = 1` | Arithmetic shape `Σ σ′(n) r(m|D| − nN)` already handled in the inert case: `GrossZagier/GrossTraceLocal.lean`, `GrossTraceAllD.lean`: `localTraceSum`, `localTraceSum_mul`, `grossTraceInterior`, `grossTraceRHS`, `rK`, `rGenus`, `qExpansion_traceMF_thetaKProd_coeff` (stated for `χ_D(N) = −1`) | The archimedean `Q_s`-sum term, its limit `s → 0`, the `κ` constant term; split-case version of the local sums | 2000–4000 (much less if only `m = 3` at `(11, −7)`, or `m = 3, 5` at `(37, −7)`, where the `n`-sum with `m|D| − nN > 0` is empty or vanishes) |
| A7 | Newform detection, multiplicity one | TauCeti `mem_cuspFormsOld_of_forall_coprime_qExpansion_coeff_eq_zero` (Miyake 4.6.8), `MultiplicityOne`, `PeterssonAdjoint`; corpus `IsWeightTwoHeckeSeq` (`GrossProjections.lean`, instances at 11, 37b, 32) | Not needed at the two instances (dimension 1, resp. 2×2 system) | 0 |

### 2.2 Algebraic half (variant "heights on E")

| # | Component | Exists [G] | Missing | Size [E] |
|---|---|---|---|---|
| A8 | Heegner points as explicit points of `E` | `Heegner/Level37.lean`: `XY_tauQ37` (`y_K = (0,0)` for `D = −7`); `Heegner/Level11HeegnerSystem.lean`: `heegnerPoint omega_sq_neg7` (`y_K = (ω, 4ω − 4)`), `heegnerPoints_11a1_Kneg7`; `Index11/AllPrimes.lean`: `twistPointNeg7 = (36, −484)` on `E^{(−7)}`, `exists_two_nsmul_twistPointNeg7`, `nsmul_ne_twistPointNeg7` (no `n ≥ 3`) | Explicit Hecke translates: the CM points of conductor `m = 3` (and `5` at 37) on `E`, over ring class fields of degree 4 (resp. 6) over `K` | 500–1500 per instance |
| A9 | Hecke on the parametrisation | `PeriodBridge.sum_param_primitiveReps_of_heckeT` (`HeegnerDenom/HeegnerValues.lean`); `BSDLadder/EichlerShimura37.lean` (`traces37`, `derivative_zP`: pull-back of the invariant differential is `f(q) dq/q`) | Statement as an identity of divisors on `E` (not only of point sums) where the local symbols need it | 300–800 |
| A10 | Canonical height on `E` | TauCeti `canonicalHeight`, `canonicalHeightRat`, `neronTatePairingRat` (`NumberTheory/…/CanonicalHeight/{Basic,Isogeny,Limit,Rational}.lean`), `MordellWeil/Regulator/Basic`; upstream after pin `CanonicalHeight/GaloisAverage.lean` (`canonicalHeightRat_average`) | — | 0 |
| A11 | Néron local heights `λ_v` and `ĥ = Σ_v n_v λ_v / [L:ℚ]`, plus the Néron-symbol form for degree-0 divisors | TauCeti Weierstrass σ (`Analysis/SpecialFunctions/Elliptic/Weierstrass/{Sigma,ReducedSigma,Legendre,Addition}.lean`, `Analysis/Complex/AppellHumbert/LatticeSigma.lean`); corpus height bounds (`Index11/HeightBoundTwists.lean`) | All of it (absence listing §6.2) | 2500–5000 |
| A12 | Finite local symbols at the instance | — | Explicit computation over the ring class field (good primes: denominators of `x`; bad prime `N`: Tate's algorithm data, corpus has Tamagawa files `S48/Tamagawa11.lean`) | 500–1500 per instance |
| A13 | Finite local symbols in general (GZ III (9.2), (9.7), (9.11) [M]): Serre–Tate, Gross's quasi-canonical liftings, intersection on `X₀(N)/ℤ_p` | TauCeti `FormalGroup/Deformation/LubinTate.lean` (`FormalGroup.lubinTateLaw`; universality not proved), `FormalGroup/LubinTate/*`, `ModuliProblem.gammaZero` (`AlgebraicGeometry/ModularCurve/Gamma/Zero.lean`), Néron models, vertical intersection numbers over DVRs | Quasi-canonical liftings (0 hits), integral model of `X₀(N)` as a scheme, intersection pairing on it | very large; candidate input (I3) |
| A14 | Archimedean local symbols (GZ II [M]) | TauCeti `legendreQ` API (A3); upstream after pin `Legendre/SecondKind/Derivative.lean` (flux `(1 − t²)Q′ → 1`, Green-function normalisation, cites GZ II §2); corpus `S75/WeilLaplacian.lean`, `ExplicitFormula/ArchCompare` (Green kernel of `D² − 1/4` on `ℝ`, not automorphic) | Automorphic Green function `G_{N,s}` on `Γ₀(N)\ℍ`, regularisation at `s = 1`, cusp terms, comparison with Néron's function on `E(ℂ)` (uniqueness of harmonic functions) | 5000–9000; hardest component; candidate input (I2) |
| A15 | Constants: `⟨f,f⟩ ↔` period area, `deg φ`, Manin constant | `Szpiro/ModularDegree11.lean` (Zagier's degree formula `deg φ · Area(ℂ/Λ_E) = 4π²⟨f,f⟩` modelled at 11); `PeriodBridge/Manin.lean`: `manin_L_one_mem_omegaLattice`, `exists_rat_L_one_eq_mul_of_isRealPeriod`, `exists_isRealPeriod_omegaLattice`; `S51/ManinInput.lean`; `Szpiro/Differential11.lean` (Vélu's `11a3 → 11a1` preserves the differential); `EichlerShimura37` (`derivative_zP`) | Zagier's formula at 37 (`deg φ = 2`) and the Manin constant as a statement at 11 and 37 | 500–1500 |

Variant "heights on `J₀(N)`" (the literal GZ formulation, roadmap Layers 2–5 [M]) would add: the Jacobian of a curve over `ℚ`, Néron–Tate on it, the Hecke algebra on `J₀(N)` and the isotypic decomposition. None exists at the TauCeti pin; TauCeti has the Picard functor and `HasPicardScheme` as a property (`AlgebraicGeometry/PicardFunctor/Scheme.lean` [G]), not a construction for curves. The roadmap's own STATUS (to `5979d7e`, 13 Dec [M]) marks Layers 2–9 unassessed.

**Hardest single component:** A14, the archimedean identity.

**Numerical instance.** Cheap at `(11, −7)`: genus one, one coefficient, finite part zero by counting. `gross_zagier_11a.py` already asserts the global identity there. Moderate at `(37, −7)`: two coefficients and a degree-2 parametrisation. What is still missing is a script that checks the *local* splitting (archimedean value equals the GZ `Q`-sum; finite local heights of the explicit points vanish) at `m = 3`, resp. `m = 3, 5`. This was the open next step `scripts/numerics/gz_kernel_37.py` in `docs/CS-GROSS-ZAGIER-G1.md` [G] (not written).

## 3. Route B: components (Kudla programme)

| # | Component | Exists [G] | Missing |
|---|---|---|---|
| B1 | Incoherent Eisenstein series (weight 1 genus 1 for CM 0-cycles, KRY IMRN 1999; weight 3/2 genus 2, Kudla Ann. Math. 1997) [R] and the derivative of their Fourier coefficients | S65: `SiegelEisensteinCoeff` (coherent, level 1, weight `k > 6` even, singular coefficients, `garrett_sum_rule`), `KaufholdCohen` (Cohen local factor, odd `p`), `PluckerSingularSeries`; TauCeti `IntegralLattice/LocalDensity` (automorphism densities `α_p(A,A)` only); upstream after pin `NumberTheory/HermitianLocalDensity/ChoYamauchiWeight.lean` (`TauCeti.choYamauchiWeight`, cites Cho–Yamauchi, Li–Zhang) | Incoherent collections, Weil representation on adelic Schwartz functions (present upstream in TauCeti according to `gh search code "Kudla"`, not checked at the pin), Whittaker derivatives, representation densities / Siegel series |
| B2 | Kudla's arithmetic special cycles with Green functions | — | Arithmetic Chow groups (Gillet–Soulé), Kudla Green functions |
| B3 | Local intersection numbers (Gross–Keating) | — (0 hits in TauCeti at pin, `$MSF`, corpus, `gh search code`) | All |
| B4 | Arithmetic Siegel–Weil on `X₀(N)` (Du–Yang, Adv. Math. 2019 [R]); boundary terms at cusps | — | All |
| B5 | Passage to `L′` (arithmetic inner product formula; YZZ 2013 still uses holomorphic projection [R]) | Böcherer/Yoshida genus two: `GrossZagier/YoshidaGenusTwo.lean`, `SiegelMetaplecticBSD.lean` | All of the arithmetic part |

Hardest: B2 with B3. No cheap numerical instance of the derivative formula; the cheap Route-B-flavoured instances are singular moduli (Gross–Zagier, Crelle 355 (1985) [R]), which do not give `L′(E/K,1)`.

## 4. Route C: GrossPrime

| Item | Content [G] |
|---|---|
| Scope | Generic files `Agree` (129 lines), `Formula` (251), `HeckeTheta` (220), `HeightForm` (215), `Orthogonality` (148), `PrimeD` (306), `SmallD` (343); 16504 lines in all; levels 11, 17, 19, 67, 73, 89, 109, 113 |
| Main results | `gross_formula` (`√|D| L(f,1) L(f⊗χ_D,1) = 2π²⟨f,f⟩ (Σ ψ_i e_i)² / ⟨ψ,ψ⟩`), `GrossProp64`, `traceMF_eq_heightForm`, `heightForm`, `heightForm_split`, `heightForm_right_of_eichler`, `gross_formula_of_orth`, `grossPoint`, `wpair_grossPoint`, `petersson_heightForm_eq_zero`, `grossTraceInterior_of_primeDiscr`, `grossProp64_of_primeDCheck`; all under `χ_D(N) = −1` |
| Why not a route | Definite case, special value not derivative; `heightForm` is Gross's pairing on the supersingular module, not Néron–Tate; at a split level there is no Gross point |
| What it gives Route A | (i) Proof pattern for "trace of theta product = height-type form" (`traceMF_eq_heightForm`) that A6 + A9 imitate; (ii) counting of supersingular intersections: at an inert `p`, the `n = 1` layer of GZ III's local height is a Gross pairing in `B_{p,∞}` with an Eichler order of level `N` — template and numerical cross-check for A13; (iii) the Brandt-module data of `docs/STRUCTURES.md` 1.312 (`TernarySplit/Q{p}*`, `BrandtEigenline`, `BrandtCurveTrace`, `BrandtThetaCompare`) are for `B_{N,∞}` maximal orders, so reuse for A13 is structural only |

## 5. Rank-one strong BSD on top of the formula

For 37a1 (from `y_K = (0,0)` over `ℚ(√−7)`) and, as a by-product, for `11a1^{(−7)}`.

| Ingredient | 37a1 [G] | `11a1^{(−7)}` [G] | Missing |
|---|---|---|---|
| BSD quotient and statement | `BSDLadder/BSD37LeadingCoeff.lean`: `bsdQuotient_E37Q`, `birchSwinnertonDyer_E37Q_iff` (BSD ⇔ `Finite Ш → L′(f,1) = Ω R #Ш`), `regulator_E37Q_eq` | `Index11/Descent/Rank.lean`: `nonempty_addEquiv_twistModel_neg7` (`E^{(−7)}(ℚ) ≅ ℤ`) | Statement file for the twist |
| Exact constant | Roadmap 8.19 [M]: `8π²⟨φ,φ⟩/(deg f · √7)` at `D = −7`, `u = 1` | `gross_zagier_11a.py` (numerical) | Normalisation of `ĥ_K` versus TauCeti `canonicalHeight` on `K`-points |
| `L′(E,1) ≠ 0`, `L(E^D,1)` | `TwistFamily/Deriv37.lean`: `deriv_L_newform37_ne_zero_cert`; `L_twist_seven_ne_zero` | `L_curve11a2_one_eq_period_div_five` (`BSDLadder/Level11BSDConsolidation.lean`) | — |
| `⟨f,f⟩` ↔ periods | `exists_isRealPeriod_omegaLattice` | `Szpiro/ModularDegree11.lean` | Zagier's degree formula at 37 (`deg φ = 2`) |
| Manin constant | `derivative_zP` (pull-back `f dq/q`) | `X₀(11) = 11a1`; `Szpiro/Differential11.lean` | Packaging as `c = 1`; general case Česnavičius, Compositio 154 (2018) [R] — formalisable at these levels, not an input |
| Index of `y_K` | `exists_index_E37Q` (`ĥ((0,0)) = n²R`, `n ≥ 1` only) | `nsmul_ne_twistPointNeg7` (`n ≥ 3` excluded), `exists_two_nsmul_twistPointNeg7` | `n = 1` for 37a1 (descent + height bound, pattern of `Index11/`); `n ≠ 2` for the twist point |
| Tamagawa, torsion | `tamagawaProduct_E37Q`, `card_torsion_E37Q` | `torsion_twistModel_neg7_eq_bot` | Tamagawa numbers of the twist at 7, 11 |
| Ш | `sha_torsionBy_two_curve37a1`; `kolyvagin_37a1_of_heegnerPoints`, `rank_and_sha_37a1_three_of_heegnerPoints` (conditional on a `RingClassHeegnerPoints` system) | `sha_twistModel_neg7_two_eq_bot`; `kolyvagin_11a1_Kneg7_unconditional` (plus part, odd `p ≠ 5, 11` inert) | Unconditional ring-class Heegner system for 37a1 (pattern: `mkRingClassHeegnerPoints heegnerBase_Kneg7`; only 11, 17, 19 have one); minus-part Kolyvagin for the twist; all `p`-primary parts (T019, depth `n`); exceptional primes (2, 7, 37, resp. 5, 7, 11) |

None of these needs a named input. The general Kolyvagin theorem is already in Lean (`Kolyvagin/Main.lean`: `kolyvagin_rank_and_sha_over_K_of_local`, `kolyvagin_over_rat_of_sign_neg_one_of_local` [G]).

## 6. Named-input candidates and the searches behind "absent"

Policy (owner, 16 Dec 2026): exact classical theorems, precisely stated, attributed, true, not implying the conclusion, only after a thorough search shows formalisation is out of reach. Decisions are the owner's; the "attempt the walls" rule applies, so these are proposals.

### 6.1 Candidates

**I2. Archimedean Gross–Zagier identity (GZ II, Prop. (5.8) with §§2–5 [M]).** Formulated on `E`, to avoid `X₀(N)` as a Riemann surface:

```
-- E : WeierstrassCurve ℚ, minimal, conductor N; φ : the corpus parametrisation (ℍ → E(ℂ));
-- λ∞ : E(ℂ) \ {0} → ℝ  Néron's archimedean function (to be defined via TauCeti's σ, A11);
-- x : Heegner point of discriminant D on X₀(N) (as τ ∈ ℍ), Tm x : its Hecke translates
-- (primitive integer matrices of determinant m, lower-left ≡ 0 mod N), (m, N) = 1, r(m) = 0.
theorem GZ_arch (…) :
  Σ_{σ : H_m ↪ ℂ} Σ_{A} [ λ∞(φ(σx) − φ(σ(Ax))) − (cusp terms) ] =
    lim_{s→0} ( −2 Σ_{n≥1} σ_𝒜(−n) r_𝒜(m|D| + nN) · Q_s(1 + 2nN/(m|D|)) − (hκ/u²) σ₁(m) / s )
    + (hκ/u²) [ σ₁(m) (log(N/|D|) + 2 Σ_{p|N} log p/(p² − 1) + 2 + 2 ζ′/ζ(2) − 2 L′/L(1,ε))
                + Σ_{d|m} d log(m/d²) ]
```

with `Q_s = Complex.legendreQ` (TauCeti). It mentions no `L`-function of `E` and no global height, so it does not contain the conclusion. Status: TauCeti is building GZ II §2 ingredients upstream (`Legendre/SecondKind/Derivative.lean`, after our pin), so "out of reach" is **not** established; recommend confirming it numerically first (script, §7) and deciding after the next TauCeti scan. At the two instances it is a single identity of real numbers.

**I3. Finite Gross–Zagier identity (GZ III, (9.2), (9.7), (9.11); total 7.102 [M]).** Needed only for general statements; at `(11, −7, 3)` and `(37, −7, 3/5)` the finite part is computed directly (A12). Statement shape: for every prime `p ∤ N` (and with GZ's modification at `p | N`), `Σ_{v | p} ⟨c, T_m d^σ⟩_v = −u² Σ_{0 < n ≤ m|D|/N} σ′_𝒜,p(n) r_𝒜(m|D| − nN) + (improper term at r_𝒜(m) ≠ 0)`, with `σ′_𝒜(n) = Σ_{d|n} ε_𝒜(n,d) log(n/d²)`. Requires a Lean notion of local symbol on `X₀(N)` or (variant on `E`) the pull-back along `φ`; quasi-canonical liftings (Gross, *On canonical and quasi-canonical liftings*, Invent. Math. 84 (1986) [R]) have 0 hits everywhere searched. Strongest case for a named input among all components.

**I1 (coarse alternative, not preferred).** GZ's height identity (roadmap 8.6 [M]): `⟨c, T_m c^σ⟩ = u² a_{m,𝒜}` with `a_{m,𝒜}` the explicit sum of 6.78. Equivalent to I2 + I3 + A11; larger and harder to audit.

**Not inputs** (formalisable from existing material): Néron local heights (A11); Manin constant at 11 and 37 (A15); Kolyvagin depth `n` (T019); index computations.

### 6.2 Search record (this run, 15–16 Dec 2026)

*TauCeti at pin `0ebf08ec`*, `git grep -l -i -e PATTERN -- '*.lean'` in `$TC`:
* `Gross-Keating`/`Gross–Keating`: 0. `quasi-canonical`, `canonical lifting`: 2 unrelated. `incoherent`: 1 unrelated. `Hecke correspondence`: 0. `Manin constant`: 0. `modular parametri`: 0. `holomorphic projection`: 6, all differential geometry.
* `local height`, `localHeight`, `Néron function`, `neron function`, `NeronLocal`, `Néron local`: 4 hits — `Combinatorics/Tiling/Lozenge/Cochain.lean`, `NumberTheory/Height/Polynomial/Factor.lean`, `NumberTheory/Height/Twisted/{Basic,Infimum}.lean`; none is a Néron local height on an elliptic curve.
* Gross–Zagier mentioned only in docstrings (`CanonicalHeight/Rational`, `Legendre/SecondKind`, two Burungale–Tian citations).
* Present: `legendreQ` API, `canonicalHeight`, `ModuliProblem.gammaZero`, `FormalGroup.lubinTateLaw`, Néron models, `PicardFunctor/*` (`HasPicardScheme` as a property), Weierstrass `Sigma.lean`.

*Corpus* `$FW/tau-track/TauTrack`, `git grep -l -i`: `local height`, `localHeight`, `Néron function`, `neronLocal`, `archimedean height` → only `BSDLadder/BSD37LeadingCoeff.lean` (its 8 Dec absence record: `localHeight`, `NeronFunction`, `archimedeanHeight`, `ellipticLog`, `GrossZagier`: none). Holomorphic projection, Poincaré series on `Γ₀(N)`, quasi-canonical, Gross–Keating, incoherent: no Lean declarations (Kudla named in 6 files, all statements or links).

*`$MSF` origin/main `71ccaa7`*: holomorphic projection 0; Poincaré series 0 (Lean); `legendreQ` 0; Green 2 (`ExplicitFormula/ArchCompare`, `WeilLaplacian`); quasi-canonical 0; Gross–Keating 0; incoherent 0; Kudla 6; Néron–Tate 0 (Lean); `localHeight` 0; Gross–Zagier 47 Lean files (31 in `GrossZagier/`, the special-value strand).

*Mathlib* (octo, scope `everything`, v4.37.0-rc1): 15 queries — "Neron-Tate canonical height pairing on an abelian variety", "local Neron height function at a place of a number field", "Jacobian variety of a smooth projective curve", "holomorphic projection of a non-holomorphic modular form", "Poincare series for congruence subgroup cusp form reproducing Petersson inner product", "Green's function on a modular curve automorphic Green function", "arithmetic intersection pairing on an arithmetic surface", "Hecke correspondence on modular curve X_0(N)", "Siegel series local Whittaker function representation density of quadratic forms", "quasi-canonical lifting of formal group endomorphisms", "Heegner point on modular curve", "Gross-Zagier formula derivative of L-function and height", "non-holomorphic Eisenstein series derivative in s Fourier expansion", "Atkin-Lehner theory newform with vanishing coefficients prime to level is zero", "Manin constant of an optimal elliptic curve". Every nearest hit at distance ≥ 0.816 and off topic (e.g. `WeierstrassCurve.Affine.Point.naiveHeight`, `ModularForm.isZeroAt_of_coeffZero_eq_zero`).

*GitHub* (`gh search code --language lean`, stdout only): `"Gross-Zagier"` 7 (unrelated); `"Gross–Zagier"` 11 (TauCetiRoadmap `EffectiveClassNumbers`, TauCeti `CentralSign`, `GaloisAverage`, `ArithmeticFamily`); `GrossZagier` 5 (TauCetiRoadmap `RankOneConverse`); `Heegner` 15 (facebookresearch/atlas-lean `HeegnerConductor`/`HeegnerIdeal`/`HeegnerIsogeny`/`StarkHeegnerWanted`, formal-conjectures, PaperLib `Cornacchia`, teorth/heegner-stark, TauCeti); `"holomorphic projection"` 13 (none modular); `"Neron-Tate"` 4 (unrelated); `"Gross-Keating"` 0; incoherent Eisenstein 1 (unrelated); `Kudla` 12 (TauCeti Weil representation, `HermitianLocalDensity/ChoYamauchiWeight`, one replay repository). `"quasi-canonical"` and `"Manin constant"`: **not completed** (HTTP 403 rate limit) — rerun before relying on them.

*TauCetiRoadmap* `GrossZagierAndArithmeticHeights` (via `gh api`, stdout): Layers 0a–9; STATUS: only 0a, 0, 1 partly begun; "Searches for a Gross–Zagier formula, Waldspurger's formula, Saito–Tunnell, the Manin constant and Faltings–Hriljac find nothing" [M]. `EffectiveClassNumbers/Suggested.lean`: full GZ "not statable at the pins" for lack of the Heegner construction on `X₀(N)`, its Jacobian isotypic components and the height comparison [M].

*Searches rerun by the reviewer (16 Dec 2026, after the rate limit):* `gh search code --language lean`
`"quasi-canonical"`: 2 hits. One is `google-deepmind/formal-papers` `PaperLib/Algebra/Hyperstructure/Defs.lean`, which is
unrelated. The other is `TauCetiProject/TauCetiRoadmap` `AnticyclotomicLocalUnits/Suggested.lean`, which lists "the
Lubin–Tate/quasi-canonical point carriers" as missing. `"quasicanonical"`: 0 hits. `"Manin constant"`: among the hits
are `khwilson/verified-lcalc`, "Lean verification of elliptic curve arithmetic and L-functions" (MIT, pushed
8 Dec 2026), whose `VerifiedLmfdb/Certificate/Facts.lean` has `ManinConstantFact` and `ModularParametrizationFacts`
certificate structures, and our own `BSDLadder/Traces389Feasibility.lean`. The verified-lcalc repository is a pointer
for rigorous L-value certificates. Per the project's rule, its proofs are not to be ported.

## 7. Smallest next tasks

**Gemini (Lean), smallest:** export the Rankin–Selberg identity and differentiate it.

1. In `GrossZagier/RankinSelbergOne.lean` (or a new `GrossZagier/Derivative/RankinSelbergDeriv.lean`), state and prove, under the hypotheses of `petersson_trace_eq_central_L_product`,
   `rsLambda_eq_gammaL : ∀ s, 0 < s.re → rsLambda hD_fund f (etaWeightND N hD_fund) s = 2 * (M:ℂ)^(2*s) * (4*π^2)^(-s) * Complex.Gamma s ^ 2 * ModularForm.L two_pos f s * ModularForm.L two_pos (twistChiD N hD_fund f) s`
   by moving the existing `heq_U` argument out of the proof (then rewrite the old theorem to use it).
2. `hasDerivAt_rsLambda_one_of_L_eq_zero`: if `ModularForm.L two_pos f 1 = 0` then `HasDerivAt (rsLambda …) (2 * M^2 * (4π²)⁻¹ * deriv (ModularForm.L two_pos f) 1 * ModularForm.L two_pos (twistChiD N hD_fund f) 1) 1`, using `differentiable_rsLambda` and the corpus `hasDerivAt_L_series` (`TwistFamily/`).
3. Stretch (T002 target 1): `deriv` of `rsLambda` at 1 as `∫ z in domainN (N*|D|), pairing 1 (thetaK hD_fund) f z * (z.im)⁻¹ * ∂_s completedTwist (scalePt (N*|D|) z) φ 1`, by dominated differentiation using `isBigO_thetaFE`.

[E] 300–1500 lines; no new mathematics; unblocks the analytic half at 37a1 and 11a1.

**Claude (numerics), in parallel:** `scripts/numerics/gz_local_split.py` asserting, at `(11, −7, m = 3)` and `(37, −7, m ∈ {3, 5})`: (a) explicit CM points of conductor `m` on `E` (exact, over the ring class field); (b) the finite Néron local heights of the relevant degree-0 divisors vanish; (c) the archimedean Néron sum equals the I2 right-hand side to `10⁻²⁵`. This tests §1 items 3–4 before any Lean is written on the height side.

**After that, in order:** A11 (Néron local heights on `E`, Gemini-sized, Silverman Ch. VI as the guide), T001 restricted to the needed coefficients, A3 + A6 at `m = 3`, then the owner's decision on I2/I3.

## 8. Credits

Gross and Zagier (1986) for the formula and its proof; Gross (1987) for the definite case behind GrossPrime; Hecke and Sturm for the holomorphic-projection method; Néron and Tate for local heights; Kolyvagin for the Euler system bound; Kudla, Rapoport and Yang, Yuan–Zhang–Zhang, Li–Zhang, Du–Yang, Cho–Yamauchi for the arithmetic Siegel–Weil route; Bertolini–Darmon for the `p`-adic route through Gross points; Mazur, Abbes–Ullmo and Česnavičius for the Manin constant; Zagier for the degree formula; Cremona for the curve data. The TauCetiRoadmap authors' layer decomposition was used as the reference map of the classical proof.
