# PR Title

`Add roadmap: YoshidaLiftsAndBochererConjecture (math.NT)`

---

# Pull Request Description

## Summary

This PR adds a new `math.NT` roadmap, `TauCetiRoadmap/YoshidaLiftsAndBochererConjecture/`, specifying the library infrastructure for:

1. **Definite quaternion norm lattices and Pizer orders** of non-squarefree reduced discriminant $D p^{2r} M$ (including explicit level-$32$ Pizer orders $R_1, R_2 \subset B_{2,\infty}$ of index $16$ in the Hurwitz maximal order and level-$37$ maximal-order / connecting-ideal models), their mass formula, local optimal embedding counts, class number formula, and Brandt–Hecke / Jacquet–Langlands realization.
2. **Degree-$2$ Siegel theta series and Yoshida lifts** $Y_k(f, g)$ ($k \ge 2$, scalar weight $2$ and higher weight via pluriharmonic polynomials), Siegel $\Phi$-cuspidality, nonvanishing criteria, good-prime Hecke equivariance on $\Gamma_0^{(2)}(N)$, and spinor $L$-function factorization $L^N(s, Y_k(f, g), \mathrm{spin}) = L^N(s, f) L^N(s - k + 2, g)$.
3. **Gross's (1987) definite-quaternion central-value formula** at prime and composite/Pizer levels (via Rankin–Selberg at $s = 1$ and local CRT trace factorization) and its comparison with adelic and half-integral weight Waldspurger formulas.
4. **Class-group Bessel averages $B(F, D, \Lambda)$ and Böcherer–Schulze-Pillot's theorem** (Böcherer's conjecture for Yoshida lifts, untwisted and class-character twisted), together with a reusable **Klein-quadric ($\Lambda^2 \mathbb{Z}^4 \cong \mathbb{Z}^6$) orbital vanishing criterion** and the level-$37$ (`37a1`) orbital Böcherer dichotomy.
5. **Birch–Stephens (1966) exact conductors, functional equations, and global root numbers** for all squarefree congruent-number elliptic curves $E_n : y^2 = x^3 - n^2 x$, **Tunnell's (1983) unconditional central $L$-value formulas** for all odd and even squarefree $n$, the level-$32$ Yoshida–Böcherer bridge, and **Tunnell's congruent-number criterion** (unconditional necessary condition, conditional BSD rank-clause equivalence, and unconditional witness at $n = 219$).

## Layer Overview

| Layer | Scope |
|---|---|
| **Layer 0** (`0.1`–`0.4`) | Definite quaternary connecting-ideal lattices, Pizer orders of level $D p^{2r} M$ ($r \ge 1$), explicit level-$32$ and level-$37$ Gram models, Brandt–Hecke algebra and Jacquet–Langlands transfer. |
| **Layer 1** (`1.1`–`1.4`) | Degree-$g$ quaternion Siegel theta series, scalar weight-$2$ and higher-weight pluriharmonic Yoshida lifts $Y_k(f, g)$, $\Phi$-cuspidality, and Atkin–Lehner / nonvanishing criteria. |
| **Layer 2** (`2.1`–`2.2`) | Good-prime degree-$2$ Hecke equivariance of $Y_k(f, g)$ on $\Gamma_0^{(2)}(N)$, Satake parameters, and spinor $L$-function factorization. |
| **Layer 3** (`3.1`–`3.4`) | Gross embedding vectors $e_{D, A}$, height pairings, composite/Pizer-level Rankin–Selberg trace factorization at $s = 1$, Gross's central-value formula, and Waldspurger comparison. |
| **Layer 4** (`4.1`–`4.4`) | Class-group Bessel averages $B(F, D, \Lambda)$, Böcherer–Schulze-Pillot's theorem for Yoshida lifts, general Klein-quadric ($\Lambda^2 \mathbb{Z}^4 \cong \mathbb{Z}^6$) orbital vanishing criterion, and the level-$37$ (`37a1`) orbital Böcherer dichotomy. |
| **Layer 5** (`5.1`–`5.4`) | Congruent-number curves $E_n$ and Fermat's $n = 1$, Birch–Stephens conductors/functional equations/root numbers for all squarefree $n$, Tunnell's odd & even central $L$-value formulas, level-$32$ Yoshida–Böcherer bridge, and Tunnell's criterion. |

## Cross-Roadmap Interactions

- **`SiegelModularForms`**: directly addresses that roadmap's *"Not owned here"* note for Yoshida lifts as constructions (beyond the type letter `Y`) and Böcherer's conjecture (for Yoshida lifts), while explicitly marking non-lift Böcherer / Gan–Gross–Prasad for $(\mathrm{SO}(5), \mathrm{SO}(2))$ as out of scope for a future roadmap.
- **`CMRankZeroConverse`**: Layer 5 (§5.2) proves the exact Birch–Stephens root numbers for all positive squarefree $n$ (and all signed fundamental discriminants via $E_{-n} = E_n$), discharging the congruent-number root-number input cited in `CMRankZeroConverse` §§5.3–5.4. *(No existing roadmap files are modified in this PR; if reviewers prefer wiring `CMRankZeroConverse` §§5.3–5.4 directly to `YoshidaLiftsAndBochererConjecture` §5.2 in the same PR per `CONTRIBUTING.md`, we are happy to add that follow-up commit.)*
- **`SelmerIwasawaCohomology`**: §5.2 supplies the global root numbers matching the two-primary Selmer parity signs of `SelmerIwasawaCohomology` §4.29.
- **Suppliers consumed (all verified at existing section numbers)**: `QuaternionArithmetic`, `QuaternionicModularForms`, `SiegelModularForms`, `ThetaSeries`, `IntegralLattices`, `ModularForms`, `LFunctions`, `GrossZagierAndArithmeticHeights`, `HalfIntegralWeightModularForms`, `GL2AutomorphicRepresentationsAndTransfer`, `EllipticCurves`, `EllipticCurveModularity`, and `ArithmeticStatisticsPartVI`.

## Files Included

- `TauCetiRoadmap/YoshidaLiftsAndBochererConjecture/metadata.toml` (`topic = "math.NT"`)
- `TauCetiRoadmap/YoshidaLiftsAndBochererConjecture/README.md` (definitive roadmap specification)
- `TauCetiRoadmap/YoshidaLiftsAndBochererConjecture/Suggested.lean` (target Lean 4 signatures against pinned Mathlib and Tau Ceti APIs)

Per `CONTRIBUTING.md`, the auto-generated roadmap lists (`README.md`, issue templates, `TauCetiRoadmap.lean`) are left untouched.

## Provenance & AI Attribution

- **Mathematical sources & prior formalization provenance**: Built from the classical literature (Yoshida 1980/1984; Pizer 1976/1980; Birch–Stephens 1966; Atkin–Li 1978; Tunnell 1983; Waldspurger 1981; Böcherer 1986; Gross 1987; Böcherer–Schulze-Pillot 1991/1997). Secondary formalization provenance for the concrete level-$32$ Pizer-order model, level-$37$ Klein-quadric orbital dichotomy, and Tunnell / congruent-number formalizations comes from the author's independent Apache-2.0 Lean 4 repositories (`morley-smith-formal`, DOI `10.5281/zenodo.24966373`; `morley-smith-workshop`, DOI `10.5281/zenodo.24966434`), treated as cited sources rather than specifications per `#porting-existing-work`.
- **AI assistance**: The human author (Richard Morley-Smith) selected the mathematical scope, layer architecture, concrete worked models (levels $11, 32, 37$ and congruent-number criteria), and reviewed the resulting roadmap and signatures. **Gemini** assisted in surveying the pinned Mathlib, Tau Ceti, and sibling `TauCetiRoadmap` supplier contracts, drafting `README.md` and `Suggested.lean`, verifying exact numerical invariants and normalizations, and checking format/lint compliance. **Claude** reviewed the draft against the roadmap rules: it recomputed the numerical Checks, replaced constants that were called explicit without being given by precise existence statements (§§3.3, 4.1, 4.2), corrected the level-$32$ ternary Check in §3.4, Tunnell's second form and its character in §5.3, and the Atkin–Lehner sign convention at ramified primes in §0.4.

## Subject-Area Review Note

Reviewers familiar with Siegel modular forms, definite quaternion algebras / Brandt matrices, Gross–Waldspurger central-value formulas, or Tunnell's congruent-number theorem would be especially helpful for checking the scope and normalizations in Layers 0–5 (in particular the Pizer-order local embedding counts in §0.2, the spinor shift $L^N(s - k + 2, g)$ in §2.2, the oriented period normalization in §§3.1–4.1, and the Birch–Stephens / Tunnell constants in §§5.2–5.3).

---

## Pre-Submission Human Review Checklist (Delete Before Opening PR)

Before copying these files into `TauCetiRoadmap/TauCetiRoadmap/YoshidaLiftsAndBochererConjecture/` and opening the PR against `main`:

- [ ] **1. Mathematical & scope sign-off**: Read `README.md` end-to-end and verify you stand behind the 6-layer structure, normalizations (spinor shift $s - k + 2$, half-integral $2 T$ Gram convention, Pizer mass convention with full unit counts $e_i = \#O_i^\times$, oriented Gross–Böcherer periods, Birch–Stephens conductors $32 n^2$ / $16 n^2$, Tunnell constants), and *"Not owned here"* boundary (non-lift Böcherer / GGP excluded).
- [ ] **2. Local CI & Lean build pass**: Copy the 3 roadmap files (`metadata.toml`, `README.md`, `Suggested.lean`) into `TauCetiRoadmap/TauCetiRoadmap/YoshidaLiftsAndBochererConjecture/` and run:
  - `python3 .github/scripts/check_roadmap_topics.py`
  - `python3 .github/scripts/check_roadmap_areas.py` (confirming only generated-list diff, then leave generated files untouched)
  - `lake exe cache get && lake build TauCetiRoadmap.YoshidaLiftsAndBochererConjecture.Suggested`
- [ ] **3. Decide on `CMRankZeroConverse` cross-edit**: Check whether you want to keep this PR strictly additive (new directory only) or also retire `gap:congruent-number-root-numbers` in `CMRankZeroConverse/README.md` by citing `YoshidaLiftsAndBochererConjecture` §5.2 in the same PR (as encouraged by `CONTRIBUTING.md`).
- [ ] **4. Verify attribution & provenance**: Confirm the AI attribution line accurately reflects the models/human review performed and that the Zenodo DOIs for `morley-smith-formal` (`10.5281/zenodo.24966373`) and `morley-smith-workshop` (`10.5281/zenodo.24966434`) are accurate and public.
- [ ] **6. Open points from the December review**: (a) `Suggested.lean` still defines local stand-ins (`quatSiegelTheta`, `spMat`, `IsInGamma0`, `siegelActInt`, `siegelFactorInt`, `BSDRankClause`, `IsEntireContinuation`) where Tau Ceti has `siegelAction`, `siegelFactor`, `LSeries.IsContinuationOn` and `WeierstrassCurve.BirchSwinnertonDyer`, and several of its theorems are multi-part conjunctions mirroring an existing Challenge file; (b) Layer 5 (congruent-number curves, Birch–Stephens, Tunnell) would be cleaner as its own roadmap, which is also the natural place to retire `gap:congruent-number-root-numbers`; (c) §2.2 is conditional on Deligne's bound for $k \ge 3$, which no supplier roadmap owns; (d) the value of $c_{\mathrm{loc}}$ at level $32$ is left to §3.4 and is not pinned by a Check; (e) the build has not been run at the roadmap repository's own pin.
- [ ] **5. Post-open label & Zulip ping**: Immediately after opening the PR, post `awaiting-review` on its own line as a PR comment (so `@TauCetiProject/roadmap-reviewers` sees it) and optionally announce the PR in the `#Tau-Ceti > Getting started: roadmaps` Zulip topic.
