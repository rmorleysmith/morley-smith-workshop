# Deep run, part 2: corrections to the list of goals and the plan for the larger pieces

Written 14 December 2026, after part 1 (`docs/DEEP-RUN-2026-12-14.md`, workshop pull request 20). Each item says what the scan of the corpus and the libraries found, what the route is, and what it costs. Scans covered `tau-track/TauTrack`, `docs`, `scripts`, TauCeti at the pinned commit, Mathlib, `morley-smith-formal` at `origin/main`, and DeepMind formal-papers and AxiomMath by code search; there are no local clones of CFSG or Stacks.

## 1. The list of goals, item by item

| Item | State on 14 December | Next |
|---|---|---|
| Promote `L(Δ, 2), L(Δ, 4), L(Δ, 6) > 0` to the public repository | Not "zero effort": 110 modules, 58 421 lines, are missing there (§4) | §4, a promotion batch of its own |
| `Coeffs389`, modularity and rank clause of 389a1 | Done, no input (1.255). The bound is `q⁶⁵⁰`, not `q³²⁵` | promotion (§4.3) |
| Full BSD for 11a1 | `Ш[p] = 0` at all primes inert in `ℚ(√−7)` or `ℚ(√−2)` (1.256). The hypothesis "`p` inert" is used once in the Kolyvagin chain, and the libraries hold the ingredients to remove it | §2 |
| Tunnell's formula with its constant; classes `n ≡ 1, 2 (mod 8)` | `L(f₃₂, 1) = ϖ/4` (1.254). One number is missing, `⟨f₃₂, f₃₂⟩`; the corpus's Rankin–Selberg theorem gives it at `D = −4` | §3 |
| Levels 17, 19, 43; curve 37b1 | Done: 43a1, 37b1 (1.257, 1.258), 53a1, 61a1 (1.259), 17a1, 19a1 (1.260) | §5 |
| `J⁽⁴⁾ ≠ 0` "needs a script input" | Already a theorem (`schottky_four_ne_zero`, `Hub/SchottkyCount.lean`); several documents and two docstrings still said `[script]` | corrected in the documents; docstrings in §6 |
| Siegel modularity at level `N`; higher-genus witnesses; Kohnen–Zagier in several dimensions; H2 for 37a1 | not attempted in part 1 | §7 |

## 2. Full BSD for 11a1

Sheet: `docs/CS-UNRAMIFIED-AT-P.md` (statement, steps, and a table of the library declarations for each step).

**Update (14 Dec 2026, later).** Stage 1 is done (STRUCTURES 1.264, 2 085 lines): `Ш(11a1/ℚ)[p] = 0` for every prime `p ≠ 11`, and `birchSwinnertonDyer_curve11a2_of_sha_eleven`. The fields `ℚ(√−19)`, `ℚ(√−43)` are done as well (1.265). Stage 2 is done too (1.266, 758 lines): `birchSwinnertonDyer_curve11a2` with no hypotheses. `Ш = 0` as a group and the leading-coefficient clause with no finiteness hypothesis followed (1.267). §2 is complete.

- **Finding.** `kolyvagin_selmer_eq_span` uses "`p` inert in `K`" only for the local condition of the Kolyvagin classes at `w ∣ p`. It can be replaced by (U): `H¹(Gal(L_n/L), E(L_n)) = 0` for `L_n/L` unramified and `E` of good reduction. TauCeti has Lang's theorem for elliptic curves (`Hom.pointMap_surjective` on `1 − π`), Hensel surjectivity of reduction, the filtration of the kernel of reduction, and the vanishing of Tate cohomology of a cyclic group on a complete filtered module with trivial graded pieces. Nothing in any library searched has Mazur's control theorem or Kato's Euler system; the route needs neither.
- **Stage 1.** (U); the lemma `pointRes_classQ_eq_zero_of_unramified_good`; the chain without (h1). Result: `Ш(11a1/ℚ)[p] = 0` for every `p ≠ 11` from the one field `ℚ(√−7)` (and `ℚ(√−2)` at `p = 7`). Estimate 900–1500 lines. Risk: passing between `v.adicCompletion K`, the local-field classes with `SeparableClosure`, and finite unramified layers.
- **Stage 2, `p = 11`.** (U′): no 11-torsion in `H¹` at the place of split multiplicative reduction. TauCeti bounds the index `[E(L) : E⁰(L)] ≤ 5` for every unramified `L`, and identifies `E⁰/E₁` with `k_L^×`. Estimate 300–500 further lines. Result: `birchSwinnertonDyer_curve11a2` with no hypotheses.
- **In hand meanwhile.** Branch `deep/heegner-fields` adds `ℚ(√−19)` and `ℚ(√−43)` (density 15/16 of primes by the inert argument). It is independent of stage 1 and becomes a second proof at those primes if stage 1 lands.
- **Then.** The same (U) removes (h1) from the 37a1 statements (`kolyvagin_over_rat_of_sign_one`), which still need the Heegner system at level 37 (§7.4).

## 3. Level 32: the Petersson norm, Tunnell's constant, the other classes

**Update (14 Dec 2026, later).** The norm and the constant are theorems (STRUCTURES 1.262): `peterssonNorm_eta32`, `tunnell_central_value_mod8_eq_3`, `L_congruentCurve_one`, and `L_twistChiD_neg_eight_eta32` at `D = −8`. The Lean proof replaces the explicit Eisenstein decomposition below by one `T₅` eigen-identity.

- **Finding.** `petersson_trace_eq_central_L_product` (`GrossZagier/RankinSelbergOne.lean`) has no coprimality hypothesis between `N` and `D`; coprimality enters only in the evaluation of the trace. At `N = 32`, `D = −4`: `f₃₂ ⊗ χ₋₄ = f₃₂`, the trace from `Γ₀(128)` has four cosets and equals `32·Θ_K(z)·Θ_K(8z)`, and in `M₂(Γ₀(32))`

  `32·Θ_K(z)·Θ_K(8z) = 4f₃₂ − E₂/24 + E₁₆/24 − E₃₂/12 + 2e₄ + 4·V₂e₄`

  (Sturm bound 9; checked on 40 coefficients, `docs/scans/decomp.py`). Hence `4⟨f₃₂, f₃₂⟩ = (8/π²)·(ϖ/4)²`, that is `⟨f₃₂, f₃₂⟩ = ϖ²/(8π²)` (also `= L(ψ², 2)/π²`, checked to 22 digits, and `= covolume/4π²` for the lattice `ℤϖ + ℤϖ(1+i)/2` of 32a1).
- **Work.** Four-coset trace; the local sum at 4; one new orthogonality `⟨f₃₂, V₂e₄⟩ = 0` (by `T₅`: 6 against −2); the Sturm identity; assembly. Estimate 900–1100 lines, no new analysis. Branch `deep/norm32`.
- **Result.** `L(E_n, 1) = c_n²·ϖ/(4√n)` for squarefree `n ≡ 3 (mod 8)`, from `tunnell_waldspurger_mod8_eq_3`.
- **The classes `n ≡ 1, 2 (mod 8)`.** The same direct trace works whenever `2 ∣ D` (`χ_D(2) = 0`, so `E₁^{(32, D)} = 32·Θ_K(32z)`): at `D = −8` it gives `L(f₃₂ ⊗ χ₋₈, 1) = ϖ/(2√2)` (numerically confirmed). For `D = −4n`, `−8n` the trace is a product of two binary theta series at levels dividing 32, which is the input Gross's method lacked when 2 ramifies.
  - **Update (14 Dec 2026, later).** Done up to one trace identity per class (STRUCTURES 1.261, `docs/TUNNELL-CLASSES-1-2.md`): the orders are `S = ℤ[i] + 4𝒪_H` for `n ≡ 1 (mod 8)` and `U = ℤ[i+j] + 4𝒪_H` for `n = 2m`; Tunnell's counts are differences of embedding numbers by type at 2; the central-value formulas are Lean theorems from the named inputs `TraceHeightS`, `TraceHeightU`. Remaining, in this order: the coefficients `m ≤ 8` of the weighted theta combination as a genus sum; the odd part of the trace by `localTraceSum`; the 2-part as for `D = −4`. 
  - **Update (after the second report).** The witnesses at `n = 1`, `m = 1` and the 2-part of the trace in general are theorems; the named inputs are now `TraceOddS`, `TraceOddU` (odd part of the trace of an explicit product of two binary theta series), and the formulas carry the constant `ϖ`. Two pieces remain: the odd-part trace with the level and the modulus sharing the prime 2, and the coefficient side. A shorter variant to try first: since `S₂(Γ₀(32))` is spanned by `f₃₂` and `T₅ = 6` on the Eisenstein part, only the coefficients of `q` and `q⁵` of the trace are needed (`c = (6a₁ − a₅)/8`), given a basis of `M₂(Γ₀(32))` or its dimension.

## 4. Promotion

### 4.1 The Kohnen–Zagier positivity strand

- **What it is.** `ShimuraKohnen/KohnenZagierPosAllD.lean`: `L_delta_two_pos`, `L_delta_four_pos`, `L_delta_six_pos` (`0 < Re L(Δ, s)`, imaginary part zero), and `kohnenZagierDeltaAllD` for every fundamental `D > 0`, with the analogues for `ΔE₄` (weight 16) and `ΔE₄²` (weight 20). Not proved there: `L(Δ, s)` at odd `s`; `D < 0`.
- **Closure.** 362 `TauTrack` modules, 130 700 lines; 252 are public already; 110 are missing (62 `ShimuraKohnen`, 44 `Braiding`, `S73.{JointHecke, LevelTwoNewform, RotationAverage}`, `S75.TwistFricke`), 58 421 lines. With unused imports pruned: 102–106. With about twenty files split: 72–82.
- **Mechanics, per file.** `module` header and `public import`; `@[expose] public section`; namespaces `TauTrack.Sxx` → folder names by the public `docs/naming-map.tsv` (24 of the 110 touch batch namespaces); `renames.tsv` (`bell → bellSeries` in three files); docstrings that cite unpublished documents (2 files) or carry lane/round wording (23 files). No script does the module conversion; the public port was one commit.
- **Repository.** Root file by `scripts/make_root.py`; regenerate INVENTORY, AXIOMS, RESULTS, OVERVIEW; add `docs/results/{ShimuraKohnen, Braiding}.md`. Pins are identical in the two repositories. CI builds every module with no memory limit set; `ShimuraKohnen.CentralNonvanishing` has 16 `decide +kernel` blocks and should be measured first.
- **Plan.** (1) a conversion script (header, section, namespace map) tested on the two already-promoted pairs; (2) prune the 19 removable import lines in the workshop first, so both repositories benefit; (3) convert the 102–106 modules on a branch of `morley-smith-formal`, build with `scripts/build_tau_track.sh`, print axioms; (4) documents; (5) pull request. The build is the long part.

### 4.2 Stale statements in the public repository

`Schottky/CuspForm.lean:21`, `Schottky/NoCuspForms.lean:23`, `docs/RESULTS.md:959`, `docs/results/Schottky.md:39`, `docs/ROADMAP.md:118` grade `J⁽⁴⁾ ≠ 0` as a script result although `Hub/SchottkyCount.lean` in the same repository proves it. `docs/INPUTS.md`, `docs/OVERVIEW.md`, `docs/results/BirchSwinnertonDyer.md` list `Modularity37`, `Modularity389` and three inputs for 11a1; that is true of the public Lean and stale against the workshop. The first group is a small pull request now; the second is corrected by promoting the files (4.3).

### 4.3 Further batches, in order of independence

1. `KroneckerCert` + `Coeffs389/` + the 389a1 statements (needs the 389 strand's files that are not yet public).
2. `CentralValue32/`.
3. `PrimeLevelDuality/` (its base, `KleinDuality`, is public since pull request 17).
4. 43a1 and 37b1.
5. `Index11/` and the Kolyvagin chain, after §2 settles their final form.

Each is a pull request against `morley-smith-formal`; none is pushed without the owner's word.

## 5. More prime levels

- Done: 37 (both curves), 43, 53, 61 (sign `−1`: newform from the dual family, modularity, `L(E, 1) = 0` to odd order, orbital vanishing), 17, 19 (sign `+1`: modularity and `L(E, 1) > 0`). The general files `PrimeLevelNewform`, `ThetaParam`, `HondaParamGeneral`, `PrimeLevelCurve` (sign `−1`) and `NewformHalfDiff`, `GenusOneTheta`, `GenusOneHonda`, `GenusOnePositive` (genus one) reduce a further level to data.
- Two versions of `frobeniusTrace_eq_of_param_gen` were written independently with the same statement; the one by change of variables is in the tree, the direct one is on branch `deep/lv17-19`.
- Open after that: rank 1 and order of vanishing exactly 1 at 43, 53, 61 (a point of infinite order and a descent, or `L′(f, 1) ≠ 0` as for 37a1); rank 0 for 37b1 (3-isogeny descent), 17a1 and 19a1 (descent through the rational 4- and 3-torsion), which gives their rank clauses; further levels of sign `−1` with a one-dimensional anti-invariant space (79, 83 and 89 are the next prime conductors with a curve of rank 1 in Cremona's tables, as recalled; to be checked there and against the family).

## 6. Docstrings to correct in Lean

**Done (14 Dec 2026).** Each file below has a dated update paragraph in its module docstring naming the theorems that replaced its inputs; the 126 modules that depend on them rebuilt cleanly (13 minutes, largest process 14.5 GB). The list as planned:

Held until the build agents finish, because each edit rebuilds the file and what imports it: `S47/SchottkyCusp.lean:23`, `S46/Schottky.lean:21` (`[script]` → `schottky_four_ne_zero`); `BSDLadder/{Rank389Clause, Newform389Rank, Traces389Honda, X0ThreeEightyNineShells}.lean`, `S52/Analytic389.lean` (named inputs that are now theorems); `BSDLadder/Level11BSDConsolidation.lean`, `GrossZagier/SiegelMetaplecticBSD.lean` ("nine primes" → all inert primes); `CauchyDirichlet/Brandt.lean` (tables proved at 11, 32, 37).

## 7. The pieces not yet attempted

From the third scan. Line counts are estimates made by reading the code, not by writing it.

### 7.1 Siegel modularity at level `N`

**Update (14 Dec 2026).** Steps 1–5 are done (STRUCTURES 1.270, `docs/SIEGEL-LEVEL.md`): `Γ₀⁽ⁿ⁾(N)`, its generators, the law `Θ_L(γZ) = χ_L(det D)·det(CZ + D)^k·Θ_L(Z)` in every degree, `SiegelLevelForm`, and the lifts at 11 and 37 as elements. The estimate below was 2 200–2 800 lines; it took 2 484. Next: Φ at every cusp and cuspidality of the lifts. *Done the same day for prime level (1.272): the lifts at 11 and 37b are non-zero cusp forms; level 32 at the cusps with `gcd(c, 32) ∉ {1, 32}` is open (task T004).*

- **Exists.** Scalar forms for `Sp(2n, ℤ)` only (`Siegel/Form.lean`); `Sp(2n, ℤ) = ⟨gJ, gT S, gU U⟩` (`standardSubgroup_eq_top`); the three generator laws for the vector-valued theta series on `ℂ[(L^∨/L)ⁿ]` (`siegelThetaVec_gT`, `_gU`, `_gJ`, `Braiding/SiegelMetaplecticTower.lean`); the block factorisation and Φ on components; the Fricke law for quaternary lattices; in genus 1, the Weil representation of `Mp₂(ℤ)` and TauCeti's Hecke–Schoeneberg theorem for `Γ₀(N)` (`thetaFormGamma0`). The lifts `yoshidaCusp11`, `yoshidaCusp37b`, `yoshidaDiag37a` are plain functions.
- **Missing.** Any subgroup `Γ₀⁽ⁿ⁾(N)`; a form structure with level; the generator laws combined into one statement for every `γ`; the statement that `e₀` is an eigenvector of the level-`N` subgroup.
- **Route.** (1) Heisenberg operators on `ℂ[Aⁿ]` with scalar commutant, and covariance of the three generator operators; (2) by closure induction every `γ` has an operator `R(γ)` covariant for `γ mod N`; (3) for `C ≡ 0 (mod N)` the explicit `weilTSiegel(ABᵀ) ∘ weilUSiegel(A)` has the same covariance and fixes `e₀`, so `Θ_L(γZ) = c(γ)·j(γ, Z)^k·Θ_L(Z)` with `c` a character; (4) `c = χ_L(det D)` by restriction to a block-diagonal point and the genus-1 theorem, which needs generators of `Γ₀⁽ⁿ⁾(N)`; (5) the form structure. About 2 200–2 800 lines. Risk: step 4, and the phases in `ℚ/ℤ`. Schur's lemma in step (2)–(3) replaces the genus-`n` Gauss sums.
- **Stage.** Steps 1–3 give modularity up to an unidentified character, which is already a statement about `Γ₀⁽²⁾(N)`; that is the first target.

### 7.2 Witnesses in `ker Φ`

**Update (14 Dec 2026, later).** Done (STRUCTURES 1.263): `J⁽ⁿ⁾ ≠ 0` for every `n ≥ 4`; `J⁽²⁾ = 0` with no hypothesis, by a power-sum identity valid in every degree (`four_pow_mul_schottkyForm`), with no enumeration of codewords. `J⁽³⁾ = 0` still needs `NoCuspForms (Deg 2) 8`; its exact polynomial expression in second-order theta constants is now a theorem, which is the starting point for the route by Riemann's relation below.

**Update (after that).** `J⁽³⁾ = 0` is a theorem with no hypothesis (STRUCTURES 1.268, `docs/SCHOTTKY-GENUS-THREE.md`), by the addition formula, Riemann's three-term relation in degree 3 and a polynomial identity; `J⁽⁴⁾` is a non-zero cusp form unconditionally. What stays open in this section is genus `≥ 5`.

- **Exists.** `ΦJ⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾`, `J⁽¹⁾ = 0`, `J⁽⁴⁾ ≠ 0`, `χ₁₀` cuspidal. `J⁽²⁾ = 0` and `J⁽³⁾ = 0` are conditional on `S₈(Γ₂) = S₈(Γ₃) = 0` (Igusa), so "`J⁽⁴⁾` is a cusp form" is conditional.
- **Small fills.** `J⁽ⁿ⁾ ≠ 0` for every `n ≥ 4` from `phi_schottky` (about 30 lines).
- **`J⁽²⁾ = 0` without Igusa.** The genus-2 theta series of a Construction A lattice is the joint weight enumerator of its code (`Hub/CodeTheta.lean`, `tsum_code_factor`); the joint enumerators of `e₈ ⊕ e₈` and `d₁₆⁺` agree (checked by script). A kernel check over the pairs of codewords, 500–900 lines.
- **`J⁽³⁾ = 0`.** The genus-3 joint enumerators differ in 471 monomials, so the equality is not a polynomial identity of enumerators; it needs a relation among thetanulls or a bound on the coefficients that decide a form. Options: Siegel's reduction to `r(L, T)` with small trace (1 800–3 000 lines); the degree-16 relation from Riemann's quartic identity, checked by a Kronecker evaluation (2 500–3 500); Kneser's 1967 argument (to be read first). This is the step that would make "`J⁽⁴⁾` is a non-zero cusp form" unconditional.
- **Genus `≥ 5`.** Nothing exists; theta series with pluriharmonic coefficients are the candidate.

### 7.3 Kohnen–Zagier beyond dimension one

**Update (14 Dec 2026, later).** Steps (1) and (2) are done (STRUCTURES 1.271, `docs/KOHNEN-ZAGIER-DIMENSION-TWO.md`): the averaged formula in every dimension (both signs of `D`), and weight 24 individually for both eigenforms at `D = 1, 5`. The "real gap" (orthogonality) was closed by the frequency-4 coefficient of the adjoint lift instead of `T(p²)` on the plus space. Next: Kohnen's relation at every `D`. *Done (1.274): `T(4)` on the plus space and `T₂ ∘ Φ_D = Φ_D ∘ T(4)`; weight 24 holds for every fundamental `D > 0`.*

**Update (14 Dec 2026, later).** The odd values are done: `L(Δ, n) > 0` for every integer `1 ≤ n ≤ 11` (`ShimuraKohnen/DeltaCriticalValuesPos.lean`, STRUCTURES 1.263).

- **Exists.** The formula in all six one-dimensional level-one spaces, every fundamental `D` of the right sign; Hecke equivariance at `D = −4` for all `n`, and for general `D` on eigenforms; `T(p²)` on the plus space, commuting, with a common eigenform; the adjoint of the lift; `dim J^cusp_{k,1} = dim S_{2k−2}`. Dimension one enters only in the last step.
- **Missing.** Multiplicity one in the plus space; `T(p²)` Hermitian for the Petersson product there (the real gap).
- **Route.** (1) the averaged formula `c_{P_D}(|D|) ∝ Σ_f L(f ⊗ χ_D, λ)/⟨f, f⟩` in every dimension (500–800 lines, low risk); (2) Kohnen's isomorphism at weight 30, the first two-dimensional case, by a 2×2 determinant (600–1 000); (3) orthogonality of the eigenbasis (1 500–2 500 per weight through the ray identity for the adjoint).
- **Small fill.** `L(Δ, n) > 0` at odd `n` from `peterssonInner_discriminant` and `L_delta_two_pos` (under 100 lines); with it the positivity statement covers the whole critical strip.

### 7.4 The Heegner system at level 37

**Update (14 Dec 2026).** Superseded in route by §9.5 item 1: a level-free bridge through `MainTheoremCM` and Kronecker's congruence, with 17, 19 and 37 as instances, instead of a level-by-level copy of the level-11 file. The inventory below stays as the account of what is specific to 11.

- **Exists.** `kolyvagin_37a1_of_heegnerPoints` and `rank_and_sha_37a1_three_of_heegnerPoints`, whose only hypothesis is the Heegner system; `X37`, `Y37`, `tauQ37`, `relZ37`, `traces37`, `newform37`.
- **Level 11 file, by section.** Generic in the level: the conductor bound and sublattices, the trace relation, the Frobenius congruence, conjugation and the assembly (about 4 500 of 6 166 lines, plus 1 800 of the Kronecker file). Specific to 11: the bridge `j = J₁(X, Y)` and the 12-point fibre.
- **Differences at 37.** `j` is not a function on `37a1 = X₀(37)/w`; it is replaced by `j + j∘w` and `j·(j∘w)` as polynomials in `x, y`, with a 38-point fibre. The identities have weight about 100 and Sturm bound about `q³¹⁷`, which is the size the Kronecker certificate was built for. The map `ℍ → E(ℂ)` must be defined as an integral.
- **Route.** Factor the generic core out beside the untouched level-11 file; instantiate first at level 17 or 19 (genus 1, the level-11 architecture carries over); then 37. About 5 000–6 000 lines at 37 after the core.

## 9. The road to weak and strong BSD: what is general already, and what separates us from the general statements

(Update 15 Dec 2026: continued in `docs/SCALING-UP.md`, after strong BSD at the genus-one prime levels.) Recorded 14 Dec 2026 from an inventory made in a side session and checked against the branch (names grepped at `6b6c461`; the absence statements are from `grep -rn` over `tau-track/TauTrack` and the TauCeti tree at the pin on that date).

### 9.1 The target statements

`google-deepmind/formal-conjectures`, `FormalConjectures/Millennium/BSD.lean` (read 14 Dec 2026), for an elliptic curve `E` over a number field:

- `WeakBSD E := ∃ L, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = finrank ℤ E.Point`;
- `StrongBSD E` adds `Finite E.tateShafarevich` and `meromorphicTrailingCoeffAt L 1 = bsdQuotient E`.

Their vocabulary (`tateShafarevich`, `bsdQuotient`, the continuation predicate) is their own. Ours is TauCeti's `BirchSwinnertonDyer`, `sha`, `bsdQuotient`. A bridge between the two is owed, first for 11a1, where every clause is a theorem here (1.264, 1.266, 1.267). In the corpus's own terms, the conjecture "every `E/ℚ` has a `SiegelMetaplecticBSDDatum` with `MatchesTateBSD`" implies the strong statement by `matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha` (`GrossZagier/SiegelMetaplecticBSD.lean`); the `ker Φ` filtration is the proposed mechanism in rank at least 2, with 389a1 as the rank-2 data point.

### 9.2 General already

- **Kolyvagin's theorem, for every curve.** `Kolyvagin/Main.lean`: `kolyvagin_rank_and_sha_over_K_of_local`, `kolyvagin_over_rat_of_sign_neg_one_of_local`, `kolyvagin_over_rat_of_sign_one_of_local`, for any `W/ℚ`, any imaginary quadratic `K`, any odd `p`, from: a system `RingClassHeegnerPoints`, surjectivity of `ρ̄_p` (`RhoBarSurjective`), the local condition `DescentClassesVanishAt` above `p`, and `y_K ∉ pE(K)`. The output is the rank and `Ш[p] = 0` over `K` and over `ℚ` for both signs.
- **The local condition above `p`.** Generic at good reduction and at split multiplicative reduction for `p > max(4, v(Δ))` (`Unramified/`); `Unramified/H1Torsion.lean` turns `Ш[p] = 0` for all `p` into `Ш = 0`.
- **Large image.** Any semistable `E/ℚ`, odd `p`, also over quadratic fields (`LargeImage/`, 13 files).
- **Complex multiplication.** The first main theorem for `j`, for any `K` and any conductor (`Heegner/MainTheoremCM.lean`); `Φ_p ∈ ℤ[X, Y]` with Kronecker's congruence for any `p` (`Heegner/ModularPolynomialKronecker.lean`); integrality of the class polynomial and `End = ` the multiplier order (`Heegner/AlgebraicEndomorphism.lean`); Heegner forms, their roots and the Fricke involution at any level (`Heegner/CMPoints.lean`).
- **The analytic side, uniform in the level.** `GrossZagier/RankinSelbergOne.lean`, for every `N`, `D`, `f`: `rsLambda hD_fund f φ s` is entire in `s` (`differentiable_rsLambda`), is the integral of `Θ_K·f̄·y·Λ_φ(·, s)` for all `s` (`rsLambda_eq_integral`), has the Dirichlet-series form for `Re s > 7/2` (`rsLambda_eq_dirichlet`), and at `s = 1` gives `petersson_trace_eq_central_L_product`. Under it, `S69/TwistFE.lean` has the non-holomorphic Eisenstein series of weight one with an arbitrary periodic weight on `(ℤ/N)²` (`completedTwist`), entire with its functional equation.
- **The trace side.** `GrossTraceAllD` (every `N`, `D` coprime), `GrossTraceLocal`, and `TunnellClassesOddTrace` (level and `D` sharing 2, 1.269); `GrossGenusTheory` does not depend on the level.
- **Twisted central values** by modular symbols at any level (`Heegner/BirchManin.lean`); Manin symbols at prime level (`Heegner/ManinPaths.lean`).
- **Heights.** Explicit bounds between naive and canonical height for any integral model over `ℚ` (`Index11/HeightBound.lean`), on TauCeti's canonical height and regulator.
- **Modularity criterion.** `HondaParam.frobeniusTrace_eq_of_param_gen`, with instances at 11, 17, 19, 32, 37a, 37b, 43, 53, 61, 389.

### 9.3 Tied to one level

- **The bridge `X₀(N) → E`.** At 11: `j` as a function on the curve with a 12-point fibre (`Heegner/Level11JMap.lean`, `Level11HeegnerSystem.lean` §3.3–§3.4). At 37: the point `τ_Q ↦ (0, 0)` only. The other sections of the 6 166-line level-11 system (sublattices, the Hecke–Picard bijection, the Frobenius congruence, the assembly) are level-free in argument and stated at 11.
- **Gross's count** (Proposition 6.4): three instances (11, 37, 32 inert); the orders `S`, `U` in progress.
- **The index of the Heegner point:** 11a1 only, by integral points on twists.

### 9.4 A correction to earlier sheets

`docs/CS-GROSS-ZAGIER-G1.md` and `docs/S79-HEEGNER-PLAN.md` say the weight-one non-holomorphic Eisenstein series is missing. It is in `S69/TwistFE.lean`, and `rsLambda` carries it through Rankin–Selberg for all `s`. The analytic half of the Gross–Zagier derivative formula is therefore one differentiation under the integral away from existing theorems, uniformly in `N` and `D`. Absent (grep of 14 Dec 2026; TauCeti's `holomorphicProjection` is the `(1, 0)`-projection of linear algebra, a different object): holomorphic projection for modular forms, and the height side (local heights of Heegner points at the infinite place through `Q_{s−1}`, at finite primes through quaternionic counts). TauCeti has `legendreQ`, canonical heights and the regulator; the bimodule counts of `GrossHeight*` are of the kind the finite places need; the Jacobi-form strand (`ShimuraKohnen/`) is a second route to heights through Gross–Kohnen–Zagier.

### 9.5 Goals, by leverage

1. *(Update, 14 Dec 2026: the level-free core is done, STRUCTURES 1.273 — Heegner points, reciprocity and the Hecke/Galois orbit for every prime `N` and every `K`, with the parametrisation as `ModularBridge N W`; the system itself, steps (S2)–(S5) over `K[f]`, is in progress; instance data at 17, 19 is task T005.)* **A level-free bridge.** The coordinates of the modular parametrisation are modular functions with rational `q`-expansion, so lie in `ℚ(j(τ), j(Nτ))`; at a Heegner point both are singular moduli of one order, so `MainTheoremCM` gives the field of definition and the Galois action, and Kronecker's congruence the Frobenius relation. Then `RingClassHeegnerPoints` for every modular `E` and every `K` with the Heegner hypothesis, by restating the level-free sections of the level-11 system in general. This replaces §7.4's "17 or 19, then 37" by one construction with 17, 19, 37 as instances.
2. **Gross's count once, in general form** (in progress for `S`, `U`; the generic core factored out).
3. **The derivative formula.** (a) differentiate `rsLambda` at 1, any `N` and `D`; (b) holomorphic projection, or pairing against the Hecke eigenbasis in its place (`GrossProjections`); (c) heights. First instance 37a1 over `ℚ(√−7)`, which with Kolyvagin and `BSDLadder/BSD37LeadingCoeff.lean` gives the leading coefficient in rank one.
4. **The vocabulary bridge** to `StrongBSD` of formal-conjectures for 11a1.
5. **Beyond present reach, stated openly:** modularity for every `E/ℚ`; the `p`-part at small and non-surjective `p` in general; rank at least 2 (next test: `Ш` and the leading coefficient for 389a1).

With 1 and 3 in place, "analytic rank at most 1 implies the rank and finiteness of `Ш`" holds here for every modular curve; the Kolyvagin half of that statement is already a theorem for every curve.

## 8. Order

1. The odd-part trace for the classes `n ≡ 1, 2 (mod 8)` is done (STRUCTURES 1.269); in progress: the coefficient count `GenusCountS/U`. Earlier wording: the odd-part trace and coefficient count of the classes `n ≡ 1, 2`. Done: §2 (BSD for 11a1, `Ш = 0`), §7.2 (`J⁽³⁾ = 0`), §3 (norm and constant), §5 (levels 17, 19, 43, 53, 61 and 37b1).
2. Small fills, done: §7.2 (`J⁽ⁿ⁾ ≠ 0`, `J⁽²⁾ = 0`), §7.3 (odd values of `L(Δ, s)`).
3. Next large pieces, by value against cost: §7.1 (done, 1.270, 1.272; level 32 at the remaining cusps is task T004) and §7.3 (1)–(2) (done, 1.271, 1.274: weight 24 at every fundamental `D > 0`; generalisation is task T006), branches `deep/siegel-level`, `deep/kz`; then §9.5: the level-free Heegner bridge (item 1), the derivative of `rsLambda` at 1 and the vocabulary bridge for 11a1 (items 3(a), 4).
4. Promotion: §4.2 now; §4.3 batch by batch; §4.1 with its conversion script.
5. §6: done.
