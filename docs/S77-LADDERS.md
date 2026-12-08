# S77: the four ladders, a parallel push (7 December 2026)

The owner asked on 7 Dec for a review of where the corpus stands on Hodge, BSD, Navier–Stokes and Yang–Mills, and
for a parallel push on whatever can be filled out. The review is `REVIEW-2026-12-07.md`. This file is the account of
the push: five lanes, each in its own new folder or file, written by subagents and reviewed and committed by the main
session. Every result is in Lean with standard axioms unless marked otherwise. `[memory]` marks a classical statement
recalled, not re-read.

| Lane | Where | Target | State |
|---|---|---|---|
| A | `TauTrack/YangMills/` | two-dimensional `SU(2)` Yang–Mills as a toy model | done (§A) |
| B | `TauTrack/Braiding/WeilOwn.lean` | our own Weil operator, replacing the PaperLib copy | done (§B) |
| C | `TauTrack/BSDLadder/` | BSD items 1–3 of the review §1.1 | done (§C) |
| D | `TauTrack/HodgeSeed/` | Hodge (a): the seed hypothesis at `k = 2` | done (§D) |
| E | new files in `Braiding/`, `Zeros/`, `GenusTwo/` | small fills that discharge named inputs | done (§E) |

The Navier–Stokes fills (Galerkin existence, local existence for the dyadic model) went to the S73 session; both
are done there (§NS).

## A. Two-dimensional `SU(2)` Yang–Mills (`TauTrack/YangMills/`)

Four files, 604 lines.

**Normalisation.** By Migdal (1975) and Witten (1991) `[memory]`, the partition function on a closed surface of genus
`g` and area `A` is `Σ_R (dim R)^{2−2g} e^{−(e²A/2)C₂(R)}`. For `SU(2)` the spin-`j` representation has dimension
`n = 2j + 1` and `C₂ = (n² − 1)/4`. With `t = e²A/8`:

`Z_g(t) = Σ_{n≥1} n^{2−2g} e^{−t(n²−1)} = e^t F_g(t)`, where `F_g(t) = Σ_{n≥1} n^{2−2g} e^{−tn²}`.

### A.1 Partition function and weak coupling (`Partition.lean`)

- `summable_ymTerm`: the series converges for every `g` and `t > 0`. `summable_ymTerm_of_two_le`: for `g ≥ 2` it also
  converges at `t = 0`.
- `partitionFn_eq`: `Z_g = e^t F_g`.
- `tendsto_partitionFn_zeta`: **for `g ≥ 2`, `Z_g(t) → ζ(2g − 2)` as `t → 0⁺`**, by Tannery's theorem.
- `tendsto_partitionFn_bernoulli`: the limit is `(−1)^g 2^{2g−3} π^{2g−2} B_{2g−2}/(2g − 2)!`.
- `tendsto_partitionFn_two`, `tendsto_partitionFn_three`: the limits `π²/6` and `π⁴/90`.

Witten's theorem `[memory]` identifies this limit with the symplectic volume of the moduli space of flat `SU(2)`
connections, `Vol(M_g) = 2ζ(2g − 2)/(2π²)^{g−1}`. The identification is cited, not formalised.

### A.2 The Mellin transform in the area (`Mellin.lean`)

- `mellin_heatSum`: **`∫₀^∞ t^{s−1} F_g(t) dt = Γ(s)ζ(2s + 2g − 2)`** for `Re s > 0` and `Re s > (3 − 2g)/2`.

The brief asked for `Re s > (3 − 2g)/2` alone. For `g ≥ 2` that is not enough: `F_g(t) → ζ(2g − 2) ≠ 0` as `t → 0⁺`,
so the integrand is integrable at `0` only for `Re s > 0`. For `g = 0, 1` the second condition implies the first. The
proof is Mathlib's `hasSum_mellin`, the method of S73's `mellin_heatMoment` (`S73/LatticeEpstein.lean`).

### A.3 The torus: theta and its inversion (`Torus.lean`)

- `partitionFn_one_eq_jacobiTheta`: **`Z_1(t) = e^t(θ(it/π) − 1)/2`**, with Mathlib's `jacobiTheta`.
- `tsum_int_exp_sq_inversion`: **`Σ_{n∈ℤ} e^{−tn²} = √(π/t) Σ_{m∈ℤ} e^{−π²m²/t}`**, through S73's
  `jacobiTheta_I_inv` (Poisson summation).
- `partitionFn_one_instanton`: `Z_1(t) = e^t(√(π/t) Σ_m e^{−π²m²/t} − 1)/2`.
- `tendsto_sqrt_mul_partitionFn_one`: `√t·Z_1(t) → √π/2` as `t → 0⁺`.

The left side of the inversion is the sum over representations, which converges fast at strong coupling. The right
side is the sum over classical solutions with weights `e^{−π²m²/t}`, which converges fast at weak coupling. On the
torus, this strong/weak duality of two-dimensional Yang–Mills is Jacobi's inversion of `θ`. Witten's instanton
expansion in every genus (1992) `[memory]` is not formalised.

### A.4 Verlinde numbers (`Verlinde.lean`, stretch)

`V_g(k) = ((k + 2)/2)^{g−1} Σ_{j=1}^{k+1} sin(πj/(k + 2))^{2−2g}` counts the conformal blocks of `SU(2)_k` in genus
`g` (Verlinde 1988 `[memory]`).
- `verlinde_one`: `V_1(k) = k + 1`.
- `verlinde_level_one`: `V_g(1) = 2^g`.
- `verlinde_level_two`: `V_{m+1}(2) = 2^{2m+1} + 2^m`.
- `verlinde_level_four`: `V_{m+1}(4) = 2·12^m + 2·4^m + 3^m`.
- `verlinde_zero_level_two`, `verlinde_zero_level_four`: `V_0 = 1`.

As `k → ∞`, `V_g(k) ~ (k + 2)^{3g−3}·2ζ(2g − 2)/(2π²)^{g−1}`, Witten's volume again. So the same `ζ(2g − 2)` is the
weak-coupling limit of `Z_g` and the semiclassical limit of the quantum count. This is stated in the docstring only.
Not done: `V_0(k) = 1` for every `k`, which needs `Σ_j sin²(πj/(k + 2)) = (k + 2)/2`; and level 3, since `sin(π/5)` is
not in Mathlib's table.

### A.5 Where it joins the corpus

- `SU(2)₁` is the semion (STRUCTURES 1.85, 1.133), and `V_g(1) = 2^g` is the number of its genus-`g` blocks: the
  dimension of the Weil representation on `(ℤ/2)^g`.
- The torus partition function is the one-dimensional case of S73's heat trace `θ³` of `ℤ³` (1.110). Its inversion is
  Jacobi's theta inversion, which 1.101 reads as a Weil `S`.
- The Mellin transform is the same `Γ(s)ζ(…)` as S45's Epstein zeta and S73's shell moments, with `ℤ` in place of `ℤ³`
  and the weight `n^{2−2g}` in place of `r₃(n)`.

**Searched first** (7 Dec 2026): octo over all corpora for Yang–Mills partition functions and Verlinde numbers found
nothing. A grep of TauCeti found Atiyah–Bott and gauge-group geometry, but no partition function.

## D. The seed of the Weil family at `k = 2` (`TauTrack/HodgeSeed/SeedDischarge.lean`)

S52's `weil_algebraic_on_weilFamily` makes the Weil classes algebraic on every member of the Weil family from two
inputs: S48's `SemiregularTransport`, and a seed hypothesis
`hseed : weilRe k k ∈ Alg (seedP Z₀) ∧ weilIm k k ∈ Alg (seedP Z₀)`.

**What is true.** `Alg` is a parameter, so `hseed` cannot hold for every `Alg` (for `Alg = ∅` the transport holds
and `hseed` fails: S48's `semiregularTransport_empty`). What holds is a statement about the seed itself: there the
Weil classes are products of divisor classes. So `hseed` holds for every `Alg` that contains those products.

**In Lean** (466 lines, standard axioms):
- `IsDivisorForm d P E`: a real alternating form of Riemann type for the member `P` and rational on `K`-points,
  `K = ℚ(√−d)`. By Appell–Humbert `[memory]` these are the classes of `NS ⊗ ℚ`.
- `isDivisorForm_formRe`, `isDivisorForm_formIm`, `isDivisorForm_formMix`: at every seed, `Ω(Re, Re)`,
  `d⁻¹Ω(Im, Im)` and `(√d)⁻¹(Ω(Re, Im) + Ω(Im, Re))` are divisor classes. In `K`-coordinates the seed is `X × X`,
  and the three are `p₁*Θ`, `p₂*Θ` and `m*Θ − p₁*Θ − p₂*Θ` `[hand]`: S48's `A`, `B`, `π` up to factors.
- `weilForm_two`: `det_K = −½·Ω_ℂ ∧ Ω_ℂ` on `ℂ^{2⊕2}`, the Pfaffian identity, through TauCeti's `det_fin_four`.
- `weilRe_two_eq`, `weilIm_two_eq`: `Re det = −½(R ∧ R − M ∧ M)` and `Im det = −½(R ∧ M + M ∧ R)`, with
  `R = formRe − formIm` and `M = formMix`. This is S48 stage 6(a)'s `(B − dA + √−d·π)²/2`, now in the coordinates
  where the transport is stated.
- `weil_mem_divisorProducts`: **at every seed and every `d > 0`, both Weil classes lie in the real span of products
  of two divisor classes.**
- `divisorProducts_le_hodge`: such products are Hodge classes at every invertible member.
- `hseed_two`; `weil_algebraic_on_weilFamily_two` and `weil_algebraic_on_seedFamily_two`: S52's theorems at `k = 2`,
  with `hseed` replaced by `hAlg : divisorProducts d (seedP Z₀) ⊆ Alg (seedP Z₀)`.
- `weilFamily_two_hypotheses_hold`: a witness that the hypotheses hold together, with the Hodge classes as `Alg`.

`hAlg` does not mention the Weil classes. It holds for the real span of the classes of algebraic cycles: the class of
an intersection of divisors is the product of their classes (Fulton ch. 19 `[memory]`). The input with content left
is `SemiregularTransport`, Markman's theorem at `k = 2` `[memory]`.

**Why `Alg` is not the divisor products.** The brief suggested taking `Alg` to be the products of divisor classes.
For that `Alg` the transport is false: a general member of the family has `End⁰ = K` and Néron–Severi rank one, and
its Weil classes are not in the span of `θ²` (Weil 1977; van Geemen 1994 `[memory]`). Products of divisors stop at the
seed (HODGE-STATUS §7); the transport is what carries the Weil classes beyond them.

**Route.** The identity is proved directly in the coordinates of S48's `MarkmanShape.lean`. S52's
`spInvariants_four_eq_span` and `MaskBridge` were not needed, and S48's `WeilHodge.lean` is not imported, so its
`weilRe` never meets MarkmanShape's and nothing was renamed.

## B. Our own Weil operators (`TauTrack/Braiding/WeilOwn.lean`)

Until 7 Dec, `Braiding/Weil.lean` and `Condensation.lean` rested on `PaperLibWeilOperator.lean`, a verbatim copy of
PaperLib's `WeilOperator.lean`. The owner's rule is our own construction, so the copy is replaced and deleted.

- **Construction.** `chargeConj` is `LinearMap.funLeft` along negation; `weilT` is the diagonal `e(q(x))`;
  `weilFourier` is `mulVecLin` of the kernel matrix `e(−b(x, y))`; `weilS = |A|^{−1/2}·weilFourier`;
  `isotropicRes` sums over the fibres of `H^⊥ → H^⊥/H` (the copy chose a representative).
- **Relations, proved on matrices and carried to operators** (`Matrix.toLinAlgEquiv'`):
  - completing the square: `T𝓕T` has kernel `e(q(x − y))`;
  - the braid relation `T𝓕T𝓕T = G·𝓕` for every finite quadratic module, by reindexing `y ↦ x + z − y`;
  - `𝓕² = |A|·C` for nondegenerate modules, from TauCeti's `CharacterModule.sum_expCircle`;
  - `(ST)³ = e(σ/8)·C`, from the braid relation and TauCeti's `IsNondegenerate.gaussSum_eq`.
- **API.** `weilT`, `weilT_apply`, `weilFourier`, `weilFourier_apply_eq_sum`, `weilS`, `weilS_def`, `weilS_apply`,
  `chargeConj`, `chargeConj_apply`, `chargeConj_comp_chargeConj`, `weilS_comp_weilS`, `weilS_mul_weilT_pow_three`,
  `isotropicRes`, `isotropicRes_orthogonalQuotientMk_eq_sum`. Statements match the copy's; PaperLib is credited for
  the API shape only.
- **Agreement.** A temporary file importing both showed that `weilT`, `chargeConj`, `weilFourier`, `weilS` and
  `isotropicRes` agree with the copy's as linear maps, so every downstream statement keeps its meaning.
- **Swap.** `Weil.lean`, `Condensation.lean` and eleven other Braiding files now use `WeilOwn` (dot notation `A.weilT`
  became `weilT A`); `S75/HeckeWeilS.lean` needed one renamed lemma (`WeilOwn.weilS_apply`), made here and reported to
  the S75 session. All 44 dependent modules build (Braiding, S73's level-2 files, S75's explicit formulas).

## C. The BSD ladder (`TauTrack/BSDLadder/`)

Four files, 774 lines.

### C.1 The rank clauses (`RankClause.lean`)

- `analyticOrderAt_eq_finrank_27a3`: **the rank clause of BSD for 27a3, with no input**: for any continuation `F` of
  `L(E, s)` to an open set containing 1, `ord_{s=1} F = rank E(ℚ) = 0`. From `modularity_27a3`, `L(f, 1) = Ω/9 ≠ 0` and
  `minimalRealPeriod_pos`. `exists_isContinuationOn_univ_27a3`: the continuation to all of `ℂ`.
- `birchSwinnertonDyer_27a3_of_torsionBy`: BSD for 27a3 from `Ш[p] = 0` for primes `p ≥ 5` alone. The hypothesis
  `hfin` is gone: TauCeti's leading-coefficient clause supplies `[Finite E.sha]` itself.
- `bsdQuotient_27a3`, `birchSwinnertonDyer_27a3_iff`: **BSD for 27a3 is equivalent to "if `Ш` is finite, `#Ш = 1`"**,
  which is exactly what is left.
- 11a1: `traces_iff_modularity_11a1`, S48's `modularity` is equivalent to `a_p(E) = a_p(f)` for `p ≠ 11`
  (Eichler–Shimura); `analyticOrderAt_eq_finrank_11a1_of_traces`, the rank clause from the traces alone;
  `birchSwinnertonDyer_11a1_of_traces`, full BSD from the traces, Manin's lattice input and `Ш[p] = 0`.

### C.2 `Ш[2]` on Cremona's models, and across a 5-isogeny (`ShaTwoCremona.lean`, `Velu11.lean`)

- `sha_torsionBy_two_curve37a1`, `…389a1`, `…5077a1`: `Ш[2] = 0` on the Cremona models, along the change of variables
  (`ShaTransfer`).
- `torsionBy_sha_eq_bot_of_hom`, `…_dual`: **`Ш[n]` vanishes on the target of an isogeny of degree prime to `n` iff on
  its source**, from TauCeti's `Hom.shaMap_dual_shaMap` (the composite with the dual is multiplication by the degree).
  Listed before proving (7 Dec): TauCeti's `GaloisCohomology/Isogeny/Sha.lean`, a grep for `torsionBy.*sha` over the
  corpus, an octo query; none has it.
- `phi11`, `degree_phi11`: TauCeti's Vélu isogeny on 11a3 with kernel `⟨(0, 0)⟩`, whose coordinates are S52's
  `veluX11`, `veluY11` (`veluX_Φ11`, `veluY_Φ11`), so its target is 11a1 and **its degree is 5**.
- `torsionBy_sha_E11Q_eq_bot_iff`: `Ш(11a1)[n] = 0 ↔ Ш(11a3)[n] = 0` for `gcd(n, 5) = 1`; `sha_torsionBy_two_E11Q`:
  `Ш(11a1)[2] = 0`; `birchSwinnertonDyer_11a1_of_traces_odd`: the `Ш` input only at odd primes.
- Not done: that S52's `isogeny11` equals `phi11`.

### C.3 `η(z)²η(11z)²` as a TauCeti newform (`Newform11.lean`)

- `newform11TC : Newform 11 2`, on the template of S73's `newformF2`: trivial character, eigen because
  `S₂(Γ₀(11)) = ℂf`, new because `S₂(SL₂(ℤ)) = 0`, normalised.
- `L_newform11TC_eq_Lf`: TauCeti's `L` equals S48's `Lf` for `s ≠ 0`, through `Λ_eq_mellin`.
- `analyticRank_newform11TC_eq_zero`: analytic rank 0, from `Newform.analyticRank_eq_zero_iff` and `Lf_one_ne_zero`.
- `frickeSign_newform11TC`: Fricke sign `−1` from the parity theorem; `atkinLehner_calibration_11`: TauCeti's
  `a₁₁ = −ε₁₁` gives `1`, agreeing with `newform11_eleven`.

**Named inputs now.** 27a3: `Ш[p] = 0` for `p ≥ 5` (Rubin, with Cremona's `#Ш = 1` `[memory]`); the rank clause
needs none. 11a1: the traces (Eichler–Shimura), `IsRealPeriod omegaLattice11 Ω` (Manin constant 1), `Ш[p] = 0` at odd
primes. Removed: `hfin` (27a3); for 11a1, everything but the traces in the rank clause, and `Ш[2]`.

## E. Small fills

- **The Hurwitz recursion fed in** (`Braiding/RayUnconditional.lean`). `hurwitzRec_r3`: S73's `hurwitzRecAt_prime`
  as the input `RayEuler.HurwitzRec` at every odd prime. Then `ray_eq_r3` (`r₃(n₀m²) = r₃(n₀)·rayFactor n₀ m` for odd
  `m`, `n₀` free of odd squares), `LSeries_ray_r3`, `LSeries_ray_one_r3`, `ray_one_shell_series_r3`, `heckeRelW_r3`,
  `r3_ray_uncond` and `twLift_r3` hold with no hypothesis. `r3_eq_r3` bridges the two `r₃` (S73 over `ℕ`, Braiding
  over `ℤ`).
- **`L(1, χ₋₈) = π/(2√2)`** (`Zeros/ClassNumberEight.lean`): `LFunction_one_of_minpoly` for any `ℚ(θ)` with
  `θ² = −2`, through `LFunction_one_of_natAbs_discr_le_nine` and `discr_eq_neg_eight`; `LFunction_chi8'_one` for
  Mathlib's `χ₈'` with no field hypothesis (the field is `AdjoinRoot (X² + 2)`).
- **The semion and `E₇` as `SL₂(ℤ)`-representations** (`Braiding/SemionSL2.lean`). With `T` including `e(−c/24)`,
  `S² = 1` and `(ST)³ = 1` for both (`semion_modular`, `e7_modular`); with the bare twists, `(ST′)³ = e(c/8)·S²`
  (`e(1/8)` and `e(7/8)`). `rep`: a homomorphism `SL₂(ℤ) → GL₂(ℂ)` from TauCeti's presentation (`slLift`), and
  `semionVec_smul`, `e7Vec_smul`: **`χ(γτ) = ρ(γ)χ(τ)` for every `γ ∈ SL₂(ℤ)`**.
- **Odd theta constants vanish** (`GenusTwo/BolzaOddTheta.lean`): `θ₂_eq_zero_of_odd`, `θ[a; b](Ω) = 0` for every
  `Ω` when `a·b` is odd (the symmetry `n ↦ −n − a` flips the sign); the six odd characteristics; and
  `θ₂_Ω_eq_zero_iff`: **at Bolza's `Ω`, `θ[m](Ω) = 0` exactly when `m` is odd**, with S73's ten even ones non-zero.
- **`J_{2,1} = 0`** (`Braiding/JacobiTwoOne.lean`): `φ(·, 0) ∈ M₂ = 0` gives `d(0) = 0`, and
  `jacobi_one_eq_zero_of_low 2` finishes (`jacobiTwoOne_eq_zero`). `modularFormOfQSeries` is the non-cusp companion
  of `cuspFormOfQSeries`.

## NS. Existence for the fluid models (S73 session; S73-PLAN §16, STRUCTURES 1.142)

Sent to S73 on 7 Dec with the owner's words. Both fills landed on `main`.

- **Galerkin flow** (30d228a, `S73/GalerkinExistence.lean`). For a frequency set symmetric under `k ↦ −k`, the
  truncated field preserves the space of real, divergence-free Galerkin fields (`F_mem_V`). The flow exists for all
  `t ∈ ℝ` and every `ν` (`exists_galerkinSolution`) and is unique (`galerkinSolution_unique`); energy is
  non-increasing for `ν ≥ 0`. On a lattice ball the energy and helicity identities hold for the actual solution
  (`exists_galerkinSolution_ball`), and the inviscid Beltrami flow keeps helicity 1 (`exists_beltrami_flow`). Method:
  a smooth cutoff makes the field globally Lipschitz, then Mathlib's Picard–Lindelöf and a two-sided Grönwall bound.
- **The infinite dyadic model** (2b0ee75, `S73/DyadicExistence.lean`). In the weighted sup space `sup_j λ^j|a_j|`
  (the space of `DyadicBlowup`'s `Decays`): local existence (`exists_local`), uniqueness, the maximal time `Tmax`,
  and **finite-time blow-up** (`blowup`): `0 < Tmax ≤ T*`, and the norm is unbounded as `t → Tmax`;
  `blowup_unit`: `Tmax ≤ 4λ/(λ − 1)²` from `e₀`. This is the classical blow-up of the inviscid dyadic model
  (Katz–Pavlović; Cheskidov `[memory]`), now as a theorem about a solution that exists.
- **Not done.** The viscous dyadic model: the dissipation is unbounded on this space, so it needs a mild (Duhamel)
  formulation (S73-PLAN §16.3 (a), proposed).

