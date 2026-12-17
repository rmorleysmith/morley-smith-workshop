# The rank ladder in Lean, round two: the parity bit as geometry, and rung 3 at −139

Written 17 Dec 2026. This document records `tau-track/TauTrack/RankLadder/Geometric/` and
`tau-track/TauTrack/RankLadder/Rung3/`, the second round on the rule of STRUCTURES 1.323. Round one is
`docs/RANK-LADDER-LEAN.md` (STRUCTURES 1.337).

## 1. Results

1. **The parity bit is where the CM points live.**
   - Let `e(D) = (eᵢ(D))ᵢ` count the embeddings of `O_D` into the maximal orders of the definite quaternion
     algebra ramified at `N`.
   - At the nine levels `N = 11, 17, 19, 37, 67, 73, 89, 109, 113` the kernel proves `e(D) = 0 ⟺ N` splits in
     `ℚ(√D)`, for every fundamental discriminant `−150 ≤ D < 0` (`L{N}.emb_eq_zero_iff`).
   - In general, Eichler's count alone gives `e = 0 ⟺ χ_D(N) = 1` (`eq_zero_iff_of_eichlerCount`), so task
     T022 plugs in at one hypothesis.
   - The rule, stated over `Amplitude`:
     - `ord = 0` when `e(D) ∉ ψ^⊥`;
     - `ord ≥ 2` when `0 ≠ e(D) ∈ ψ^⊥` (and `= 2` with the `L″` certificate);
     - `ord` is odd when `e(D) = 0`: `1` if the Heegner point has infinite order, `3` if it is torsion (with the
       `L‴` certificate).
2. **Level 37 is unconditional.** For every fundamental `−150 ≤ D < 0` prime to 37 the three cases hold with no
   input, because Gross's formula at 37 is proved in the corpus.
3. **Rung 3 at −139.**
   - `rank (37b1 ⊗ χ₋₁₃₉)(ℚ) = 3`, by a 2-descent over the cubic field of discriminant 148 on the 3-isogenous
     curve `37b3 ⊗ χ₋₁₃₉`, carried across an explicit isogeny over `ℚ`.
   - `rank 37b1(ℚ(√−139)) = 3`.
   - Weak BSD for `37b1 ⊗ χ₋₁₃₉` from two named classical theorems: the Gross–Zagier formula for
     `bridge37b`, and Kolyvagin's theorem.
   - The finite order of the Heegner trace is no longer a separate input: it follows from Kolyvagin's theorem
     and `rank 37b1(K) = 3`.
   - The direct exact evaluation of the trace through HeegnerDenom stops (§4.4).
4. **Rung 1 across the corpus.** Exactly two rank-one twists have both an `L′ ≠ 0` certificate and their rank:
   `M17 = 17a1 ⊗ χ₋₈` and `M19 = 19a1 ⊗ χ₋₈`. Both are instances of `weakBSD_of_rankOneTwist`.

## 2. The parity bit as geometry (`RankLadder/Geometric/`)

### `Basic.lean`

- `psiPerp`, `mem_psiPerp`: the hyperplane `ψ^⊥ = {v : Σᵢ ψᵢ vᵢ = 0}`.
- `wpair_grossPoint_eq_zero_iff`: `⟨ψ, c_D⟩ = 0 ⟺ e(D) ∈ ψ^⊥`, for Gross's point `c_D = (eᵢ/2wᵢ)ᵢ`.
- `EichlerCount w e χ h u`: Eichler's identity `Σᵢ eᵢ/2wᵢ = (1 − χ)·h/u`. This is statement (E1) of T022.
- `eq_zero_iff_of_eichlerCount`: **`e = 0 ⟺ χ = 1`** from Eichler's count, for `h, u > 0`.
- `GrossLevel`: the data of one prime level:
  - the newform `f`, the eigenvector `ψ`, the weights `w`, the embedding vectors `e(·)` and `q = ⟨ψ, ψ⟩`;
  - Gross's formula for inert `D`, under the field `input D`.
- `GrossLevel` lemmas:
  - `EichlerVanishing` and `eichlerVanishing_of_eichlerCount`;
  - `parityBit_eq_ite`: **`π_D = [e(D) = 0]`**;
  - `analyticOrderAt_eq_zero_of_not_mem_psiPerp`;
  - `two_le_analyticOrderAt_of_mem_psiPerp` and `analyticOrderAt_eq_two_of_mem_psiPerp`;
  - `odd_analyticOrderNatAt_of_emb_eq_zero`, `analyticOrderAt_eq_one_of_emb_eq_zero`,
    `three_le_analyticOrderAt_of_emb_eq_zero` and `analyticOrderAt_eq_three_of_emb_eq_zero`;
  - `geomOrder` and `analyticOrderAt_twist_eq_geomOrder`: **the rule over `Amplitude`**, `ord = 0` off `ψ^⊥`,
    `2` on `ψ^⊥ ∖ 0`, and `1 + 2·[y_D torsion]` at `e(D) = 0`.
- `LadderCertificate.parity_eq_ite`: the parity bit of any ladder certificate is `[e(D) = 0]`.

### `Ternary.lean`

- `boxCheck`, `ncard_ternSet_eq_of_boxCheck`: a ternary representation count is one box count after one kernel
  check.
- `fundList` and `mem_fundList`: the 47 fundamental discriminants in `[−150, −1]`, with completeness of the
  list.
- `fundamentalDiscriminantChar_natCast_eq_jacobiSym`: `χ_D(p) = (D/p)` for odd `p`.

### `Level{11,17,19,37,67,73,89,109,113}.lean`

For each level:

- `level`: the `GrossLevel`.
- `emb_m*`: `e(D)` for all 47 discriminants, by kernel box counts.
- `emb_eq_zero_iff`: **`e(D) = 0 ⟺ χ_D(N) = 1`**.
- `eichlerVanishing`, `parityBit_eq_ite`: the parity bit is `[e(D) = 0]`.

The vectors and Eichler's count were checked first with PARI (`qfbclassno`, `kronecker`) at every `D`. The
kernel checks do not use that computation.

| `N` | orders | `ψ` | split | inert | ramified | `level.input` | `0 ≠ e(D) ∈ ψ^⊥`, `D` prime to `N` |
|----:|------:|-----|------:|------:|---------:|---------------|------------------------------------|
| 11 | 2 | `(1, −1)` | 23 | 19 | 5 | `GrossProp64` | −47, −103, −119 |
| 17 | 2 | `(1, −1)` | 22 | 21 | 4 | `GrossProp64` | −39, −56, −95 |
| 19 | 2 | `(1, −1)` | 23 | 22 | 2 | `GrossProp64` | −23, −83, −87, −104 |
| 37 | 3 | `(2, −1, −1)` | 20 | 25 | 2 | `True` | −23, −31, −59, −87, −116 |
| 67 | 6 | `(1, 1, 0, 0, −1, −1)` | 18 | 28 | 1 | `GrossProp64` | −24, −35, −83, −104, −123, −131 |
| 73 | 6 | `(1, −1, −1, −1, 1, 1)` | 18 | 29 | 0 | `GrossProp64` | −39, −68, −88, −95, −120 |
| 89 | 8 | `(1, 1, −1, −1, −1, 1, 1, −1)` | 22 | 25 | 0 | `GrossProp64` | −24, −51, −95 |
| 109 | 9 | `(0, 0, 0, 1, −1, 1, 0, −1, 0)` | 18 | 29 | 0 | `GrossProp64` | −8, −51, −52, −59, −67, −123 |
| 113 | 10 | `(1, −1, −1, −1, 1, 1, 1, 1, −1, −1)` | 22 | 25 | 0 | `GrossProp64` | −55, −68, −84, −123, −132, −136 |

- The last column is read off the kernel-checked vectors `e(D)` and the vectors `ψ = psi{N}_0` of
  `TernarySplit`.
- At 11 the ramified `D = −143` also has `e(D) ∈ ψ^⊥`. The rule concerns `D` prime to `N` only.
- The Lean membership proofs are those of `Rungs.lean`: the eight rung-2 pairs and level 37.

### `RankOne.lean`

- `weakBSD_M17_of_rankOneTwist`, `weakBSD_M19_of_rankOneTwist`: weak BSD as instances of
  `RankLadder.weakBSD_of_rankOneTwist`.
- `ladder19`, `ord_twist19`, `weakBSD_M19_of_rule`: rung `(1, 0)` for `M19`.
- `emb17_m8`, `emb19_m8`: `e(−8) = 0` at 17 and 19.
- `ladder17_parity_eq`, `ladder19_parity_eq`, `odd_ord_twist17_of_geometry`, `odd_ord_twist19_of_geometry`: the
  parity bit is `[e(−8) = 0]`, and the order is odd from that alone.

### `Rungs.lean`

- Rung 0:
  - `emb11_m3_not_mem_psiPerp`: `e₁₁(−3) = (0, 2) ∉ ψ^⊥`;
  - `ord_twist99_of_geometry`: `ord L(f₁₁ ⊗ χ₋₃, 1) = 0`;
  - `ladder99_parity_eq`.
- Rung 2, the eight pairs `(19, −23)`, `(11, −47)`, `(11, −103)`, `(19, −83)`, `(109, −59)`, `(67, −83)`,
  `(109, −67)`, `(67, −131)`:
  - `emb_N_mD_ne_zero`, `emb_N_mD_mem_psiPerp`;
  - `two_le_ord_N_mD_of_geometry`: `ord ≥ 2` from the geometry;
  - `ladder_N_mD_parity_eq`.
- Level 37, unconditional for fundamental `−150 ≤ D < 0` prime to 37: `L37.analyticOrderAt_eq_zero`,
  `L37.two_le_analyticOrderAt` and `L37.odd_analyticOrderNatAt`.
- Rung 3:
  - `emb37_m139`: `e₃₇(−139) = 0`;
  - `parityBit_139_of_geometry`;
  - `odd_ord_139`: `ord L(37b1 ⊗ χ₋₁₃₉, 1)` is odd, unconditionally;
  - `three_le_ord_139_of_geometry`;
  - `ladder139_parity_eq`.

## 3. Rung 1 across the corpus

The corpus was searched for every rank-one quadratic twist with both an `L′(F, 1) ≠ 0` certificate and
`rank = 1`.

| curve | `(N, D)` | `L′ ≠ 0` | `rank = 1` |
|-------|----------|----------|------------|
| `M17 = 17a1 ⊗ χ₋₈` | `(17, −8)` | `TwistFamily.Deriv17.deriv_L_twist17_ne_zero` | `TwistFamily.finrank_point_twist17_eq_one` |
| `M19 = 19a1 ⊗ χ₋₈` | `(19, −8)` | `TwistFamily.Deriv19.deriv_L_twist19_ne_zero` | `TwistFamily.finrank_point_twist19_eq_one` |

The other `L′ ≠ 0` certificates of the corpus are not twists of the form `f ⊗ χ_D` with `f` of root number `+1`:

- `BSDLadder.Rank37Derivative.deriv_L_newform37_ne_zero` and `TwistFamily.Deriv37.deriv_L_newform37_ne_zero_cert`
  are for `37a1` itself;
- `TwistFamily.TwistDeriv.deriv_L_twistEight_ne_zero_of_certificate` is the general form of the two entries above;
- `RankLadder.Analytic.deriv_L_twist_ne_zero` is conditional on `GrossZagierNonTorsion`.

## 4. Rung 3 at −139 (`RankLadder/Rung3/`)

`E = 37b1 ⊗ χ₋₁₃₉ : Y² + Y = X³ − X² − 450823X + 112971139` (`RankThree.Neg139.EQ`). Its conductor is
`37 · 139²`.

### 4.1 `Descent139.lean`: `rank (37b3 ⊗ χ₋₁₃₉)(ℚ) ≤ 3`

`curveD : y² = x³ − 139x² − 57963x − 13428095/4` is the twist by `−139` of `37b3`.

- `Δ = 37·139⁶`.
- `f_D` is irreducible (`irreducible_f_curveD`).
- The 2-division field is `Cubic148` (`θ³ − 4θ + 2 = 0`), with `θ = 14 − 14T − 8T²` and `T = −R/139`
  (`exists_generator_curveD`, `equivCubic148A`).

The descent proceeds in four steps.

1. `selmerGroup₂_curveD_le_selmerGroupA_139`: Selmer classes are unramified outside the primes above 139.
   - At 37 and at primes of good reduction this is TauCeti's `selmerGroup₂_le_selmerGroupA`.
   - At 2 it is the norm parity, as for `37b3` in `HeegnerDenom.ShaTwo37b`.
2. `card_selmerGroupA_139_le`: `#A(S, 2) ≤ 64`.
   - The unramified part has order 8: unit rank 2 and class number 1.
   - There are at most 3 primes above 139.
3. Three cuts of index 2.
   - **Real place.** The smallest real root is `e ≤ −110`, since `f_D(−111) < 0 < f_D(−110)`, and `−1 < 0` at
     `e`.
   - **Norm.** Three elements of `A(S, 2)`, all positive at `e` because `θ(e) < 1`:
     - `a = 1 − θ`, with `N a = −1`;
     - `b = 11 − 7θ`, with `N b = −139`;
     - `ab`, with `N(ab) = 139`.

     None of these norms is a square, so `#Sel₂ ≤ 64/2/4 = 8` (`card_selmerGroup₂_curveD_le_eight`).
   - The inverse of `b` comes from `(11 − 7θ)(49θ² + 77θ − 75) + 139 = −343(θ³ − 4θ + 2)`.
4. `finrank_point_curveD_le_three`: `2^rank ≤ #Sel₂`, since `E[2](ℚ) = 0` (`card_ker_nsmul_two_curveD`).

PARI (`bnfinit`, `bnfsunit`) gives exactly 8 for the norm and real conditions on this model.

- On the model of `E` itself the 2-division algebra is the same field.
- There, the norm and real conditions leave 16, and the 139-adic local condition is needed to reach 8.
- The twisted `37b3` model avoids that local condition.

### 4.2 `Isogeny139.lean`: the isogeny and `rank E(ℚ) = 3`

- `isogenyDE`: the 3-isogeny `37b3 ⊗ χ₋₁₃₉ → E` over `ℚ`. It is the quadratic twist of Vélu's isogeny
  `37b3 → 37b1`. Its kernel is `{O, (−139, ±y₀)}`, where `x = −139` is a root of `ψ₃`. With `s = x + 139`:
  - `X = x + 77284/s − 2685619/s² − 46`;
  - `Y = y·(1 − 77284/s² + 5371238/s³) − 1/2`.
- It is a TauCeti `Isogeny`: a coordinate pullback built with `functionFieldLift`.
  - `equation_isoXY` checks the equation by `linear_combination`, modulo `y² = f(x)` and `s·s⁻¹ = 1`.
  - The pullback maps infinity to infinity because `v_∞(X) = exp 2` (`infinityPlace_isoX`).
  - `X` is transcendental by its order at the place at infinity.
- `finrank_point_EQ_eq_three`: **`rank (37b1 ⊗ χ₋₁₃₉)(ℚ) = 3`**.
  - The upper bound is §4.1 transported by `IsogenyBSD.finrank_point_eq_of_isogeny`.
  - The lower bound is the three points of `Neg139.three_le_finrank_point_EQ`.
- `finrank_point_curveD_eq_three`: `rank (37b3 ⊗ χ₋₁₃₉)(ℚ) = 3`.
- With `rank E(ℚ) ≤ 3` discharged:
  - `weakBSD_EQ_of_heegner (htors) (hGZ)` and `weakBSD_EQ_of_deriv' (hL')`;
  - `ord_139_eq_finrank (htors) (hGZ)`: `ord_{s=1} L(f_b ⊗ χ₋₁₃₉, s) = rank E(ℚ)`;
  - `ladder139' (htors) (hGZ)` and `weakBSD_139_of_rule' (htors) (hGZ)`.

### 4.3 `Kolyvagin139.lean`: the Heegner trace from Kolyvagin's theorem

- `K139 = ℚ[ω]`, `ω² = −139`.
- `varTwist_smul`: TauCeti's twist of `37b1` by `(0, 139)` is
  `y² = x³ − 556x² − 7110128x + 8551010896`. The change of variables `x = 4x' + 184`, `y = 8y' + 4` takes it to
  `E`.
- `finrank_point_K139_eq_three`: **`rank 37b1(ℚ(√−139)) = 0 + 3 = 3`**. The ingredients are:
  - the rank sum `Zeta12.finrank_point_eq_add_finrank_quadraticTwist_of_numberField`;
  - `Zeta12.rank_point_quadraticTwist_eq_of_sq_eq`;
  - `HeegnerDenom.finrank_point_E37bQ`;
  - `finrank_point_EQ_eq_three`.
- `KolyvaginRankOne139` (named hypothesis, §5).
- `htors_of_kolyvagin`: **the Heegner trace of discriminant `−139` on `37b1` has finite order**.
- `ord_139_eq_three_of_kolyvagin`, `weakBSD_EQ_of_kolyvagin`: **`ord_{s=1} L(E, s) = rank E(ℚ) = 3`**, given
  `KolyvaginRankOne139` and `GrossZagier bridge37b`.

This is the classical deduction: `rank E(K) > 1` forces `y_K` to be torsion by Kolyvagin, and then
`L′(E/K, 1) = 0` by Gross–Zagier.

### 4.4 The direct evaluation of the trace: where it stops

The target was the finite order of `y_K = Σᵢ param(τ_{Qᵢ})` through HeegnerDenom, without Kolyvagin. HeegnerDenom
supplies the following.

- `denom37b` and `frickeBezout37b` (`HeegnerDenom.Instance37b`):
  - `bridge37b.param τ = (A37b τ / d τ², C37b τ / d τ³)`, with `d = t + 1` and `t = (η(τ)/η(37τ))²`;
  - a second chart through the Fricke involution.
- `DenomBridge.FrickeBezout.point`, `mapPointToC_point`, `artin_smul_point` (`HeegnerDenom.HeegnerValues`):
  - the Heegner points as points of `37b1(K[f])`, with the Artin action;
  - so the trace lies in `37b1(K)`.

Two exact facts are missing, so the vanishing (or torsion) of that point is not reached.

- **The values at class number three.**
  - The corpus evaluates CM values only at class number one (`HeegnerDenom.SingularModuli`). `j(τ₀) = −3375` at
    `D = −7` and `j(i√2) = 8000` come from a level-2 fixed-point identity of `haupt2`.
  - Nothing in TauCeti or TauTrack evaluates `t`, `A37b`, `C37b` or `j` exactly at the three CM points of
    discriminant `−139`. TauCeti's `hilbertClassPolynomial` has integral coefficients
    (`isIntegral_coeff_hilbertClassPolynomial`), but no explicit `H₋₁₃₉`.
  - The missing lemma is the explicit minimal polynomials over `K` of `x(P_c)` and `y(P_c)`, for the three
    points `P_c` of `37b1(H)` over the sextic ring class field `H`.
- **The vanishing of the trace.**
  - The trace lies in `37b1(K)^−`, which is isomorphic to `E(ℚ)` and has rank 3, so no sign argument makes it
    torsion.
  - Numerically `y_K = 0` to 30 digits (`docs/RANK-THREE.md`).
  - An exact proof needs either the explicit group law in `H` on the three points of the first item, or a height
    bound on `y_K` against the numerics.
  - Neither is in the corpus.

The corpus Kolyvagin K1 (`Kolyvagin.kolyvagin_rank_and_sha_over_K`) proves `rank E(K) = 1` from
`y_K ∉ p E(K)` for one admissible prime `p`. With `rank 37b1(K) = 3` it gives only `y_K ∈ p E(K)` for that `p`.
Torsion would need infinitely many such `p`, each with a `RingClassHeegnerPoints` instance for `37b1` over
`ℚ(√−139)` and surjective `ρ̄_{E,p}`. These instances do not exist for this pair. The full theorem therefore
enters as the named hypothesis of §5.

## 5. Named hypotheses

| hypothesis | where | statement | source |
|------------|-------|-----------|--------|
| `GrossPrime.GrossProp64 N lat hD c_D` | `level.input` at 11, 17, 19, 67, 73, 89, 109, 113 | Gross's Proposition 6.4 for `c_D` | B. Gross, *Heights and the special values of L-series*, CMS Conf. Proc. 7 (1987) |
| `EichlerCount w e χ h u` | `eichlerVanishing_of_eichlerCount` | `Σᵢ eᵢ/2wᵢ = (1 − χ)·h/u` | M. Eichler, J. reine angew. Math. 195 (1955); M.-F. Vignéras, LNM 800 (1980), Thm. III.5.11; J. Voight, *Quaternion Algebras* (2021), Thm. 30.4.7 |
| `RankThree.GrossZagier bridge37b` | rung 3 | the Gross–Zagier formula in the direction used | B. Gross and D. Zagier, Invent. Math. 84 (1986) |
| `KolyvaginRankOne139` | `Kolyvagin139` | `y_K` of infinite order ⇒ `rank 37b1(ℚ(√−139)) = 1` | V. Kolyvagin, *Euler systems*, Grothendieck Festschrift II (1990); B. Gross, *Kolyvagin's work on modular elliptic curves*, LMS LN 153 (1991) |

- `GrossProp64` is discharged per `D` by the corpus at the rung-0 and rung-2 pairs (`GrossPrime.Q{N}.prop64_*`).
  At 37, `level.input` is `True`.
- `EichlerCount` is not used at the nine levels, where `e(D) = 0 ⟺ χ_D(N) = 1` is proved by the kernel. It is the
  entry point for T022's general identity (E1).
- The hypotheses of `KolyvaginRankOne139` hold:
  - `37b1` is modular (`EichlerShimura37b.modularity_37b1`);
  - `D ≠ −3, −4`, and 37 splits in `ℚ(√−139)`;
  - the forms of `heegnerQ` represent each class once with `b ≡ 3 (mod 74)`, so the trace is the image of `y_K`
    in `37b1(ℂ)`.
- `htors` (the finite order of the trace) still appears as a hypothesis in `three_le_ord_139_of_geometry`,
  `weakBSD_EQ_of_heegner` and `ord_139_eq_finrank`. `htors_of_kolyvagin` discharges it.

## 6. Searches

The octo semantic search covered mathlib, core and batteries v4.37.0-rc1. No local database is installed. The
queries were followed by `grep` over TauCeti and TauTrack.

| query (octo) | octo result | grep result used |
|--------------|-------------|------------------|
| Hilbert class polynomial singular modulus of class number three | division polynomials only | TauCeti `HilbertClassPolynomial` (`singularModulus`, integrality, separability); TauTrack `Heegner.MainTheoremCM` (`hilbertClassPolynomialInt`, `jRCF`) |
| j-invariant at a CM point of discriminant −139 | `WeierstrassCurve.j` | `HeegnerDenom.SingularModuli` (class number one only) |
| local image of the Kummer map E(Q_p)/2E(Q_p) for odd p equals two-torsion | none relevant | TauCeti `MordellWeil.LocalCondition` |
| 2-Selmer group bounded by S-units of the cubic algebra with local conditions | `IsDedekindDomain.selmerGroup`, `fromUnit`, `valuation_ker_eq` | TauCeti `MordellWeil.{SelmerGroupA, RankBound, RealPlace}` |
| quadratic twist of an elliptic curve 2-descent norm condition | `twoTorsionPolynomial` | `HeegnerDenom.ShaTwo37b` (`ParityAtTwo`) |
| number of prime ideals lying over a prime is at most the degree | `Ideal.card_primesOverFinset_le_finrank` (deprecated) | TauCeti `NumberField.card_primesOverFinset_le_finrank` |
| sum over primes above p of ramification index times inertia degree | `Ideal.sum_ramification_inertia` | — |
| norm of an element lies in every prime ideal containing the element | `FinitePlace` lemmas | TauCeti `valuationOfNeZero_eq_one_iff` |
| isogeny of elliptic curves given by explicit rational functions in x and y | `addSubMap`, `Jacobian.toAffine` | TauCeti `functionFieldLift`, `mapsInfinity_of_one_lt_infinityPlace`, `veluIsogeny` (pattern) |
| Mordell-Weil rank is invariant under isogeny | none relevant | TauTrack `IsogenyBSD.finrank_point_eq_of_isogeny` |
| Mordell-Weil rank over a quadratic field equals rank over Q plus rank of the quadratic twist | quadratic forms only | TauTrack `Zeta12.finrank_point_eq_add_finrank_quadraticTwist_of_numberField`, `TwistFamily.TwistSum` |
| Kolyvagin: Heegner point of infinite order implies rank one | none relevant | TauTrack `Kolyvagin.Main` (K1 for one prime, instances at 11a1 and 37a1) |

Further greps:

- the rank-one twists, from every `finrank ℤ … Point = 1` and every `deriv … ≠ 0` theorem of TauTrack (§3);
- `heegnerTrace`, `ratExpr` and `DenomBridge` across `HeegnerDenom`, `HeegnerBridge` and `RankThree` (§4.4).

## 7. Builds and axioms

Each module was built from a clean state, one `lake build` per module, under `MemoryMax=6G`, `MemorySwapMax=0`
and two threads. The peak resident set includes the memory-mapped `.olean` files of the imports.

| module | time (s) | peak RSS (KB) |
|--------|---------:|--------------:|
| `Geometric.Ternary` | 2.0 | 5,861,248 |
| `Geometric.Basic` | 3.3 | 5,966,468 |
| `Geometric.Level11` | 10 | 6,073,360 |
| `Geometric.Level17` | 8.4 | 6,044,160 |
| `Geometric.Level19` | 7.2 | 6,044,372 |
| `Geometric.Level37` | 7.3 | 5,976,816 |
| `Geometric.Level67` | 12 | 6,097,444 |
| `Geometric.Level73` | 11 | 6,132,476 |
| `Geometric.Level89` | 14 | 6,180,820 |
| `Geometric.Level109` | 12 | 6,211,588 |
| `Geometric.Level113` | 12 | 6,239,844 |
| `Geometric.RankOne` | 2.7 | 5,915,996 |
| `Geometric.Rungs` | 3.2 | 6,037,412 |
| `Rung3.Descent139` | 7.1 | 6,080,264 |
| `Rung3.Isogeny139` | 5.3 | 6,027,828 |
| `Rung3.Kolyvagin139` | 2.0 | 5,953,772 |

`#print axioms` on the headline theorems gives `propext`, `Classical.choice` and `Quot.sound` only:

- `eq_zero_iff_of_eichlerCount`, `GrossLevel.eichlerVanishing_of_eichlerCount`, `GrossLevel.parityBit_eq_ite`,
  `GrossLevel.analyticOrderAt_twist_eq_geomOrder` and `mem_fundList`;
- `L{N}.emb_eq_zero_iff` for all nine levels;
- `RankOne.weakBSD_M17_of_rankOneTwist` and `RankOne.weakBSD_M19_of_rankOneTwist`;
- `Rungs.ord_twist99_of_geometry`, `Rungs.two_le_ord_67_m131_of_geometry`, `Rungs.L37.*` and
  `Rungs.odd_ord_139`;
- `finrank_point_curveD_le_three`, `isogenyDE`, `finrank_point_EQ_eq_three`, `finrank_point_curveD_eq_three` and
  `weakBSD_139_of_rule'`;
- `finrank_point_K139_eq_three`, `htors_of_kolyvagin`, `weakBSD_EQ_of_kolyvagin` and
  `ord_139_eq_three_of_kolyvagin`.

None of the new files contains `sorry`, `axiom` or `native_decide`.
